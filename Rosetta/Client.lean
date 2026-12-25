/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Transport
public import Std.Sync.CancellationToken
import Std.Async.Timer
import Rosetta.FileUri
import all Rosetta.Process
import all Rosetta.Transport

public section

/-! Experimental stdio client. Transport state never protects blocking IO.
Document handles belong to one client and one admitted document version. -/
namespace Rosetta
open Lean
open Internal

def stdio : IO.Process.StdioConfig := {
  stdin := .piped, stdout := .piped, stderr := .piped }

private initialize nextClientId : Std.Mutex Nat ← Std.Mutex.new 0

structure Client where
  private mk ::
  private sessionId : Nat
  private child : IO.Process.Child { stdio with stdin := .null }
  private state : Std.Mutex State
  private reader : Task (Except ClientError Unit)
  private writer : Task (Except ClientError Unit)
  private watchdog : Task (Bool × Array String)
  private stderrReader : Task (Except IO.Error Unit)
  private stderrBytes : IO.Ref ByteArray
  private initializeResult : IO.Ref Json
  config : ClientConfig
  private cleanup : IO.Promise CloseReport

/-- A query handle for a document version in its owning session. Obtain a new
handle after an edit; closing and reopening a URI never revives an older handle. -/
structure Document where
  private mk ::
  client : Client
  uri : String
  /-- The language ID supplied when this document was opened. -/
  languageId : String
  version : Int

/-- A caller-owned overlay. Editing returns the handle for the new version. -/
structure OwnedDocument extends Document where
  private mk ::

instance : Coe OwnedDocument Document := ⟨OwnedDocument.toDocument⟩

/-- Check whether `document` belongs to `client`. -/
def Document.belongsTo (document : Document) (client : Client) : Bool :=
  document.client.sessionId == client.sessionId

/-- Return `true` while this client's transport is open and has not retired with
a terminal failure. -/
def Client.isAlive (client : Client) : BaseIO Bool :=
  client.state.atomically do
    let s ← get
    return !s.closing && s.failure?.isNone

private def canonicalRoot? (path : System.FilePath) : EIO ClientError (Option System.FilePath) := do
  match ← (IO.FS.realPath path).toBaseIO with
  | .ok root => pure (some root)
  | .error (.noFileOrDirectory ..) | .error (.inappropriateType ..) => pure none
  | .error error => throw <| ClientError.io error

/-- Check whether two `ClientConfig` values match after canonicalizing their `root` paths. -/
def ClientConfig.matches (expected actual : ClientConfig) : EIO ClientError Bool := do
  if expected == actual then return true
  unless expected == { actual with root := expected.root } do return false
  match ← canonicalRoot? expected.root, ← canonicalRoot? actual.root with
  | some leftRoot, some rightRoot => return leftRoot == rightRoot
  | _, _ => return false

/-- Check whether `config` matches this initialized client's configuration after
canonicalizing `config.root` against the canonical root captured when `client`
started (detecting if the original root path was moved or re-symlinked). -/
def Client.matchesConfig (client : Client) (config : ClientConfig) : EIO ClientError Bool := do
  unless client.config == { config with root := client.config.root } do return false
  return (← canonicalRoot? config.root) == some client.config.root

def Client.capabilities (client : Client) : BaseIO Json := do
  return ((← client.initializeResult.get).getObjVal? "capabilities").toOption.getD .null

def Client.stderr (client : Client) : BaseIO String := do
  return (String.fromUTF8? (← client.stderrBytes.get)).getD "[stderr contains non-UTF-8 bytes]"

private def Client.notifyCore (client : Client) (method : String) (params? : Option Json)
    (internal : Bool := false) : EIO ClientError Unit := do
  let payload := notification method params?
  let deadline := (← IO.monoMsNow) + client.config.timeoutMs
  client.state.atomically do
    let s ← get
    admit s internal
    set (← enqueue client.config s { payload, deadline })

/-- Admission to the bounded writer queue, not an acknowledgement by the peer.
Document lifecycle notifications must use the document operations below. -/
def Client.notify (client : Client) (method : String) (params : Json) : EIO ClientError Unit := do
  checkLifecycleMethod method
  client.notifyCore method (some params)

private def Client.cancel (client : Client) (id : Nat) (retireActive : Bool := false) : EIO ClientError Unit := do
  let now ← IO.monoMsNow
  let deadline := now + client.config.timeoutMs
  let payload := notification "$/cancelRequest" (some (Json.mkObj [("id", toJson id)]))
  client.state.atomically do
    let s ← get
    let some entry := s.pending[id]? | return ()
    entry.ready.cancel
    modify fun s => { s with pending := s.pending.erase id }
    let s ← get
    if s.closing then return ()
    if s.active?.any (fun frame => frame.requestId? == some id && (retireActive || now ≥ frame.deadline)) then
      set (← failState s .disconnected)
      return () -- The tracked watchdog handles termination, never this caller.
    -- Requests still waiting in the ordinary queue will be skipped before writing;
    -- only active or already-sent requests need $/cancelRequest (admitted via cancelQueue
    -- so a full ordinary queue never retires a healthy session).
    unless s.stopWriter || s.queue.any (·.requestId? == some id) do
      set { s with cancelQueue := s.cancelQueue.push { payload, deadline } }
      s.writeWakeup.notifyOne

private def cancellationRequested (cancel? : Option Std.CancellationToken) : IO Bool :=
  match cancel? with
  | none => pure false
  | some token => token.isCancelled

private def Client.requestCore (client : Client) (method : String) (params? : Option Json)
    (timeoutMs : Nat) (cancel? : Option Std.CancellationToken)
    (document? : Option (String × Int) := none) (internal : Bool := false)
    (cancelOnWire : Bool := true) : EIO ClientError Json := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  if ← cancellationRequested cancel? then throw <| ClientError.cancelled method
  -- Reserve only the ID so encoding can run outside the state mutex.
  let id ← client.state.atomically do
    modifyGet fun s => (s.nextId, { s with nextId := s.nextId + 1 })
  let payload := serializeCall (JsonRpc.Message.request (.num (JsonNumber.fromNat id)) method) params?
  if ← cancellationRequested cancel? then throw <| ClientError.cancelled method
  let ready ← Std.CancellationToken.new
  client.state.atomically do
    if (← IO.monoMsNow) ≥ deadline then throw <| ClientError.deadline method
    let s ← get
    admit s internal
    checkDocument s document?
    if s.pending.size ≥ client.config.maxPendingRequests then
      throw ClientError.pendingFull
    let s ← enqueue client.config s { payload, requestId? := some id, deadline }
    set { s with pending := s.pending.insert id { ready, documentUri? := document?.map Prod.fst } }
  try
    repeat
      if ← cancellationRequested cancel? then throw <| ClientError.cancelled method
      if (← IO.monoMsNow) ≥ deadline then throw <| ClientError.deadline method
      let response? ← client.state.atomically do
        let s ← get
        admit s internal
        checkDocument s document?
        let response? := (s.pending[id]?).bind (·.response?)
        if response?.isSome then modify fun s => { s with pending := s.pending.erase id }
        return response?
      if let some response := response? then return ← EIO.ofExcept response
      let now ← IO.monoMsNow
      if now ≥ deadline then throw <| ClientError.deadline method
      let sleeper ← (Std.Async.Sleep.mk (Std.Time.Millisecond.Offset.ofNat (deadline - now))).block
      try
        let mut cases : Array (Std.Async.Selectable Unit) := #[
          .case ready.selector fun () => pure (),
          .case sleeper.selector fun () => pure ()]
        if let some tok := cancel? then
          cases := cases.push (.case tok.selector fun () => pure ())
        discard <| (Std.Async.Selectable.one cases).block
      finally
        discard <| sleeper.stop.toBaseIO
    throw <| ClientError.protocol "unreachable request loop"
  catch error =>
    if cancelOnWire then client.cancel id (retireActive := error matches .deadline _)
    throw error

/-- Workspace/session operation. Document operations (`"textDocument"` params or
`textDocument/*` methods) require a versioned document handle.
Return its result, or a structured server error retaining the code and data. -/
def Client.request (client : Client) (method : String) (params : Json)
    (timeoutMs : Nat := client.config.timeoutMs) (cancel? : Option Std.CancellationToken := none) : EIO ClientError Json := do
  checkLifecycleMethod method
  if method.startsWith "textDocument/" || (params.getObjVal? "textDocument").isOk then
    throw <| ClientError.invalidInput "document requests require a document handle"
  client.requestCore method (some params) timeoutMs cancel?

/-- Reject mismatched URIs, conflicting selectors, and stale handles at both
admission and delivery. Checks `params.textDocument.{uri,version?}` when
`"textDocument"` is present (rejecting top-level `"uri"` or `"version"`
alongside it), or top-level `params.{uri,version?}` when absent (such as Lean's
`textDocument/waitForDiagnostics`). The handle itself selects the owning client;
it cannot be reused in another one. -/
def Document.request (document : Document) (method : String) (params : Json)
    (timeoutMs : Nat := document.client.config.timeoutMs) (cancel? : Option Std.CancellationToken := none) : EIO ClientError Json := do
  checkLifecycleMethod method
  let target ← match params.getObjVal? "textDocument" with
    | .ok td =>
      if (params.getObjVal? "uri").isOk || (params.getObjVal? "version").isOk then
        throw <| ClientError.invalidInput "document request cannot specify both textDocument and top-level uri/version"
      pure td
    | .error _ => pure params
  unless (target.getObjValAs? String "uri").toOption == some document.uri do
    throw <| ClientError.invalidInput "request URI does not match document handle"
  if let .ok raw := target.getObjVal? "version" then
    let version ← EIO.ofExcept <| (fromJson? (α := Int) raw).mapError ClientError.invalidInput
    unless version == document.version do throw <| ClientError.invalidInput "request version does not match document handle"
  document.client.requestCore method (some params) timeoutMs cancel? (some (document.uri, document.version))

/-- Resolve existing path components before handling a virtual file's missing suffix. -/
private partial def resolveFilePath (path : System.FilePath) : EIO ClientError System.FilePath := do
  match ← (IO.FS.realPath path).toBaseIO with
  | .ok resolved => return resolved
  | .error realPathError =>
    -- realPath can report other filesystem failures as a missing file.
    let error ← match ← path.symlinkMetadata.toBaseIO with
      | .ok { type := .symlink, .. } =>
        throw <| ClientError.invalidInput s!"cannot resolve symbolic link in local document path: {path}"
      | .ok _ => throw <| ClientError.io realPathError
      | .error error => pure error
    let .noFileOrDirectory .. := error | throw <| ClientError.io error
    let some parent := path.parent | throw <| ClientError.io error
    let resolved ← resolveFilePath parent
    let component := path.components.getLastD ""
    return if component.isEmpty || component == "." then resolved
      else if component == ".." then resolved.parent.getD resolved
      else if resolved.toString.endsWith System.FilePath.pathSeparator then
        ⟨resolved.toString ++ component⟩
      else resolved / component

private def fileIdentity? (uri : String) : EIO ClientError (Option System.FilePath) := do
  let some path := localFileUriPath? uri | return none
  return some (← resolveFilePath path)

private inductive DocumentAdmission where
  | opened (document : Document)
  | borrowed (document : Document)

private def DocumentAdmission.document : DocumentAdmission → Document
  | .opened document | .borrowed document => document

-- Look up aliases and admit new opens in the same state transaction.
private def Client.admitDocument (client : Client) (uri languageId text : String) (temporary : Bool) :
    EIO ClientError DocumentAdmission := do
  -- An exact wire URI can still identify an admitted overlay after a link breaks.
  let fileIdentity ← (fileIdentity? uri).toBaseIO
  let deadline := (← IO.monoMsNow) + client.config.timeoutMs
  client.state.atomically do
    let s ← get
    admit s
    if let some (uri, doc) := s.findOverlay? uri fileIdentity.toOption.join then
      unless temporary do throw <| ClientError.invalidInput "document is already open"
      doc.requireCallerOwner
      return .borrowed { client, uri, languageId := doc.languageId, version := doc.version }
    let filePath? ← EIO.ofExcept fileIdentity
    let uriKey := documentUriKey uri
    let canonicalKey? := filePath?.map fun p => "canon:" ++ p.toString
    let isInitialForResource :=
      !s.openedResources.contains uriKey &&
      canonicalKey?.all (!s.openedResources.contains ·)
    let version := s.nextVersion
    let payload := notification "textDocument/didOpen" <| some <| Json.mkObj [
      ("textDocument", Json.mkObj [("uri", toJson uri), ("languageId", toJson languageId),
        ("version", toJson version), ("text", toJson text)])]
    let s ← enqueue client.config s { payload, deadline }
    let owner := if temporary then OverlayOwner.scoped else OverlayOwner.caller
    let openedResources := s.openedResources.insert uriKey
    let openedResources := match canonicalKey? with
      | some key => openedResources.insert key
      | none => openedResources
    set { s with
      nextVersion := version + 1
      openedResources
      documents := s.documents.insert uri {
        languageId, version, text, filePath?, owner, isInitialForResource } }
    return .opened { client, uri, languageId, version }

/-- Open a document using the supplied wire URI. Reject an already open local alias. -/
def Client.openDocument (client : Client) (uri languageId text : String) : EIO ClientError OwnedDocument := do
  return ⟨(← client.admitDocument uri languageId text (temporary := false)).document⟩

private def Document.snapshot (document : Document) : EIO ClientError Overlay :=
  document.client.state.atomically do
    let s ← get
    admit s
    checkedQueryDocument s document.uri document.version

/-- Full replacement for full sync, a whole-document range for incremental sync.
The returned handle supersedes the old version atomically with queue admission. -/
def OwnedDocument.change (document : OwnedDocument) (text : String) : EIO ClientError OwnedDocument := do
  let client := document.client
  let caps ← client.capabilities
  let sync := (caps.getObjVal? "textDocumentSync").toOption.getD .null
  let kind := (fromJson? (α := Nat) sync).toOption <|> (sync.getObjValAs? Nat "change").toOption
  unless kind == some 1 || kind == some 2 do throw <| ClientError.unsupported "document synchronization"
  let change ← if kind == some 1 then pure <| Json.mkObj [("text", toJson text)] else do
    let doc ← document.snapshot
    let range : Lsp.Range := { start := ⟨0, 0⟩, «end» := Internal.sourceEndPosition doc.text }
    pure <| Json.mkObj [("range", toJson range), ("text", toJson text)]
  let version ← client.state.atomically do
    let s ← get
    admit s
    let doc ← checkedDocument s document.uri document.version
    doc.requireCallerOwner
    let version := s.nextVersion
    let payload := notification "textDocument/didChange" <| some <| Json.mkObj [
      ("textDocument", Json.mkObj [("uri", toJson document.uri), ("version", toJson version)]),
      ("contentChanges", toJson #[change])]
    let deadline := (← IO.monoMsNow) + client.config.timeoutMs
    let s ← enqueue client.config s { payload, deadline }
    set { s with
      nextVersion := version + 1
      documents := s.documents.insert document.uri {
        doc with version, text, diagnostics? := none, isInitialForResource := false } }
    wakePendingForUri s document.uri
    return version
  return { document with version }

private def Client.closeDocument (client : Client) (uri : String) (version : Int)
    (owner : OverlayOwner) (allowRetry : Bool := owner == .scoped) : EIO ClientError Unit := do
  let payload := notification "textDocument/didClose" (some (didCloseParams uri))
  let retryDeadline := (← IO.monoMsNow) + client.config.timeoutMs
  let mut retry := false
  repeat
    let closed ← client.state.atomically do
      let s ← get
      admit s
      let doc ← checkedDocument s uri version
      unless doc.owner == owner do
        throw <| ClientError.invalidInput (if owner == .awaitingClose then "document is not awaiting close"
          else "document ownership does not match the close operation")
      let now ← IO.monoMsNow
      if retry && now ≥ retryDeadline then
        set { s with documents := s.documents.insert uri { doc with owner := .awaitingClose } }
        wakePendingForUri s uri
        throw ClientError.queueFull
      try
        let s ← enqueue client.config s { payload, deadline := now + client.config.timeoutMs }
        set { s with documents := s.documents.erase uri }
        wakePendingForUri s uri
        return true
      catch
      | .queueFull => if allowRetry then return false else throw ClientError.queueFull
      | error => throw error
    if closed then return
    retry := true
    let now ← IO.monoMsNow
    if now < retryDeadline then IO.sleep (min 2 (retryDeadline - now)).toUInt32

/-- Close a caller-owned overlay, checking that its version is still current. -/
def OwnedDocument.close (document : OwnedDocument) : EIO ClientError Unit :=
  document.client.closeDocument document.uri document.version .caller

/-- The exact text belonging to this admitted document version. -/
def Document.text (document : Document) : EIO ClientError String := do
  return (← document.snapshot).text

/-- Return `true` when this admitted handle is the first open of its canonical resource
in this session and has not been modified by `didChange` or reopened after a prior open. -/
def Document.isInitialVersion (document : Document) : EIO ClientError Bool := do
  return (← document.snapshot).isInitialForResource

/-- Find the currently admitted version for a URI or local file alias.
The query handle uses the URI supplied when the document was opened. A path
that cannot be resolved does not match an alias. -/
def Client.document? (client : Client) (uri : String) : EIO ClientError (Option Document) := do
  let lookup (filePath? : Option System.FilePath) : EIO ClientError (Option Document) :=
    client.state.atomically do
      let s ← get
      admit s
      return (s.findOverlay? uri filePath?).map fun (uri, doc) =>
        { client, uri, languageId := doc.languageId, version := doc.version }
  if let some document ← lookup none then return some document
  let .ok (some filePath) ← (fileIdentity? uri).toBaseIO | return none
  lookup (some filePath)

/-- Retry closing an overlay whose scoped release (from `Client.withDocument`
or `Client.withDocumentSession`) could not admit its close. Pass the original
wire URI and version from `ClientError.documentCleanup`. -/
def Client.retryDocumentClose (client : Client) (uri : String) (version : Int) : EIO ClientError Unit :=
  client.closeDocument uri version .awaitingClose

private def Document.withRelease (document : Document) (release : EIO ClientError Unit)
    (action : Document → EIO ClientError α) : EIO ClientError α := do
  let result ← (action document).toBaseIO
  let released ← release.toBaseIO
  match result, released with
  | .ok value, .ok () => return value
  | .error error, .ok () => throw error
  | .ok _, .error cause => throw <| ClientError.documentCleanup document.uri document.version cause none
  | .error error, .error cause =>
    throw <| ClientError.documentCleanup document.uri document.version cause (some error)

/-- Scope a caller-owned handle with the expected language and optional text.
Release validates the same admitted version and leaves the overlay in place. -/
def Document.withBorrowed (document : Document) (languageId : String)
    (action : Document → EIO ClientError α) (text? : Option String := none) : EIO ClientError α := do
  let doc ← document.snapshot
  doc.requireCallerOwner
  unless doc.languageId == languageId do
    throw <| ClientError.invalidInput "cannot change a borrowed document language"
  if text?.any (· != doc.text) then
    throw <| ClientError.invalidInput "cannot replace a borrowed document overlay"
  document.withRelease (discard document.snapshot) action

/-- Open a temporary document or borrow a caller-owned overlay for the URI or
a local file alias with identical language and text. The scope releases its
temporary overlay, retrying a full queue for up to `ClientConfig.timeoutMs`.
Both action and release failures are retained. -/
def Client.withDocument (client : Client) (uri languageId text : String)
    (action : Document → EIO ClientError α) : EIO ClientError α := do
  match ← client.admitDocument uri languageId text (temporary := true) with
  | .opened document => document.withRelease (client.closeDocument document.uri document.version .scoped) action
  | .borrowed document => document.withBorrowed languageId action (some text)

/-- Persistent single-overlay session borrowing an initialized `Client` and
owning at most one warm `OwnedDocument` across incremental edits. Callers must
serialize mutating operations (`syncOverlay`, `DocumentSession.analyze`,
`DocumentSession.captureExcerpt`, `release`) against a given `DocumentSession`;
read-only queries on returned `Document` / `ActiveAnalysis` handles remain
lock-free against `Client`. Use `Client.withSession` to own the underlying
language server process. -/
structure DocumentSession where
  private mk ::
  client : Client
  private ownedRef : IO.Ref (Option OwnedDocument)

/-- Create a persistent overlay session borrowing an initialized `Client`. -/
def DocumentSession.new (client : Client) : BaseIO DocumentSession := do
  return { client, ownedRef := ← IO.mkRef none }

/-- Return the URI of the warm overlay currently held by this session, if any. -/
def DocumentSession.overlayUri? (session : DocumentSession) : BaseIO (Option String) := do
  return (← session.ownedRef.get).map (·.uri)

private def DocumentSession.releaseImpl (session : DocumentSession) (allowRetry : Bool) :
    EIO ClientError Unit := do
  let some existing ← session.ownedRef.get | return ()
  match ← (session.client.closeDocument existing.uri existing.version .caller allowRetry).toBaseIO with
  | .ok () => session.ownedRef.set none
  | .error err =>
    if allowRetry || !(err matches .queueFull) then
      session.ownedRef.set none
    throw err

/-- Close the currently held overlay (if any) without closing the borrowed
`Client`. Retains the owned overlay only across retryable `ClientError.queueFull`
failures so the caller can retry `release`, and clears it on success or any
other error (including `staleDocument`, `disconnected`, `closed`, `io`,
`deadline`, and `protocol`). -/
def DocumentSession.release (session : DocumentSession) : EIO ClientError Unit :=
  session.releaseImpl (allowRetry := false)

/-- Scope a `DocumentSession` over a borrowed `Client`. On exit, closes any
held overlay with bounded retries (`client.config.timeoutMs`); if retries
exhaust on `queueFull`, transitions the overlay to `.awaitingClose` (clearing
the session handle) and throws `ClientError.documentCleanup uri version cause
original?` so `client.retryDocumentClose uri version` can finish teardown.
Preserves both action and cleanup failures. -/
def Client.withDocumentSession (client : Client)
    (action : DocumentSession → EIO ClientError α) : EIO ClientError α := do
  let session ← DocumentSession.new client
  let result ← (action session).toBaseIO
  let some existing ← session.ownedRef.get
    | return ← EIO.ofExcept result
  let released ← (session.releaseImpl (allowRetry := true)).toBaseIO
  match result, released with
  | .ok value, .ok () => return value
  | .error err, .ok () => throw err
  | .ok _, .error cause =>
    throw <| ClientError.documentCleanup existing.uri existing.version cause none
  | .error err, .error cause =>
    throw <| ClientError.documentCleanup existing.uri existing.version cause (some err)

/-- Open or update the session's persistent warm overlay to `(uri, languageId, text)`,
returning the admitted read-only `Document` handle. Uses `didChange` in place when
`uri` and `languageId` match (falling back to close + reopen if the server does not
support document synchronization or the URI/language changes). Retains the held
overlay handle only across retryable `ClientError.queueFull` errors and clears it
otherwise. -/
def DocumentSession.syncOverlay (session : DocumentSession)
    (uri languageId text : String) : EIO ClientError Document := do
  let openFresh : EIO ClientError Document := do
    let opened ← session.client.openDocument uri languageId text
    session.ownedRef.set (some opened)
    return opened.toDocument
  match ← session.ownedRef.get with
  | some existing =>
    if existing.uri == uri && existing.languageId == languageId then
      let existingText ← match ← existing.text.toBaseIO with
        | .ok t => pure t
        | .error err =>
          if !(err matches .queueFull) then
            session.ownedRef.set none
          throw err
      if existingText == text then
        return existing.toDocument
      else
        match ← (existing.change text).toBaseIO with
        | .ok updated =>
          session.ownedRef.set (some updated)
          return updated.toDocument
        | .error (.unsupported _) =>
          session.release
          openFresh
        | .error err =>
          if !(err matches .queueFull) then
            session.ownedRef.set none
          throw err
    else
      session.release
      openFresh
  | none => openFresh

def Document.diagnostics (document : Document) : EIO ClientError (Option DiagnosticSnapshot) := do
  return (← document.snapshot).diagnostics?

/-- Latest params for a configured general notification method, independent of
the journal. None means no retained value; some Json.null is a received value.
Like capabilities and stderr, this is a snapshot, not a session liveness test. -/
def Client.latestNotification (client : Client) (method : String) : BaseIO (Option Json) :=
  client.state.atomically do return (← get).latestNotifications[method]?

def Client.notifications (client : Client) : BaseIO (Array Json × Nat) :=
  client.state.atomically do return ((← get).notifications, (← get).droppedNotifications)

private def Client.workerStatus (client : Client) : BaseIO WorkerStatus := do
  return {
    reader := ← IO.hasFinished client.reader
    writer := ← IO.hasFinished client.writer
    stderr := ← IO.hasFinished client.stderrReader
    watchdog := ← IO.hasFinished client.watchdog }

private def Client.pipesStopped (client : Client) : BaseIO Bool := do
  let workers ← client.workerStatus
  return workers.reader && workers.writer && workers.stderr

private def Client.closeCore (client : Client) : IO CloseReport := do
  let uris ← client.state.atomically do
    let s ← get
    wakePending s
    set { s with pending := {}, documents := {} }
    return s.documents.toList.map (·.1)
  let graceMs := client.config.closeTimeoutMs
  for uri in uris do
    discard <| (client.notifyCore "textDocument/didClose" (some (didCloseParams uri)) true).toBaseIO
  discard <| (client.requestCore "shutdown" none graceMs none none true).toBaseIO
  discard <| (client.notifyCore "exit" none true).toBaseIO
  client.state.atomically do
    let s ← get
    set { s with stopWriter := true }
    s.writeWakeup.notifyOne
    s.watchWakeup.notifyOne
  let watchdogJoined ← waitFor watchdogJoinTimeoutMs (IO.hasFinished client.watchdog)
  let (watchdogForced, watchdogErrors) ← if watchdogJoined then IO.wait client.watchdog
    else pure (false, #["termination watchdog exceeded its join deadline"])
  let claimClose ← client.state.atomically do
    let s ← get
    if s.terminationClaimed then return false
    set { s with terminationClaimed := true }
    s.watchWakeup.notifyOne
    return true
  let (forced, errors) ← if !claimClose then
      pure (watchdogForced, watchdogErrors)
    else
      let (closeForced, closeErrors) ← forceTerminate client.child do
        let leaderExited ← waitForChildExit client.child graceMs
        pure !leaderExited
      pure (watchdogForced || closeForced, watchdogErrors ++ closeErrors)
  let mut errors := errors
  let reaped ← match ← (waitForChildExit client.child graceMs).toBaseIO with
    | .ok reaped => pure reaped
    | .error error =>
      errors := errors.push s!"could not confirm child exit: {error}"
      pure false
  discard <| waitFor graceMs client.pipesStopped
  let workers ← client.workerStatus
  let watchdogSignaled ← client.state.atomically do return (← get).terminationSignaled
  let forced := forced || watchdogSignaled
  if !watchdogJoined && workers.watchdog then
    let (lateForced, lateErrors) ← IO.wait client.watchdog
    return { reaped, workers, forced := forced || lateForced, errors := errors ++ lateErrors }
  return { reaped, workers, forced, errors }

/-- One caller owns cleanup; concurrent and repeated callers share its report.
Closing rejects new work and invalidates all document handles immediately. -/
def Client.close (client : Client) : BaseIO CloseReport := do
  let owner ← client.state.atomically do
    let s ← get
    if s.closing then return false
    set { s with closing := true }
    wakePending s
    s.watchWakeup.notifyOne
    return true
  if !owner then return (← IO.wait client.cleanup.result?).getD {}
  let report ← client.closeCore.catchExceptions fun error => pure { errors := #[error.toString] }
  client.cleanup.resolve report
  return report

/-- Start and initialize a session. Cancellation during startup reports
`ClientError.cancelled "initialize"` and closes any spawned server. -/
def Client.start (config : ClientConfig) (cancel? : Option Std.CancellationToken := none) :
    EIO ClientError Client := do
  let checkCancelled : EIO ClientError Unit := do
    if ← cancellationRequested cancel? then throw <| ClientError.cancelled "initialize"
  checkCancelled
  let root ← IO.FS.realPath config.root
  let config := { config with root }
  checkCancelled
  let (inputHandle, child) ← (← IO.Process.spawn {
    toStdioConfig := stdio, cmd := config.command, args := config.args,
    cwd := some config.root, env := config.env, setsid := true }).takeStdin
  let input := IO.FS.Stream.ofHandle inputHandle
  let writeWakeup ← Std.Condvar.new
  let watchWakeup ← Std.Condvar.new
  let state ← Std.Mutex.new ({ writeWakeup, watchWakeup } : State)
  let stderrBytes ← IO.mkRef ByteArray.empty
  let stderrReader ← IO.asTask (drainStderr child.stderr stderrBytes) .dedicated
  let reader ← EIO.asTask
    (receiveLoop config (IO.FS.Stream.ofHandle child.stdout) state) .dedicated
  let writer ← EIO.asTask (writeLoop input state writeWakeup) .dedicated
  let watchdog ← BaseIO.asTask (watchWrites child state watchWakeup) .dedicated
  let cleanup ← IO.Promise.new
  let initializeResult ← IO.mkRef Json.null
  let sessionId ← nextClientId.atomically do
    let id ← get
    set (id + 1)
    return id
  let client : Client := {
    sessionId, child, state, reader, writer, watchdog,
    stderrReader, stderrBytes, initializeResult, config, cleanup }
  let handshake : EIO ClientError Unit := do
    let rootUri := (System.Uri.pathToUri config.root : String)
    let params := Json.mkObj [
      ("processId", toJson (← IO.Process.getPID).toNat), ("clientInfo", Json.mkObj [("name", "Rosetta")]),
      ("rootUri", toJson rootUri),
      ("workspaceFolders", toJson #[Json.mkObj [("uri", toJson rootUri), ("name", "project")]]),
      ("initializationOptions", config.initializationOptions),
      ("capabilities", Json.mkObj [
        ("experimental", config.experimentalCapabilities),
        ("general", Json.mkObj [("positionEncodings", toJson #["utf-16"])]),
        ("workspace", Json.mkObj [("configuration", toJson true), ("workspaceFolders", toJson true),
          ("symbol", Json.mkObj [("resolveSupport", Json.mkObj [
            ("properties", toJson #["location.range"])])])]),
        ("textDocument", Json.mkObj [
          ("publishDiagnostics", Json.mkObj [("versionSupport", toJson true)]),
          ("definition", Json.mkObj [("linkSupport", toJson true)]),
          ("diagnostic", Json.mkObj [("relatedDocumentSupport", toJson false)]),
          ("semanticTokens", Json.mkObj [
            ("requests", Json.mkObj [("full", toJson true), ("range", toJson true)]),
            ("tokenTypes", toJson #["namespace", "type", "class", "enum", "interface", "struct",
              "typeParameter", "parameter", "variable", "property", "enumMember", "event",
              "function", "method", "macro", "keyword", "modifier", "comment", "string",
              "number", "regexp", "operator", "decorator"]),
            ("tokenModifiers", toJson #["declaration", "definition", "readonly", "static",
              "deprecated", "abstract", "async", "modification", "documentation", "defaultLibrary"]),
            ("formats", toJson #["relative"]), ("overlappingTokenSupport", toJson false),
            ("multilineTokenSupport", toJson false)]),
          ("hover", Json.mkObj [("contentFormat", toJson #["plaintext", "markdown"])])])])]
    let result ← client.requestCore "initialize" (some params) config.timeoutMs cancel? (cancelOnWire := false)
    checkCancelled
    let caps := result.getObjValD "capabilities"
    -- clangd can report its extension beside capabilities.
    for (fields, name) in #[(caps, "positionEncoding"), (result, "offsetEncoding"), (caps, "offsetEncoding")] do
      if let .ok encoding := fields.getObjVal? name then
        unless encoding == toJson "utf-16" do
          throw <| ClientError.protocol s!"expected UTF-16 for {name}, got {encoding.compress}"
    initializeResult.set result
    checkCancelled
    client.notify "initialized" (Json.mkObj [])
  try
    try handshake
    catch error =>
      -- Retire the transport before close can send shutdown or exit on an incomplete handshake.
      state.atomically do set (← failState (← get) error)
      throw error
    checkCancelled
    return client
  catch error =>
    let report ← client.close
    EIO.ofExcept <| report.finish (.error error)

/-- Scope an initialized session. The token controls startup. Preserve the
action's failure if cleanup also fails. -/
def Client.withSession (config : ClientConfig) (action : Client → EIO ClientError α)
    (cancel? : Option Std.CancellationToken := none) : EIO ClientError α := do
  let client ← Client.start config cancel?
  let result ← (action client).toBaseIO
  let report ← client.close
  EIO.ofExcept <| report.finish result

end Rosetta
