/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Framing
public import Rosetta.Protocol
public import Std.Sync.Mutex
public import Std.Sync.CancellationToken
import Std.Data.HashSet
import Rosetta.FileUri

public section

/-! Experimental stdio client. Transport state never protects blocking IO.
Document handles belong to one client and one admitted document version. -/
namespace Rosetta
open Lean

structure ClientConfig where
  command : String
  args : Array String := #[]
  root : System.FilePath
  env : Array (String × Option String) := #[]
  initializationOptions : Json := .null
  configuration : Array (String × Json) := #[]
  experimentalCapabilities : Json := .null
  /-- General notification methods whose latest params survive journal eviction.
  Configure before startup to include notifications sent during initialization. -/
  retainedNotificationMethods : Array String := #[]
  timeoutMs : Nat := 5000
  maxQueuedMessages : Nat := 128
  maxQueuedBytes : Nat := 8 * 1024 * 1024
  maxPendingRequests : Nat := 128
  maxInboundBytes : Nat := 16 * 1024 * 1024
  deriving BEq

def stdio : IO.Process.StdioConfig := {
  stdin := .piped, stdout := .piped, stderr := .piped }

private structure Outbound where
  payload : String
  requestId? : Option Nat := none
  deadline : Nat

private inductive OverlayOwner where
  | caller
  | scoped
  | awaitingClose
  deriving BEq

private structure Overlay extends OpenDocument where
  filePath? : Option System.FilePath
  owner : OverlayOwner

private def Overlay.requireCallerOwner (overlay : Overlay) : EIO ClientError Unit := do
  unless overlay.owner == .caller do
    throw <| ClientError.invalidInput "document belongs to a temporary scope"

private structure State where
  nextId : Nat := 0
  nextVersion : Int := 1
  pending : Std.HashMap Nat (Option (Except ClientError Json)) := {}
  documents : Std.HashMap String Overlay := {}
  queue : Array Outbound := #[]
  queuedBytes : Nat := 0
  active? : Option Outbound := none
  stopWriter : Bool := false
  latestNotifications : Std.HashMap String Json := {}
  notifications : Array Json := #[]
  droppedNotifications : Nat := 0
  failure? : Option ClientError := none
  closing : Bool := false

structure Client where
  private mk ::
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
  version : Int

/-- A caller-owned overlay. Editing returns the handle for the new version. -/
structure OwnedDocument extends Document where
  private mk ::

instance : Coe OwnedDocument Document := ⟨OwnedDocument.toDocument⟩

private def fail (s : State) (error : ClientError) : State :=
  { s with failure? := s.failure? <|> some error, queue := #[], queuedBytes := 0, stopWriter := true }

private def admit (s : State) (internal : Bool := false) : EIO ClientError Unit := do
  if s.closing && !internal then throw ClientError.closed
  if let some failure := s.failure? then throw failure

private def enqueue (config : ClientConfig) (s : State) (frame : Outbound) : EIO ClientError State := do
  if s.stopWriter then throw ClientError.disconnected
  if s.queue.size ≥ config.maxQueuedMessages ||
      s.queuedBytes + frame.payload.utf8ByteSize > config.maxQueuedBytes then
    throw ClientError.queueFull
  return { s with queue := s.queue.push frame, queuedBytes := s.queuedBytes + frame.payload.utf8ByteSize }

private def checkedDocument (s : State) (uri : String) (version : Int) : EIO ClientError Overlay := do
  let some doc := s.documents[uri]? | throw <| ClientError.staleDocument uri version none
  unless doc.version == version do throw <| ClientError.staleDocument uri version (some doc.version)
  return doc

private def checkedQueryDocument (s : State) (uri : String) (version : Int) : EIO ClientError Overlay := do
  let doc ← checkedDocument s uri version
  if doc.owner == .awaitingClose then throw <| ClientError.invalidInput "document is awaiting close"
  return doc

private def State.findOverlay? (s : State) (uri : String) (filePath? : Option System.FilePath) :
    Option (String × Overlay) := Id.run do
  if let some doc := s.documents[uri]? then return some (uri, doc)
  if let some filePath := filePath? then
    for (openUri, doc) in s.documents do
      if doc.filePath? == some filePath then return some (openUri, doc)
  return none

private def State.findDiagnosticOverlay? (s : State) (uri : String) (version? : Option Int) :
    Option (String × Overlay) := Id.run do
  if let some doc := s.documents[uri]? then return some (uri, doc)
  -- A versioned diagnostic can also address the canonical path captured at didOpen.
  let canonicalPath? := version?.bind fun _ => localFileUriPath? uri
  let mut target? := none
  for (openUri, doc) in s.documents do
    if version?.any (· != doc.version) then continue
    unless sameDocumentUri uri openUri || canonicalPath?.any (fun path => doc.filePath? == some path) do
      continue
    if target?.isSome then return none
    target? := some (openUri, doc)
  return target?

private def checkDocument (s : State) (document? : Option (String × Int)) : EIO ClientError Unit := do
  if let some (uri, expected) := document? then
    discard <| checkedQueryDocument s uri expected

private def protocol (value : Except String α) : EIO ClientError α :=
  EIO.ofExcept (value.mapError ClientError.protocol)

private def serializeCall (message : Option Json.Structured → JsonRpc.Message)
    (params? : Option Json) : String :=
  let json := match params? with
    | none => toJson (message none)
    | some (.arr items) => toJson (message (some (.arr items)))
    | some (.obj fields) => toJson (message (some (.obj fields)))
    -- The public client API also accepts explicit null and scalar params.
    | some params => (toJson (message none)).setObjVal! "params" params
  json.compress

private def notification (method : String) (params? : Option Json) : String :=
  serializeCall (JsonRpc.Message.notification method) params?

private def didCloseParams (uri : String) : Json :=
  toJson ({ textDocument := { uri } } : Lsp.DidCloseTextDocumentParams)

private def checkLifecycleMethod (method : String) : EIO ClientError Unit := do
  if #["textDocument/didOpen", "textDocument/didChange", "textDocument/didClose"].contains method then
    throw <| ClientError.invalidInput "use document lifecycle operations"

private partial def writeLoop (input : IO.FS.Stream) (state : Std.Mutex State) : EIO ClientError Unit := do
  try
    repeat
      let (frame?, stopped) ← state.atomically do
        let s ← get
        if s.stopWriter && s.queue.isEmpty then return (none, true)
        let some frame := s.queue[0]? | return (none, false)
        set { s with
          queue := s.queue.extract 1 s.queue.size
          queuedBytes := s.queuedBytes - frame.payload.utf8ByteSize }
        -- Cancelled requests that have not started writing never reach the peer.
        if frame.requestId?.any (fun id => !s.pending.contains id) then return (none, false)
        modify fun s => { s with active? := some frame }
        return (some frame, false)
      if stopped then break
      if let some frame := frame? then
        input.writeSerializedLspMessage frame.payload
        state.atomically do modify fun s => { s with active? := none }
      else IO.sleep 2
  catch error => state.atomically do
    modify fun s => { (fail s error) with active? := none }

private def waitForChildExit {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (timeoutMs : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  repeat
    if (← child.tryWait).isSome then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 2
  return false

private def isLiveGroupMember (group : Nat) (stat : ByteArray) : IO Bool := do
  -- The process name may contain parentheses and arbitrary non-UTF-8 bytes.
  let mut lastParen := none
  for i in [:stat.size] do
    if stat[i]! == ')'.toUInt8 then lastParen := some i
  let some i := lastParen | throw <| IO.userError "invalid proc process status"
  let some fields := String.fromUTF8? (stat.extract (i + 1) stat.size)
    | throw <| IO.userError "invalid proc process fields"
  let fields := (fields.split ' ').filter (!·.isEmpty)
  let header := (fields.take 4).toArray
  let (some status, some pgid, some session) :=
    (header[0]?, header[2]?.bind String.Slice.toNat?, header[3]?.bind String.Slice.toNat?)
    | throw <| IO.userError "invalid proc process group status"
  -- setsid makes both identifiers equal to the original leader PID. A group
  -- formed by setpgid in another session can reuse the PGID alone.
  unless pgid == group && session == group do return false
  unless status == "Z".toSlice || status == "X".toSlice do return true
  -- A zombie main thread can still have live siblings.
  let some threads := (fields.atIdxSlow? 17).bind String.Slice.toNat?
    | throw <| IO.userError "invalid proc process thread count"
  return threads > 1

private def readProcStat? (path : System.FilePath) : IO (Option ByteArray) := do
  try
    let handle ← IO.FS.Handle.mk path .read
    -- Procfs emits a short stat record and reports a file size of zero.
    let stat ← handle.read 4096
    return if stat.isEmpty then none else some stat
  catch error =>
    match error with
    -- A proc entry can vanish before open (ENOENT) or between open and read (ESRCH).
    | .noFileOrDirectory .. | .noSuchThing _ 3 _ => return none
    | _ => throw error

/-- A member can fork after a directory read and then exit or leave the session
before its stat is inspected. On a negative scan, check for newly visible PIDs
without reopening entries already inspected in this observation. -/
private def hasLiveGroupMember (group : UInt32) (deadline : Nat) : IO Bool := do
  let group := group.toNat
  let mut inspected : Std.HashSet String := {}
  let checkDeadline : IO Unit := do
    if (← IO.monoMsNow) ≥ deadline then
      throw <| IO.userError "process-group inspection timed out"
  repeat
    checkDeadline
    let mut foundNewPid := false
    for entry in ← System.FilePath.readDir "/proc" do
      if inspected.contains entry.fileName || entry.fileName.toNat?.isNone then continue
      checkDeadline
      inspected := inspected.insert entry.fileName
      foundNewPid := true
      if let some stat ← readProcStat? (entry.path / "stat") then
        if ← isLiveGroupMember group stat then return true
    unless foundNewPid do
      checkDeadline
      return false
  return false

private def groupScanTimeoutMs : Nat := 500
private def groupStopTimeoutMs : Nat := 500

private def groupHasStopped (group : UInt32) : IO Bool := do
  let deadline := (← IO.monoMsNow) + groupStopTimeoutMs
  repeat
    unless ← hasLiveGroupMember group deadline do return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 2
  return false

/-- Returns whether a signal was attempted and any errors. Lean 4.37 reaps the
leader in the background. Group signaling is best effort because Linux can
reuse the PGID once the last member exits, including between inspection and
signaling (leanprover/lean4#16418). Each session attempts the signal at most once. -/
private def forceTerminate {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (needed : IO Bool) : BaseIO (Bool × Array String) := do
  match ← needed.toBaseIO with
  | .error error => return (false, #[s!"could not determine whether to terminate: {error}"])
  | .ok false => return (false, #[])
  | .ok true =>
    if let .error error ← child.kill.toBaseIO then
      return (true, #[s!"force termination failed: {error}"])
    if System.Platform.isLinux then
      match ← (groupHasStopped child.pid).toBaseIO with
      | .ok true => pure ()
      | .ok false => return (true, #["could not confirm the process group stopped"])
      | .error error => return (true, #[s!"process-group inspection failed: {error}"])
    return (true, #[])

/-- A partially written frame cannot be cancelled and followed by another frame.
The watchdog retires the transport and may signal an observed live group. Close
waits for the watchdog to stop before deciding whether to send a signal itself. -/
private def watchWrites {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (state : Std.Mutex State) : BaseIO (Bool × Array String) := do
  repeat
    let now ← IO.monoMsNow
    let (expired, stopped) ← state.atomically do
      let s ← get
      if s.closing then return (false, true)
      if s.active?.any (fun frame => s.failure?.isSome || now ≥ frame.deadline) then
        set (fail s (.deadline "write"))
        return (true, false)
      return (false, s.stopWriter && s.active?.isNone)
    if expired then
      return ← forceTerminate child do
        if System.Platform.isLinux then
          hasLiveGroupMember child.pid ((← IO.monoMsNow) + groupScanTimeoutMs)
        else
          pure (← child.tryWait).isNone
    if stopped then return (false, #[])
    IO.sleep 2
  return (false, #[])

private def configurationResult (config : ClientConfig) (params : Json) : Json :=
  let items := (params.getObjValAs? (Array Json) "items").toOption.getD #[]
  .arr <| items.map fun item =>
    let configSection := (item.getObjValAs? String "section").toOption.getD ""
    (config.configuration.find? (·.1 == configSection)).map (·.2) |>.getD .null

private def dispatch (config : ClientConfig) (state : Std.Mutex State) (message : Json) : EIO ClientError Unit := do
  unless (message.getObjValAs? String "jsonrpc").toOption == some "2.0" do
    throw <| ClientError.protocol "invalid JSON-RPC version"
  if let .ok method := message.getObjValAs? String "method" then
    let params := (message.getObjVal? "params").toOption.getD .null
    if let .ok id := message.getObjVal? "id" then
      unless (fromJson? (α := String) id).isOk || (fromJson? (α := Int) id).isOk do
        throw <| ClientError.protocol "invalid server request id"
      let result? := match method with
        | "workspace/configuration" => some <| configurationResult config params
        | "workspace/workspaceFolders" => some <| toJson #[Json.mkObj [
            ("uri", toJson (System.Uri.pathToUri config.root : String)),
            ("name", toJson (config.root.fileName.getD "project"))]]
        | "window/showMessageRequest" => some Json.null
        | _ => none
      let reply := match result? with
        | some result => Json.mkObj [("jsonrpc", "2.0"), ("id", id), ("result", result)]
        | none => Json.mkObj [("jsonrpc", "2.0"), ("id", id),
            ("error", Json.mkObj [("code", toJson (-32601 : Int)),
              ("message", toJson s!"unsupported client method: {method}")])]
      let payload := reply.compress
      let deadline := (← IO.monoMsNow) + config.timeoutMs
      state.atomically do
        let s ← get
        unless s.stopWriter do set (← enqueue config s { payload, deadline })
    else if method == "textDocument/publishDiagnostics" then
      let params ← protocol <| fromJson? (α := Lsp.PublishDiagnosticsParams) params
      state.atomically do
        modify fun s => match s.findDiagnosticOverlay? params.uri params.version? with
          | none => s
          | some (uri, doc) =>
            let doc := { doc with toOpenDocument := doc.toOpenDocument.publish params }
            { s with documents := s.documents.insert uri doc }
    else state.atomically do
      if config.retainedNotificationMethods.contains method then
        modify fun s => { s with latestNotifications := s.latestNotifications.insert method params }
      modify fun s =>
        if s.notifications.size < 512 then { s with notifications := s.notifications.push message }
        else { s with
          notifications := (s.notifications.extract 1 s.notifications.size).push message
          droppedNotifications := s.droppedNotifications + 1 }
  else
    let id ← protocol <| message.getObjValAs? Nat "id"
    let result := message.getObjVal? "result"
    let error := message.getObjVal? "error"
    unless result.isOk != error.isOk do throw <| ClientError.protocol "response must contain exactly one result or error"
    let response ← if let .ok error := error then do
        let code ← protocol <| error.getObjValAs? Int "code"
        let message ← protocol <| error.getObjValAs? String "message"
        pure <| Except.error <| ClientError.server code message (error.getObjVal? "data").toOption
      else pure <| Except.ok (← protocol result)
    state.atomically do
      modify fun s =>
        if s.pending.contains id then { s with pending := s.pending.insert id (some response) }
        else s -- Late responses never answer another operation.

private partial def receiveLoop (config : ClientConfig) (output : IO.FS.Stream)
    (state : Std.Mutex State) : EIO ClientError Unit := do
  try
    repeat
      let raw ← Internal.readFrame output config.maxInboundBytes
      let message ← protocol (Json.parse raw)
      dispatch config state message
  catch error => state.atomically do modify (fail · error)

private partial def drainStderr (handle : IO.FS.Handle) (bytes : IO.Ref ByteArray) : IO Unit := do
  repeat
    let chunk ← handle.read 4096
    if chunk.isEmpty then break
    bytes.modify fun old =>
      let combined := old ++ chunk
      combined.extract (combined.size - min combined.size 65536) combined.size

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

private def Client.cancel (client : Client) (id : Nat) : EIO ClientError Unit := do
  let deadline := (← IO.monoMsNow) + client.config.timeoutMs
  let payload := notification "$/cancelRequest" (some (Json.mkObj [("id", toJson id)]))
  client.state.atomically do
    let s ← get
    unless s.pending.contains id do return ()
    modify fun s => { s with pending := s.pending.erase id }
    let s ← get
    if s.closing then return ()
    if s.active?.any (·.requestId? == some id) then
      set <| fail s .disconnected
      return () -- The tracked watchdog handles termination, never this caller.
    unless s.stopWriter do
      try set (← enqueue client.config s { payload, deadline })
      catch _ => set <| fail s .queueFull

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
  client.state.atomically do
    if (← IO.monoMsNow) ≥ deadline then throw <| ClientError.deadline method
    let s ← get
    admit s internal
    checkDocument s document?
    if s.pending.size ≥ client.config.maxPendingRequests then
      throw ClientError.pendingFull
    let s ← enqueue client.config s { payload, requestId? := some id, deadline }
    set { s with pending := s.pending.insert id none }
  try
    repeat
      if ← cancellationRequested cancel? then throw <| ClientError.cancelled method
      if (← IO.monoMsNow) ≥ deadline then throw <| ClientError.deadline method
      let response? ← client.state.atomically do
        let s ← get
        admit s internal
        checkDocument s document?
        let response? := s.pending[id]?.join
        if response?.isSome then modify fun s => { s with pending := s.pending.erase id }
        return response?
      if let some response := response? then return ← EIO.ofExcept response
      IO.sleep 2
    throw <| ClientError.protocol "unreachable request loop"
  catch error =>
    if cancelOnWire then client.cancel id
    throw error

/-- Workspace/session operation. Document operations require a versioned handle.
Return its result, or a structured server error retaining the code and data. -/
def Client.request (client : Client) (method : String) (params : Json)
    (timeoutMs : Nat := client.config.timeoutMs) (cancel? : Option Std.CancellationToken := none) : EIO ClientError Json := do
  checkLifecycleMethod method
  if (params.getObjVal? "textDocument").isOk then
    throw <| ClientError.invalidInput "document requests require a document handle"
  client.requestCore method (some params) timeoutMs cancel?

/-- Reject mismatched URIs and stale handles at both admission and delivery.
The handle itself selects the owning client; it cannot be reused in another one. -/
def Document.request (document : Document) (method : String) (params : Json)
    (timeoutMs : Nat := document.client.config.timeoutMs) (cancel? : Option Std.CancellationToken := none) : EIO ClientError Json := do
  checkLifecycleMethod method
  unless (params.getObjVal? "textDocument" >>= (·.getObjValAs? String "uri")).toOption == some document.uri do
    throw <| ClientError.invalidInput "request URI does not match document handle"
  if let .ok raw := params.getObjVal? "textDocument" >>= (·.getObjVal? "version") then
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
      return .borrowed { client, uri, version := doc.version }
    let filePath? ← EIO.ofExcept fileIdentity
    let version := s.nextVersion
    let payload := notification "textDocument/didOpen" <| some <| Json.mkObj [
      ("textDocument", Json.mkObj [("uri", toJson uri), ("languageId", toJson languageId),
        ("version", toJson version), ("text", toJson text)])]
    let s ← enqueue client.config s { payload, deadline }
    let owner := if temporary then OverlayOwner.scoped else OverlayOwner.caller
    set { s with
      nextVersion := version + 1
      documents := s.documents.insert uri { languageId, version, text, filePath?, owner } }
    return .opened { client, uri, version }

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
      documents := s.documents.insert document.uri { doc with version, text, diagnostics? := none } }
    return version
  return { document with version }

private def Document.closeCore (document : Document) (owner : OverlayOwner) : EIO ClientError Unit := do
  let client := document.client
  let payload := notification "textDocument/didClose" (some (didCloseParams document.uri))
  let releaseScope := owner == .scoped
  let retryDeadline := (← IO.monoMsNow) + client.config.timeoutMs
  let mut retry := false
  repeat
    let closed ← client.state.atomically do
      let s ← get
      admit s
      let doc ← checkedDocument s document.uri document.version
      unless doc.owner == owner do
        throw <| ClientError.invalidInput (if owner == .awaitingClose then "document is not awaiting close"
          else "document ownership does not match the close operation")
      let now ← IO.monoMsNow
      if retry && now ≥ retryDeadline then
        set { s with documents := s.documents.insert document.uri { doc with owner := .awaitingClose } }
        throw ClientError.queueFull
      try
        let s ← enqueue client.config s { payload, deadline := now + client.config.timeoutMs }
        set { s with documents := s.documents.erase document.uri }
        return true
      catch
      | .queueFull => if releaseScope then return false else throw ClientError.queueFull
      | error => throw error
    if closed then return
    retry := true
    let now ← IO.monoMsNow
    if now < retryDeadline then IO.sleep (min 2 (retryDeadline - now)).toUInt32

/-- Close a caller-owned overlay, checking that its version is still current. -/
def OwnedDocument.close (document : OwnedDocument) : EIO ClientError Unit :=
  document.toDocument.closeCore .caller

/-- The exact text belonging to this admitted document version. -/
def Document.text (document : Document) : EIO ClientError String := do
  return (← document.snapshot).text

/-- The language of this admitted document version. -/
def Document.languageId (document : Document) : EIO ClientError String := do
  return (← document.snapshot).languageId

/-- Find the currently admitted version for a URI or local file alias.
The query handle uses the URI supplied when the document was opened. A path
that cannot be resolved does not match an alias. -/
def Client.document? (client : Client) (uri : String) : EIO ClientError (Option Document) := do
  let lookup (filePath? : Option System.FilePath) : EIO ClientError (Option Document) :=
    client.state.atomically do
      let s ← get
      admit s
      return (s.findOverlay? uri filePath?).map fun (uri, doc) => { client, uri, version := doc.version }
  if let some document ← lookup none then return some document
  let .ok (some filePath) ← (fileIdentity? uri).toBaseIO | return none
  lookup (some filePath)

/-- Retry closing a temporary overlay whose release could not admit its close.
Pass the original wire URI and version from `ClientError.documentCleanup`. -/
def Client.retryDocumentClose (client : Client) (uri : String) (version : Int) : EIO ClientError Unit := do
  let document : Document := { client, uri, version }
  document.closeCore .awaitingClose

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
  | .opened document => document.withRelease (document.closeCore .scoped) action
  | .borrowed document => document.withBorrowed languageId action (some text)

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

private def waitFor (timeoutMs : Nat) (ready : BaseIO Bool) : BaseIO Bool := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  repeat
    if ← ready then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 2
  return false

private def Client.pipesStopped (client : Client) : BaseIO Bool := do
  let workers ← client.workerStatus
  return workers.reader && workers.writer && workers.stderr

private def Client.closeCore (client : Client) : IO CloseReport := do
  let uris ← client.state.atomically do
    let s ← get
    set { s with pending := {}, documents := {} }
    return s.documents.toList.map (·.1)
  for uri in uris do
    discard <| (client.notifyCore "textDocument/didClose" (some (didCloseParams uri)) true).toBaseIO
  discard <| (client.requestCore "shutdown" none 500 none none true).toBaseIO
  discard <| (client.notifyCore "exit" none true).toBaseIO
  client.state.atomically do modify fun s => { s with stopWriter := true }
  let watchdogWaitMs := groupScanTimeoutMs + groupStopTimeoutMs + 200
  let watchdogJoined ← waitFor watchdogWaitMs (IO.hasFinished client.watchdog)
  let (forced, errors) ← if watchdogJoined then do
    let (forced, watchdogErrors) ← IO.wait client.watchdog
    if forced then pure (true, watchdogErrors)
    else
      let (forced, errors) ← forceTerminate client.child do
        let leaderExited ← waitForChildExit client.child 500
        -- On Linux, require a live member even after a timeout because the
        -- runtime's exit callback may be delayed. An escaped descendant can
        -- keep pipes open after the entire group has exited.
        if System.Platform.isLinux then
          hasLiveGroupMember client.child.pid ((← IO.monoMsNow) + groupScanTimeoutMs)
        else
          pure !leaderExited
      pure (forced, watchdogErrors ++ errors)
  else pure (false, #["termination watchdog exceeded its join deadline"])
  let mut errors := errors
  let reaped ← match ← (waitForChildExit client.child 500).toBaseIO with
    | .ok reaped => pure reaped
    | .error error =>
      errors := errors.push s!"could not confirm child exit: {error}"
      pure false
  discard <| waitFor 500 client.pipesStopped
  let workers ← client.workerStatus
  if !watchdogJoined && workers.watchdog then
    let (forced, watchdogErrors) ← IO.wait client.watchdog
    return { reaped, workers, forced, errors := errors ++ watchdogErrors }
  return { reaped, workers, forced, errors }

/-- One caller owns cleanup; concurrent and repeated callers share its report.
Closing rejects new work and invalidates all document handles immediately. -/
def Client.close (client : Client) : BaseIO CloseReport := do
  let owner ← client.state.atomically do
    let s ← get
    if s.closing then return false
    set { s with closing := true }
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
  let state ← Std.Mutex.new ({} : State)
  let stderrBytes ← IO.mkRef ByteArray.empty
  let stderrReader ← IO.asTask (drainStderr child.stderr stderrBytes) .dedicated
  let reader ← EIO.asTask
    (receiveLoop config (IO.FS.Stream.ofHandle child.stdout) state) .dedicated
  let writer ← EIO.asTask (writeLoop input state) .dedicated
  let watchdog ← BaseIO.asTask (watchWrites child state) .dedicated
  let cleanup ← IO.Promise.new
  let initializeResult ← IO.mkRef Json.null
  let client : Client := {
    child, state, reader, writer, watchdog,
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
      state.atomically do modify (fail · error)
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
