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
import Rosetta.FileUri
import all Rosetta.Process

namespace Rosetta
open Lean

public structure ClientConfig where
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
  /-- Per-stage shutdown grace timeout in milliseconds used by `Client.close`
  for LSP `shutdown`, child exit wait, and pipe drain. -/
  closeTimeoutMs : Nat := 500
  maxQueuedMessages : Nat := 128
  maxQueuedBytes : Nat := 8 * 1024 * 1024
  maxPendingRequests : Nat := 128
  maxInboundBytes : Nat := 16 * 1024 * 1024
  deriving BEq

namespace Internal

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
  isInitialForResource : Bool := true

private def Overlay.requireCallerOwner (overlay : Overlay) : EIO ClientError Unit := do
  unless overlay.owner == .caller do
    throw <| ClientError.invalidInput "document belongs to a temporary scope"

private structure PendingEntry where
  ready : Std.CancellationToken
  documentUri? : Option String := none
  response? : Option (Except ClientError Json) := none

private structure State where
  nextId : Nat := 0
  nextVersion : Int := 1
  pending : Std.HashMap Nat PendingEntry := {}
  documents : Std.HashMap String Overlay := {}
  openedResources : Std.HashSet String := {}
  queue : Array Outbound := #[]
  cancelQueue : Array Outbound := #[]
  queuedBytes : Nat := 0
  active? : Option Outbound := none
  stopWriter : Bool := false
  writeWakeup : Std.Condvar
  watchWakeup : Std.Condvar
  latestNotifications : Std.HashMap String Json := {}
  notifications : Array Json := #[]
  droppedNotifications : Nat := 0
  failure? : Option ClientError := none
  closing : Bool := false
  terminationClaimed : Bool := false
  terminationSignaled : Bool := false

private def wakePending (s : State) : BaseIO Unit := do
  for (_, entry) in s.pending do
    entry.ready.cancel

private def wakePendingForUri (s : State) (uri : String) : BaseIO Unit := do
  for (_, entry) in s.pending do
    if entry.documentUri? == some uri then
      entry.ready.cancel

private def fail (s : State) (error : ClientError) : State :=
  { s with failure? := s.failure? <|> some error, queue := #[], cancelQueue := #[], queuedBytes := 0, stopWriter := true }

private def failState (s : State) (error : ClientError) : BaseIO State := do
  let s := fail s error
  wakePending s
  s.writeWakeup.notifyOne
  s.watchWakeup.notifyOne
  return s

private def admit (s : State) (internal : Bool := false) : EIO ClientError Unit := do
  if s.closing && !internal then throw ClientError.closed
  if let some failure := s.failure? then throw failure

private def enqueue (config : ClientConfig) (s : State) (frame : Outbound) : EIO ClientError State := do
  if s.stopWriter then throw ClientError.disconnected
  if s.queue.size ≥ config.maxQueuedMessages ||
      s.queuedBytes + frame.payload.utf8ByteSize > config.maxQueuedBytes then
    throw ClientError.queueFull
  let s := { s with queue := s.queue.push frame, queuedBytes := s.queuedBytes + frame.payload.utf8ByteSize }
  s.writeWakeup.notifyOne
  return s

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

private partial def writeLoop (input : IO.FS.Stream) (state : Std.Mutex State)
    (writeWakeup : Std.Condvar) : EIO ClientError Unit := do
  try
    repeat
      let (frame?, stopped) ← state.atomicallyOnce writeWakeup
        (do let s ← get; return s.stopWriter || !s.cancelQueue.isEmpty || !s.queue.isEmpty) do
        let s ← get
        if s.stopWriter && s.cancelQueue.isEmpty && s.queue.isEmpty then return (none, true)
        if let some frame := s.cancelQueue[0]? then
          set { s with
            cancelQueue := s.cancelQueue.extract 1 s.cancelQueue.size
            active? := some frame }
          s.watchWakeup.notifyOne
          return (some frame, false)
        let some frame := s.queue[0]? | return (none, false)
        set { s with
          queue := s.queue.extract 1 s.queue.size
          queuedBytes := s.queuedBytes - frame.payload.utf8ByteSize }
        -- Cancelled requests that have not started writing never reach the peer.
        if frame.requestId?.any (fun id => !s.pending.contains id) then return (none, false)
        modify fun s => { s with active? := some frame }
        s.watchWakeup.notifyOne
        return (some frame, false)
      if stopped then break
      if let some frame := frame? then
        input.writeSerializedLspMessage frame.payload
        state.atomically do modify fun s => { s with active? := none }
  catch error => state.atomically do
    let s ← failState (← get) error
    set { s with active? := none }

/-- A partially written frame cannot be cancelled and followed by another frame.
The watchdog parks on `watchWakeup` while no write is in flight (zero idle
polling), polls every 2 ms only while an outbound write is active, retires the
transport on write timeout/failure, and may claim forced termination under the
state mutex. Close claims termination if the watchdog has not already done so. -/
private def watchWrites {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (state : Std.Mutex State) (watchWakeup : Std.Condvar) : BaseIO (Bool × Array String) := do
  repeat
    let (claimKill, stopped, waitMs?) ← state.atomicallyOnce watchWakeup
      (do
        let s ← get
        return s.closing || s.terminationClaimed || s.active?.isSome || s.stopWriter) do
      let s ← get
      if s.closing || s.terminationClaimed then return (false, true, none)
      if let some frame := s.active? then
        let now ← IO.monoMsNow
        if s.failure?.isSome || now ≥ frame.deadline then
          let s ← failState s (.deadline "write")
          set { s with terminationClaimed := true }
          return (true, false, none)
        return (false, false, some (min 2 (frame.deadline - now)))
      return (false, s.stopWriter, none)
    if claimKill then
      return ← forceTerminate child (do pure (← child.tryWait).isNone)
        (state.atomically do modify fun s => { s with terminationSignaled := true })
    if stopped then return (false, #[])
    if let some ms := waitMs? then
      IO.sleep ms.toUInt32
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
        unless s.stopWriter do
          match ← (enqueue config s { payload, deadline }).toBaseIO with
          | .ok s => set s
          | .error .queueFull =>
            -- Retiring the transport on a server-reply overflow must never leave
            -- `failure? := some .queueFull` (which callers treat as retryable
            -- backpressure). Classify as a terminal protocol error so sessions
            -- clear handles cleanly without triggering restart loops.
            throw <| ClientError.protocol "server reply exceeded outbound transport queue capacity"
          | .error err => throw err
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
      let s ← get
      if let some entry := s.pending[id]? then
        set { s with pending := s.pending.insert id { entry with response? := some response } }
        entry.ready.cancel

private partial def receiveLoop (config : ClientConfig) (output : IO.FS.Stream)
    (state : Std.Mutex State) : EIO ClientError Unit := do
  try
    repeat
      let raw ← readFrame output config.maxInboundBytes
      let message ← protocol (Json.parse raw)
      dispatch config state message
  catch error => state.atomically do set (← failState (← get) error)

end Internal
end Rosetta
