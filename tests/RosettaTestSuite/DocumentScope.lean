/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta
import RosettaTestSupport

open Lean Rosetta
open RosettaTestSupport (check range awaitNotification failsWith heldParams)

namespace RosettaTestSuite.DocumentScope

private def scopeRequest (client : Client) (method : String := "test/scope-state") : EIO ClientError Json := do
  let deadline := (← IO.monoMsNow) + client.config.timeoutMs
  repeat
    match ← (client.request method .null).toBaseIO with
    | .ok result => return result
    | .error .queueFull =>
      if (← IO.monoMsNow) ≥ deadline then throw .queueFull
      IO.sleep 2
    | .error error => throw error
  throw <| ClientError.protocol "unreachable scope request loop"

example (client : Client) (_owner : OwnedDocument) : EIO ClientError Unit :=
  client.withDocument "file:///example" "test" "" fun document => by
    fail_if_success exact document.change "changed" *> pure ()
    fail_if_success exact document.close
    fail_if_success exact (show OwnedDocument from { toDocument := document }).close
    fail_if_success exact (show OwnedDocument from { _owner with toDocument := document }).close
    exact pure ()

private def scopeOwnershipChecks (config : ClientConfig) (uri alias : String) : EIO ClientError Unit :=
  Client.withSession config fun client => do
    let overlayText := "overlay"
    let called ← IO.mkRef false
    let contender (_ : Document) : EIO ClientError Unit := do called.set true
    let rejectsScope := fun error : ClientError => error matches .invalidInput _
    let former ← client.withDocument alias "test" overlayText fun document => do
      check (← failsWith (client.withDocument uri "test" overlayText contender) rejectsScope)
        "a second scope accepted the first scope's temporary overlay"
      let some active ← client.document? uri | throw <| ClientError.protocol "missing scoped overlay"
      check (← failsWith (active.withBorrowed "test" contender) rejectsScope)
        "a lookup permitted borrowing an active temporary overlay"
      check (!(← called.get)) "a competing scope ran its callback on a temporary overlay"
      check (← failsWith (client.retryDocumentClose document.uri document.version) rejectsScope)
        "explicit close recovery closed an active temporary overlay"
      let requiresLifecycle := fun error : ClientError =>
        error matches .invalidInput "use document lifecycle operations"
      for method in #["textDocument/didOpen", "textDocument/didChange", "textDocument/didClose"] do
        check (← failsWith (document.request method (heldParams document "lifecycle")) requiresLifecycle)
          s!"a scoped query admitted the lifecycle method {method}"
        check (← failsWith (client.request method .null) requiresLifecycle)
          s!"a session query admitted the lifecycle method {method}"
      let requested := range 0 1 0 5
      let snap ← snapshotRange document requested { maxQueriesPerCodeBlock := 0 }
      check (snap.languageId == "test" && snap.uri == alias && snap.range == requested &&
        snap.text == "verl")
        "the scoped snapshot did not use the versioned overlay text and wire URI"
      -- The reply follows both diagnostics, including the stale one.
      let state ← scopeRequest client
      check (state.getObjValD "documents" == Json.mkObj [(alias, toJson overlayText)])
        "the peer did not receive the expected wire overlay"
      let some snapshot ← document.diagnostics | throw <| ClientError.protocol "missing canonical push diagnostics"
      check (snapshot.version? == some document.version &&
        snapshot.diagnostics.map (·.message) == #["current canonical warning"])
        "canonical push diagnostics did not preserve the current version"
      return document
    check ((← client.document? uri).isNone) "the temporary overlay survived scope release"
    let isStale := fun error : ClientError => error matches .staleDocument _ _ _
    check (← failsWith former.text isStale) "the released scope still exposed its text"
    let owner ← client.openDocument alias "test" overlayText
    check (← failsWith (snapshotRange former (range 0 0 0 1) { maxQueriesPerCodeBlock := 0 }) isStale)
      "reopening the overlay revived the released scope's snapshot"
    check (← failsWith (client.retryDocumentClose owner.uri owner.version) rejectsScope)
      "explicit close recovery closed a caller-owned overlay"
    client.withDocument uri "test" overlayText fun first =>
      client.withDocument alias "test" overlayText fun second =>
        check (first.uri == alias && second.uri == alias &&
          first.version == owner.version && second.version == owner.version)
          "overlapping scopes did not share the caller's alias overlay"
    check ((← owner.text) == overlayText) "release changed the caller's shared overlay"
    owner.close

private def saturateScopeQueue (client : Client)
    (writes : IO.Ref (Array (Task (Except ClientError Json)))) : EIO ClientError Unit := do
  let ping := fun params => client.request "test/scope-ping" params 15000
  discard <| scopeRequest client "test/scope-pause"
  let payload := String.ofList (List.replicate (2 * 1024 * 1024) 'x')
  let blocked ← EIO.asTask (ping (toJson payload)) .dedicated
  awaitNotification client "test/scope-write-started"
  -- Exactly one filler can take the only queue slot behind the stalled write.
  let first ← EIO.asTask (ping .null) .dedicated
  let second ← EIO.asTask (ping .null) .dedicated
  writes.set #[blocked, first, second]
  check ((← IO.waitAny [first, second]) matches .error .queueFull)
    "the stalled writer failed to saturate the outbound queue"

private def drainScopeWrites (writes : IO.Ref (Array (Task (Except ClientError Json)))) :
    EIO ClientError Unit := do
  for task in ← writes.get do
    check (match ← IO.wait task with | .ok (.bool true) | .error .queueFull => true | _ => false)
      "the peer did not finish draining the stalled writer"
  writes.set #[]

private def scopeQueueChecks (config : ClientConfig) (uri : String) (expire : Bool) : EIO ClientError Unit :=
  Client.withSession { config with maxQueuedMessages := 1, timeoutMs := 2500 } fun client => do
    let initial ← scopeRequest client
    let resume := IO.FS.writeFile (config.root / "resume") ""
    let writes ← IO.mkRef (#[] : Array (Task (Except ClientError Json)))
    let scopeVersion ← IO.mkRef (none : Option Int)
    try
      let result ← (client.withDocument uri "test" "first overlay" fun document => do
        scopeVersion.set (some document.version)
        saturateScopeQueue client writes
        if expire then throw <| ClientError.invalidInput "scoped callback failed"
        -- Leave the queue full as the callback finishes, then let the writer drain.
        discard <| IO.asTask (IO.sleep 125 *> resume) .dedicated
        ).toBaseIO
      let recovery? ← if expire then do
        let .error (.documentCleanup cleanupUri cleanupVersion .queueFull
            (some (.invalidInput "scoped callback failed"))) := result
          | throw <| ClientError.protocol "expired scoped release lost the queue or callback error"
        check (cleanupUri == uri && (← scopeVersion.get) == some cleanupVersion)
          "expired scoped release reported the wrong document identity"
        let some pending ← client.document? uri | throw <| ClientError.protocol "missing recoverable overlay"
        let rejectsScope := fun error : ClientError => error matches .invalidInput _
        check (← failsWith (client.withDocument uri "test" "first overlay" fun _ => pure ()) rejectsScope)
          "another scope borrowed an overlay awaiting close"
        check (← failsWith (pending.withBorrowed "test" fun _ => pure ()) rejectsScope)
          "a looked-up handle borrowed an overlay awaiting close"
        check (← failsWith pending.text (fun error => error matches .invalidInput "document is awaiting close"))
          "a looked-up handle exposed an overlay awaiting close"
        resume
        let stillOpen ← scopeRequest client
        check (stillOpen.getObjValD "documents" == Json.mkObj [(uri, "first overlay")])
          "the peer forgot the recoverable overlay before explicit close"
        check (← failsWith (client.retryDocumentClose cleanupUri (cleanupVersion + 1))
          (fun error => error matches .staleDocument _ _ _))
          "close recovery accepted the wrong overlay version"
        client.retryDocumentClose cleanupUri cleanupVersion
        pure (some (cleanupUri, cleanupVersion))
      else do
        check result.isOk "transient queue pressure prevented scoped close"
        pure none
      drainScopeWrites writes
      check ((← scopeRequest client) == initial && (← client.document? uri).isNone)
        "scoped close left an overlay or changed the server process"
      client.withDocument uri "test" "second overlay" fun replacement => do
        if let some (cleanupUri, cleanupVersion) := recovery? then
          check (← failsWith (client.retryDocumentClose cleanupUri cleanupVersion) (fun error =>
            match error with
            | .staleDocument actual expected current? =>
              actual == cleanupUri && expected == cleanupVersion && current? == some replacement.version
            | _ => false)) "retrying the previous close affected the new overlay version"
        let state ← scopeRequest client
        check (state.getObjValD "documents" == Json.mkObj [(uri, "second overlay")])
          "the recovered session failed to open a new overlay for the same URI"
      check ((← scopeRequest client) == initial) "the second scoped close left an overlay open"
    finally
      resume

private def documentSessionReleaseQueueChecks (config : ClientConfig) (file : System.FilePath)
    (uri : String) : EIO ClientError Unit :=
  Client.withSession { config with maxQueuedMessages := 1, timeoutMs := 2500 } fun client => do
    let initial ← scopeRequest client
    let resume := IO.FS.writeFile (config.root / "resume") ""
    let writes ← IO.mkRef (#[] : Array (Task (Except ClientError Json)))
    let profile : ContextProfile := {
      key := "ds", languageId := "test"
      client := { config with maxQueuedMessages := 1, timeoutMs := 2500 }
      overlay := AnalysisOverlay.static file
      collectDiagnostics := fun _ _ => pure { coverage := "scope", diagnostics := #[] } }
    let req1 : Request := {
      key := "r1", context := "ds", kind := .code, text := "first overlay\n"
      origins := #[⟨"authored", 0, 0⟩, ⟨"authored", 1, 0⟩] }
    let req2 : Request := {
      key := "r2", context := "ds", kind := .code, text := "second overlay\n"
      origins := #[⟨"authored", 0, 0⟩, ⟨"authored", 1, 0⟩] }
    try
      let session ← DocumentSession.new client
      let (_, active?) ← session.analyze profile #[req1] { maxQueriesPerCodeBlock := 0 }
      let some active := active? | throw <| ClientError.protocol "DocumentSession.analyze returned none"
      saturateScopeQueue client writes
      check (← failsWith session.release (fun err => err matches .queueFull))
        "DocumentSession.release did not report queueFull under queue saturation"
      check ((← client.document? uri).isSome && (← active.document.text) == active.projection.text)
        "DocumentSession.release lost or invalidated overlay on retryable queueFull"
      resume
      drainScopeWrites writes
      session.release
      check ((← client.document? uri).isNone && (← scopeRequest client) == initial)
        "DocumentSession.release retry did not close retained overlay"
      check (← failsWith active.document.text (fun err => err matches .staleDocument _ _ _))
        "released DocumentSession overlay did not invalidate ActiveAnalysis"
      client.withDocumentSession fun session2 => do
        let (_, active2?) ← session2.analyze profile #[req2] { maxQueriesPerCodeBlock := 0 }
        let some active2 := active2? | throw <| ClientError.protocol "reopened DocumentSession returned none"
        let state ← scopeRequest client
        check (state.getObjValD "documents" == Json.mkObj [(uri, active2.projection.text)])
          "reopened DocumentSession after release failed on the borrowed client"
      check ((← scopeRequest client) == initial && (← client.document? uri).isNone)
        "reopened DocumentSession left an overlay open"
    finally
      resume

private def documentSessionWithOverlayQueueChecks (config : ClientConfig) (file : System.FilePath)
    (uri : String) (expire : Bool) : EIO ClientError Unit :=
  Client.withSession { config with maxQueuedMessages := 1, timeoutMs := 2500 } fun client => do
    let initial ← scopeRequest client
    let resume := IO.FS.writeFile (config.root / "resume") ""
    let writes ← IO.mkRef (#[] : Array (Task (Except ClientError Json)))
    let scopeVersion ← IO.mkRef (none : Option Int)
    let profile : ContextProfile := {
      key := "ds", languageId := "test"
      client := { config with maxQueuedMessages := 1, timeoutMs := 2500 }
      overlay := AnalysisOverlay.static file
      collectDiagnostics := fun _ _ => pure { coverage := "scope", diagnostics := #[] } }
    let req1 : Request := {
      key := "r1", context := "ds", kind := .code, text := "first overlay\n"
      origins := #[⟨"authored", 0, 0⟩, ⟨"authored", 1, 0⟩] }
    let req2 : Request := {
      key := "r2", context := "ds", kind := .code, text := "second overlay\n"
      origins := #[⟨"authored", 0, 0⟩, ⟨"authored", 1, 0⟩] }
    try
      let active1TextRef ← IO.mkRef ""
      let result ← (client.withDocumentSession fun session => do
        let (_, active?) ← session.analyze profile #[req1] { maxQueriesPerCodeBlock := 0 }
        let some active := active? | throw <| ClientError.protocol "withDocumentSession analyze returned none"
        active1TextRef.set active.projection.text
        scopeVersion.set (some active.document.version)
        saturateScopeQueue client writes
        if expire then throw <| ClientError.invalidInput "session callback failed"
        discard <| IO.asTask (IO.sleep 125 *> resume) .dedicated).toBaseIO
      let active1Text ← active1TextRef.get
      let recovery? ← if expire then do
        let .error (.documentCleanup cleanupUri cleanupVersion .queueFull
            (some (.invalidInput "session callback failed"))) := result
          | throw <| ClientError.protocol "expired Client.withDocumentSession lost queue or callback error"
        check (cleanupUri == uri && (← scopeVersion.get) == some cleanupVersion)
          "expired Client.withDocumentSession reported wrong document identity"
        let some pending ← client.document? uri | throw <| ClientError.protocol "missing awaitingClose overlay"
        check (← failsWith pending.text (fun err => err matches .invalidInput "document is awaiting close"))
          "awaitingClose overlay remained readable after withDocumentSession exhaustion"
        resume
        drainScopeWrites writes
        let stillOpen ← scopeRequest client
        check (stillOpen.getObjValD "documents" == Json.mkObj [(uri, active1Text)])
          "peer forgot awaitingClose overlay before retryDocumentClose"
        client.retryDocumentClose cleanupUri cleanupVersion
        pure (some (cleanupUri, cleanupVersion))
      else do
        check result.isOk "transient queue pressure prevented Client.withDocumentSession close"
        drainScopeWrites writes
        pure none
      check ((← scopeRequest client) == initial && (← client.document? uri).isNone)
        "DocumentSession cleanup left an overlay open on the borrowed client"
      -- Reopening the same URI on the same borrowed client succeeds cleanly.
      client.withDocumentSession fun session => do
        let (_, active2?) ← session.analyze profile #[req2] { maxQueriesPerCodeBlock := 0 }
        let some active2 := active2? | throw <| ClientError.protocol "reopened DocumentSession returned none"
        if let some (cleanupUri, cleanupVersion) := recovery? then
          check (← failsWith (client.retryDocumentClose cleanupUri cleanupVersion) (fun err =>
            match err with
            | .staleDocument actual expected current? =>
              actual == cleanupUri && expected == cleanupVersion && current? == some active2.document.version
            | _ => false))
            "retrying old close affected reopened DocumentSession overlay"
        let state ← scopeRequest client
        check (state.getObjValD "documents" == Json.mkObj [(uri, active2.projection.text)])
          "reopened DocumentSession did not open the same URI on the borrowed client"
      check ((← scopeRequest client) == initial && (← client.document? uri).isNone)
        "second Client.withDocumentSession left an overlay open"
    finally
      resume

private def documentSessionCancellationChecks (server : System.FilePath) (root : System.FilePath) :
    EIO ClientError Unit := do
  let file := root / "Warm.mock"
  let uri := System.Uri.pathToUri file
  let config : ClientConfig := {
    command := "python3", args := #[server.toString], root
    initializationOptions := Json.mkObj [("mode", "analysis")] }
  let baseProfile : ContextProfile := {
    key := "ds-cancel", languageId := "test"
    client := config
    overlay := AnalysisOverlay.static file
    collectDiagnostics := fun _ _ => pure { coverage := "analysis", diagnostics := #[] } }
  let mkReq (text : String) : Request := {
    key := "r1", context := "ds-cancel", kind := .code, text
    origins := #[⟨"authored", 0, 0⟩, ⟨"authored", 1, 0⟩] }
  Client.withSession config fun client => do
    -- (a) Cancellation inside `profile.overlay` on first `analyze` must not open any overlay.
    client.withDocumentSession fun session => do
      let tk0 ← Std.CancellationToken.new
      let cancelFirst : ContextProfile := {
        baseProfile with
        overlay := do
          tk0.cancel
          baseProfile.overlay }
      check (← failsWith (session.analyze cancelFirst #[mkReq "initial\n"]
          { maxQueriesPerCodeBlock := 0, cancel? := some tk0 })
        (fun err => err matches .cancelled _))
        "first DocumentSession.analyze did not cancel after overlay preparation"
      check ((← client.document? uri).isNone)
        "cancelled first DocumentSession.analyze opened an overlay despite cancellation"
      -- (b) After opening `"initial\n"`, cancellation inside `profile.overlay` on `"replacement\n"`
      -- must leave prior text, version, and `ActiveAnalysis.hover` intact.
      let (_, active1?) ← session.analyze baseProfile #[mkReq "initial\n"] { maxQueriesPerCodeBlock := 0 }
      let some active1 := active1? | throw <| ClientError.protocol "initial DocumentSession.analyze returned none"
      let initialVersion := active1.document.version
      let initialText := active1.projection.text
      let tk1 ← Std.CancellationToken.new
      let cancelSecond : ContextProfile := {
        baseProfile with
        overlay := do
          tk1.cancel
          baseProfile.overlay }
      check (← failsWith (session.analyze cancelSecond #[mkReq "replacement\n"]
          { maxQueriesPerCodeBlock := 0, cancel? := some tk1 })
        (fun err => err matches .cancelled _))
        "second DocumentSession.analyze did not cancel before syncOverlay"
      let some currentDoc ← client.document? uri
        | throw <| ClientError.protocol "cancelled second DocumentSession.analyze closed prior overlay"
      check (currentDoc.version == initialVersion && (← currentDoc.text) == initialText)
        "cancelled second DocumentSession.analyze mutated prior overlay version or text"
      let hover? ← active1.hover "r1" ⟨0, 0⟩
      check (hover?.any (fun h => h.text == "mock hover initial"))
        "cancelled second DocumentSession.analyze broke prior ActiveAnalysis.hover"

private def documentSessionServerReplyOverflowChecks (server : System.FilePath) (root : System.FilePath) :
    EIO ClientError Unit := do
  let file := root / "Overflow.mock"
  let uri := System.Uri.pathToUri file
  let largeConfig := String.ofList (List.replicate 5000 'x')
  let config : ClientConfig := {
    command := "python3", args := #[server.toString], root
    maxQueuedBytes := 4096, timeoutMs := 2500
    configuration := #[("large", toJson largeConfig)]
    initializationOptions := Json.mkObj [("mode", "scope"), ("configOverflow", true)] }
  let waitDisconnected (client : Client) : BaseIO Unit := do
    let deadline := (← IO.monoMsNow) + 3000
    while (← client.isAlive) && (← IO.monoMsNow) < deadline do
      IO.sleep 10
  let req : Request := {
    key := "r1", context := "ds-overflow", kind := .code, text := "alpha\n"
    origins := #[⟨"authored", 0, 0⟩, ⟨"authored", 1, 0⟩] }
  -- (a) Action error from `analyze` after transport retirement is `.protocol` (never `.queueFull`),
  -- and `withDocumentSession` reports `.documentCleanup ... (.protocol _) (some (.protocol _))`.
  Client.withSession config fun client => do
    let profile : ContextProfile := {
      key := "ds-overflow", languageId := "test", client := config
      overlay := AnalysisOverlay.static file
      collectDiagnostics := fun _ _ => do
        waitDisconnected client
        return { coverage := "overflow", diagnostics := #[] } }
    let res ← (client.withDocumentSession fun session => do
      discard <| session.analyze profile #[req] { maxQueriesPerCodeBlock := 0 }).toBaseIO
    check (!(← client.isAlive)) "server reply overflow did not retire transport"
    let .error (.documentCleanup cleanupUri cleanupVersion (.protocol _) (some (.protocol _))) := res
      | throw <| ClientError.protocol s!"expected protocol documentCleanup on server reply overflow, got: {repr res}"
    check (cleanupUri == uri) "server reply overflow reported wrong cleanup URI"
    check (← failsWith (client.retryDocumentClose cleanupUri cleanupVersion)
      (fun err => err matches .protocol _))
      "retryDocumentClose after server reply overflow did not report protocol error"
  -- (b) Custom action failure after server-reply transport retirement is preserved as `original?`.
  Client.withSession config fun client => do
    let profile : ContextProfile := {
      key := "ds-overflow", languageId := "test", client := config
      overlay := AnalysisOverlay.static file
      collectDiagnostics := fun _ _ => do
        waitDisconnected client
        throw <| ClientError.invalidInput "action failed after overflow" }
    let res ← (client.withDocumentSession fun session => do
      discard <| session.analyze profile #[req] { maxQueriesPerCodeBlock := 0 }).toBaseIO
    check (!(← client.isAlive)) "server reply overflow (b) did not retire transport"
    check (match res with
      | .error (.documentCleanup cleanupUri _ (.protocol _) (some (.invalidInput "action failed after overflow"))) =>
        cleanupUri == uri
      | _ => false)
      "withDocumentSession did not preserve original action error alongside protocol cleanup"
  -- (c) Explicit `DocumentSession.release` clears its held handle on terminal `.protocol` failure
  -- so a subsequent retry returns `.ok ()` instead of spinning forever on a dead client.
  Client.withSession config fun client => do
    let profile : ContextProfile := {
      key := "ds-overflow", languageId := "test", client := config
      overlay := AnalysisOverlay.static file
      collectDiagnostics := fun _ _ => do
        waitDisconnected client
        return { coverage := "overflow", diagnostics := #[] } }
    let session ← DocumentSession.new client
    check (← failsWith (session.analyze profile #[req] { maxQueriesPerCodeBlock := 0 })
      (fun err => err matches .protocol _))
      "analyze after server reply overflow did not fail with protocol error"
    check (← failsWith session.release (fun err => err matches .protocol _))
      "first DocumentSession.release on retired protocol transport did not report protocol error"
    session.release

private def scopeChecks (server : String) : EIO ClientError Unit := do
  let server ← IO.FS.realPath server
  IO.FS.withTempDir fun temporary => do
    let root ← IO.FS.realPath temporary
    IO.FS.writeFile (root / "probe.lean") "on disk"
    let uri := System.Uri.pathToUri (root / "probe.lean")
    let alias := System.Uri.pathToUri (root / "./probe.lean")
    check (uri != alias) "the scope test requires different wire and canonical URIs"
    let config : ClientConfig := {
      command := "python3", args := #[server.toString], root
      initializationOptions := Json.mkObj [("mode", "scope")] }
    scopeOwnershipChecks config uri alias
    documentSessionCancellationChecks server root
    documentSessionServerReplyOverflowChecks server root
    if System.Platform.isLinux then
      scopeQueueChecks config uri false
      IO.FS.removeFile (root / "resume")
      scopeQueueChecks config uri true
      IO.FS.removeFile (root / "resume")
      documentSessionReleaseQueueChecks config (root / "probe.lean") uri
      IO.FS.removeFile (root / "resume")
      documentSessionWithOverlayQueueChecks config (root / "probe.lean") uri false
      IO.FS.removeFile (root / "resume")
      documentSessionWithOverlayQueueChecks config (root / "probe.lean") uri true

public def run (server : String) : EIO ClientError Unit := do
  scopeChecks server

end RosettaTestSuite.DocumentScope
