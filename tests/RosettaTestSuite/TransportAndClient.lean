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

namespace RosettaTestSuite.TransportAndClient

/-- Deliberately create an escaped descendant, outside Rosetta's ownership, so
cleanup fails honestly. The test owns and releases that descendant in all cases. -/
private def cleanupFailureChecks (server : String) : EIO ClientError Unit := do
  for failAction in #[false, true] do
    IO.FS.withTempDir fun dir => do
      let release := dir / "release-escaped"
      try
        let result ← (Client.withSession
          { command := "python3", args := #[server], root := "." } fun client => do
            discard <| client.request "test/escaped-descendant" (toJson release.toString)
            if failAction then discard <| client.request "test/error" .null
          ).toBaseIO
        match result with
        | .error (.cleanup report original?) =>
          check (report.reaped && !report.workersStopped && !report.complete)
            "incomplete cleanup falsely claimed successful resource ownership"
          check (!report.forced && report.errors.isEmpty && report.workers.watchdog)
            s!"unexpected cleanup report for an exited leader with escaped pipes: {repr report}"
          if failAction then
            check (original? matches some (.server (-32097) "server-specific" none))
              "cleanup erased the original typed server error"
          else check original?.isNone "cleanup invented an original action error"
        | _ => check false "incomplete scoped cleanup did not return a structured failure"
      finally
        IO.FS.writeFile release ""
        IO.sleep 50

private def checkDescendantStopped (server : String) (value : Json) (operation : String)
    (timeoutMs : Nat := 0) : EIO ClientError Unit := do
  let pid ← EIO.ofExcept <| (value.getObjValAs? Nat "pid").mapError ClientError.protocol
  let group ← EIO.ofExcept <| (value.getObjValAs? String "group").mapError ClientError.protocol
  let started ← EIO.ofExcept <| (value.getObjValAs? String "started").mapError ClientError.protocol
  let result ← IO.Process.output {
    cmd := "python3", args := #[server, "--check-descendant", toString pid, group, started, toString timeoutMs] }
  check (result.exitCode == 0) s!"{operation}: {result.stderr}"

private def startupCancellationChecks (server : String) : EIO ClientError Unit := do
  let server := (← IO.FS.realPath server).toString
  let startAndClose (config : ClientConfig) (cancel : Std.CancellationToken) : EIO ClientError Unit := do
    let client ← Client.start config (cancel? := some cancel)
    discard <| client.close
  let cancelled := fun error => error matches ClientError.cancelled "initialize"
  IO.FS.withTempDir fun root => do
    let config : ClientConfig := { command := "python3", args := #[server, "--mark-spawn"], root }
    let cancel ← Std.CancellationToken.new
    cancel.cancel
    check (← failsWith (startAndClose config cancel) cancelled)
      "pre-cancelled startup did not return initialize cancellation"
    check (!(← (root / "spawned").pathExists)) "pre-cancelled startup spawned the mock prover"
    check (← failsWith (startAndClose { config with root := root / "missing" } cancel) cancelled)
      "pre-cancelled startup did not short-circuit root resolution"
  unless System.Platform.isLinux do return
  for throughAnalysis in #[false, true] do
    IO.FS.withTempDir fun root => do
      let config : ClientConfig := {
        command := "python3", args := #[server], root, timeoutMs := 30000
        initializationOptions := Json.mkObj [("mode", "hold-initialize")] }
      let cancel ← Std.CancellationToken.new
      let operation := if throughAnalysis then "analysis startup" else "client startup"
      let start : EIO ClientError Unit := if throughAnalysis then do
        let profile : ContextProfile := {
          key := "held-initialize", languageId := "mock", client := config
          overlay := AnalysisOverlay.static "sample.mock"
          collectDiagnostics := fun _ _ =>
            throw <| ClientError.invalidInput "analysis reached diagnostics after cancelled initialization" }
        let request : Request := {
          key := "sample", context := profile.key, kind := .code
          text := "sample", origins := #[⟨"authored", 0, 0⟩] }
        discard <| analyze #[profile] #[request] { cancel? := some cancel }
      else
        startAndClose config cancel
      let ready := root / "initialize-ready"
      let startup ← EIO.asTask start .dedicated
      try
        let deadline := (← IO.monoMsNow) + 5000
        while !(← ready.pathExists) do
          check (!(← IO.hasFinished startup)) s!"{operation} ended before the mock held initialize"
          check ((← IO.monoMsNow) < deadline) s!"{operation} did not reach initialize"
          IO.sleep 2
        check (!(← IO.hasFinished startup)) s!"{operation} completed before cancellation"
        let deadline := (← IO.monoMsNow) + 5000
        cancel.cancel
        while !(← IO.hasFinished startup) do
          check ((← IO.monoMsNow) < deadline) s!"{operation} did not stop promptly after cancellation"
          IO.sleep 2
        let result ← IO.wait startup
        check (result matches .error (.cancelled "initialize"))
          (match result with
           | .error error => s!"{operation} reported {error} after cancellation"
           | .ok _ => s!"{operation} succeeded after cancellation")
        let identities ← IO.ofExcept <| Json.parse (← IO.FS.readFile ready)
        checkDescendantStopped server (identities.getObjValD "prover") "mock prover after cancellation" 2000
        checkDescendantStopped server (identities.getObjValD "descendant") "detached-stdio descendant after cancellation" 2000
        let traffic ← IO.FS.readFile (root / "initialize-traffic")
        check traffic.isEmpty s!"{operation} sent traffic before initialize completed: {repr traffic}"
      catch error =>
        cancel.cancel
        IO.FS.writeFile (root / "release-initialize") ""
        discard <| IO.wait startup
        throw error

private def stuckWriteDescendantChecks (server large : String) : EIO ClientError Unit := do
  unless System.Platform.isLinux do return
  for closeDuringWrite in #[true, false] do
    let client ← Client.start { command := "python3", args := #[server], root := "." }
    try
      let descendant ← client.request "test/detached-descendant" .null
      discard <| client.request "test/stop-reading" (toJson "observe-write")
      let pending ← EIO.asTask
        (client.request "test/blocked" (toJson large) (if closeDuringWrite then 10000 else 3000)) .dedicated
      awaitNotification client "test/write-started"
      check (!(← IO.hasFinished pending)) "oversized write finished before the peer stopped reading"
      if !closeDuringWrite then
        check ((← IO.wait pending) matches .error (.deadline _)) "stuck write missed its deadline"
        checkDescendantStopped server descendant "stuck-write watchdog before close" 2000
      let before ← IO.monoMsNow
      let report ← client.close
      check (report.complete && report.forced)
        s!"stuck write did not force and complete cleanup: {repr report}"
      check ((← IO.monoMsNow) - before < 3000) "stuck-write cleanup exceeded its deadline"
      if closeDuringWrite then
        checkDescendantStopped server descendant "close during a stuck write" 2000
        check ((← IO.wait pending) matches .error .closed) "close did not interrupt the stuck write"
    finally
      discard <| client.close
private def incrementalChangeChecks (server : String) : EIO ClientError Unit :=
  Client.withSession {
      command := "python3", args := #[server], root := "."
      initializationOptions := Json.mkObj [("mode", toJson "incremental")] } fun client => do
    let uri := "file:///incremental"
    let params := Json.mkObj [("textDocument", Json.mkObj [("uri", toJson uri)])]
    let initial := "a\rb"
    let mut document ← client.openDocument uri "test" initial
    check ((← document.request "test/document-text" params) == toJson initial)
      "didOpen changed the line endings"
    for text in #["a\r\nb\rc\n😀", "a\r", "a\r\n", "a\n", "", "😀"] do
      let oldText ← document.text
      document ← document.change text
      let serverText ← document.request "test/document-text" params
      check (serverText == toJson text)
        s!"incorrect incremental replacement of {repr oldText}: got {serverText.compress}"
      check ((← document.text) == text) "didChange changed the caller's text"
    document.close

private def mockChecks (server : String) : EIO ClientError Unit := do
  startupCancellationChecks server
  incrementalChangeChecks server
  let strictClient ← Client.start {
    command := "python3", args := #[server], root := "."
    initializationOptions := Json.mkObj [("mode", "strict-shutdown")] }
  let strictReport ← strictClient.close
  let lifecycleTrace ← strictClient.stderr
  check (lifecycleTrace == "shutdown\nexit\n")
    s!"mock did not observe shutdown then exit with absent params: {repr lifecycleTrace}"
  check (strictReport.complete && !strictReport.forced)
    s!"strict shutdown did not complete gracefully: {repr strictReport}"
  let eofClient ← Client.start {
    command := "python3", args := #[server], root := "."
    initializationOptions := Json.mkObj [("mode", toJson "wait-eof")] }
  let eofReport ← eofClient.close
  check (eofReport.complete && !eofReport.forced)
    s!"writer retained stdin after exit: {repr eofReport}"
  let mut chattyElapsed := 0
  let client ← Client.start { command := "python3", args := #[server], root := "." }
  try
    let uri := "file:///mock"
    let mut document ← client.openDocument uri "third-language" "x"
    discard <| client.request "test/barrier" .null
    let some diagnostic ← document.diagnostics | throw <| ClientError.io <| IO.userError "missing diagnostics"
    check (diagnostic.version? == some 1 && diagnostic.diagnostics.isEmpty)
      "diagnostics were appended, or stale diagnostics accepted"
    document ← document.change "y"
    discard <| client.request "test/barrier" .null
    let some diagnostic ← document.diagnostics | throw <| ClientError.io <| IO.userError "missing changed diagnostics"
    check (diagnostic.version? == some 2 && diagnostic.diagnostics.size == 1 &&
      diagnostic.diagnostics[0]!.message == "current warning") "incorrect edited diagnostics"
    discard <| client.request "test/unversioned" (Json.mkObj [("uri", toJson uri)])
    let some unversioned ← document.diagnostics | throw <| ClientError.io <| IO.userError "missing unversioned diagnostics"
    check (unversioned.version?.isNone) "invented a version for unversioned diagnostics"
    check (← failsWith (client.request "test/error" .null) (fun
      | .server code message data? => code == -32097 && message == "server-specific" && data?.isNone
      | _ => false)) "lost a server-specific error code"
    for data in #[Json.null, Json.mkObj [("detail", toJson #[1, 2]), ("nested", Json.null)]] do
      check (← failsWith (client.request "test/error" (Json.mkObj [
        ("code", toJson (739 : Int)), ("data", data)])) (fun
          | .server code message data? => code == 739 && message == "server-specific" && data? == some data
          | _ => false)) "structured server error data was lost"
    check ((← client.request "test/null" .null) == Json.null) "successful null result became an error"
    check ((← client.request "test/cancellations" .null) == toJson (#[] : Array Nat))
      "completed server errors emitted spurious cancellation notifications"
    check ((← client.request "test/client-request" .null) == toJson true)
      "unsupported server request was acknowledged as successful"
    discard <| client.request "test/stderr" .null
    check ((← client.stderr).utf8ByteSize ≤ 65536) "stderr exceeded retention limit"
    let old := document
    let held ← EIO.asTask (old.request "test/hold-document" (heldParams old "edit")) .dedicated
    awaitNotification client "test/held-edit"
    document ← document.change "z"
    check ((← IO.wait held) matches .error (.staleDocument _ _ _)) "edit delivered an obsolete response"
    check (← failsWith old.diagnostics (fun
      | .staleDocument actualUri expected actual? =>
        actualUri == uri && expected == old.version && actual? == some document.version
      | _ => false)) "old diagnostics handle was accepted"
    check (← failsWith (old.change "oops") (fun error => error matches .staleDocument _ _ _)) "stale edit was accepted"
    check (← failsWith (old.close) (fun error => error matches .staleDocument _ _ _)) "stale close was accepted"
    discard <| client.request "test/release-document" .null
    let old := document
    let held ← EIO.asTask (old.request "test/hold-document" (heldParams old "close")) .dedicated
    awaitNotification client "test/held-close"
    old.close
    document ← client.openDocument uri "third-language" "reopened"
    check (document.version > old.version) "reopening reused a document version"
    check ((← IO.wait held) matches .error (.staleDocument _ _ _)) "close/reopen delivered an obsolete response"
    discard <| client.request "test/release-document" .null
    check (← failsWith (old.request "test/barrier" (heldParams old "old")) (fun error => error matches .staleDocument _ _ _))
      "reopening revived an old handle"
    check (← failsWith (document.request "test/barrier" (Json.mkObj [
      ("textDocument", Json.mkObj [("uri", "file:///another")])])) (fun error => error matches .invalidInput _))
      "mismatched document URI was accepted"
    check (← failsWith (client.request "test/barrier" (heldParams document "unbound")) (fun error => error matches .invalidInput _))
      "unbound document query was admitted"
    check (← failsWith (client.request "textDocument/waitForDiagnostics" (Json.mkObj [
      ("uri", toJson uri), ("version", toJson document.version)])) (fun error => error matches .invalidInput _))
      "unbound top-level textDocument/* query was admitted"
    for version in #[toJson (document.version - 1), toJson "invalid"] do
      check (← failsWith (document.request "test/die" (Json.mkObj [
        ("textDocument", Json.mkObj [("uri", toJson uri), ("version", version)])])) (fun error => error matches .invalidInput _))
        "mismatched or malformed document version was admitted"
    -- Top-level uri/version document requests (e.g. Lean's textDocument/waitForDiagnostics).
    check ((← document.request "test/barrier" (Json.mkObj [
      ("uri", toJson uri), ("version", toJson document.version)])) == toJson true)
      "top-level uri/version document request was rejected"
    check (← failsWith (document.request "test/barrier" (Json.mkObj [
      ("uri", "file:///another"), ("version", toJson document.version)])) (fun error => error matches .invalidInput _))
      "mismatched top-level document URI was accepted"
    check (← failsWith (document.request "test/barrier" (Json.mkObj [
      ("textDocument", Json.null), ("uri", toJson uri), ("version", toJson document.version)]))
      (fun error => error matches .invalidInput _))
      "explicit null textDocument fell back to top-level URI"
    for dual in #[
        Json.mkObj [("textDocument", Json.mkObj [("uri", toJson uri)]), ("uri", "file:///other")],
        Json.mkObj [("textDocument", Json.mkObj [("uri", toJson uri)]), ("uri", toJson uri)],
        Json.mkObj [("textDocument", Json.mkObj [("uri", toJson uri)]), ("version", toJson document.version)]] do
      check (← failsWith (document.request "test/barrier" dual) (fun error => error matches .invalidInput _))
        "conflicting textDocument and top-level uri/version selectors were admitted"
    for version in #[toJson (document.version - 1), toJson "invalid"] do
      check (← failsWith (document.request "test/barrier" (Json.mkObj [
        ("uri", toJson uri), ("version", version)])) (fun error => error matches .invalidInput _))
        "mismatched or malformed top-level document version was admitted"
    check (← failsWith (old.request "test/barrier" (Json.mkObj [
      ("uri", toJson uri), ("version", toJson old.version)])) (fun error => error matches .staleDocument _ _ _))
      "stale handle was accepted for top-level uri/version request"
    let first ← EIO.asTask (client.request "test/first" .null) .dedicated
    let heldDeadline := (← IO.monoMsNow) + 2000
    repeat
      let (notifications, _) ← client.notifications
      if notifications.any (fun message =>
          (message.getObjValAs? String "method").toOption == some "test/held") then break
      check ((← IO.monoMsNow) < heldDeadline) "first request was not admitted"
      IO.sleep 2
    let second ← client.request "test/second" .null
    let first ← EIO.ofExcept first.get
    check (first == toJson "first" && second == toJson "second") "responses were routed incorrectly"
    let before ← IO.monoMsNow
    let timedOut ← try
      discard <| client.request "test/chatter" .null 100
      pure false
    catch error => pure <| error matches .deadline _
    let elapsed := (← IO.monoMsNow) - before
    chattyElapsed := elapsed
    check (timedOut && elapsed < 1500) s!"chatty server defeated deadline ({elapsed}ms)"
    let precancelled ← Std.CancellationToken.new
    precancelled.cancel
    check (← failsWith (client.request "test/die" .null 1000 (some precancelled)) (fun error => error matches .cancelled _))
      "pre-cancelled request was admitted"
    check (← failsWith (client.request "test/die" .null 0) (fun error => error matches .deadline _)) "zero deadline was admitted"
    discard <| client.request "test/barrier" .null
    let cancel ← Std.CancellationToken.new
    let task ← EIO.asTask (client.request "test/chatter" .null 5000 (some cancel)) .dedicated
    IO.sleep 30
    cancel.cancel
    check ((← IO.wait task) matches .error (.cancelled "test/chatter")) "explicit cancellation was misclassified"
    check ((← client.request "test/barrier" .null) == toJson true) "late response contaminated next request"
  finally
    check (← client.close).complete "mock process was not reaped"
  let dying ← Client.start { command := "python3", args := #[server], root := "." }
  let dead ← try
    discard <| dying.request "test/die" .null
    pure false
  catch error => pure <| error matches .disconnected
  check dead "server death was not observed"
  check (← dying.close).complete "dead server was not reaped"
  for (mode, field) in #[("wrong-encoding", "positionEncoding"),
      ("wrong-offset-encoding", "offsetEncoding"), ("wrong-capability-offset-encoding", "offsetEncoding"),
      ("malformed-encoding", "positionEncoding")] do
    let config : ClientConfig := {
      command := "python3", args := #[server], root := "."
      initializationOptions := Json.mkObj [("mode", toJson mode)] }
    check (← failsWith (Client.withSession config fun _ => pure ()) fun error =>
      match error with
      | .protocol message => message.contains field
      | _ => false) s!"incompatible position encoding was accepted: {mode}"
  let reluctant ← Client.start {
    command := "python3", args := #[server], root := "."
    initializationOptions := Json.mkObj [("mode", "ignore-shutdown")] }
  let before ← IO.monoMsNow
  check (← reluctant.close).complete "server ignoring shutdown was not terminated and reaped"
  check ((← IO.monoMsNow) - before < 3000) "forced cleanup exceeded its deadline"
  let stubborn ← Client.start {
    command := "python3", args := #[server], root := "."
    initializationOptions := Json.mkObj [("mode", "ignore-term")] }
  let pending ← EIO.asTask (stubborn.request "test/chatter" .null 15000) .dedicated
  IO.sleep 30
  let before ← IO.monoMsNow
  let closeA ← EIO.asTask (show EIO ClientError CloseReport from stubborn.close) .dedicated
  let closeB ← EIO.asTask (show EIO ClientError CloseReport from stubborn.close) .dedicated
  IO.sleep 20
  check (← failsWith (stubborn.request "test/barrier" .null) (fun error => error matches .closed)) "closing admitted new work"
  check ((← IO.wait pending) matches .error .closed) "closing did not report its typed failure"
  let reportA ← EIO.ofExcept (← IO.wait closeA)
  let reportB ← EIO.ofExcept (← IO.wait closeB)
  let forcedElapsed := (← IO.monoMsNow) - before
  check (reportA.complete && reportA.forced && reprStr reportA == reprStr reportB)
    s!"concurrent cleanup did not share a successful report: {repr reportA}; {repr reportB}"
  check (reprStr (← stubborn.close) == reprStr reportA) "repeated cleanup changed its report"
  check (forcedElapsed < 3000) "SIGKILL cleanup exceeded its deadline"
  -- When the leader exits on its own while a descendant still holds stdio open,
  -- close skips signaling after observing exit and reports incomplete worker cleanup.
  IO.FS.withTempDir fun dir => do
    let release := dir / "release-inherited"
    try
      let inherited ← Client.start { command := "python3", args := #[server], root := "." }
      try
        discard <| inherited.request "test/descendant" (toJson release.toString)
      catch error =>
        discard <| inherited.close
        throw error
      let inheritedReport ← inherited.close
      check (inheritedReport.reaped && !inheritedReport.workersStopped &&
          !inheritedReport.complete && !inheritedReport.forced && inheritedReport.errors.isEmpty)
        s!"unexpected cleanup report for an exited leader with surviving stdio descendant: {repr inheritedReport}"
    finally
      IO.FS.writeFile release ""
      IO.sleep 50
  -- When the leader exits cleanly after spawning a detached-stdio descendant,
  -- close reports complete for the leader and Rosetta's own workers without signaling
  -- the already-reaped leader or scanning /proc.
  if System.Platform.isLinux then
    IO.FS.withTempDir fun dir => do
      let release := dir / "release-detached"
      try
        let detachedClient ← Client.start { command := "python3", args := #[server], root := "." }
        let descendant ← try
          detachedClient.request "test/detached-descendant" (toJson release.toString)
        catch error =>
          discard <| detachedClient.close
          throw error
        let report ← detachedClient.close
        check (report.complete && !report.forced && report.errors.isEmpty)
          s!"unexpected cleanup report for an exited leader with detached descendant: {repr report}"
        let stillRunning ← IO.Process.output {
          cmd := "python3"
          args := #[server, "--check-descendant",
            toString (← EIO.ofExcept <| (descendant.getObjValAs? Nat "pid").mapError ClientError.protocol),
            ← EIO.ofExcept <| (descendant.getObjValAs? String "group").mapError ClientError.protocol,
            ← EIO.ofExcept <| (descendant.getObjValAs? String "started").mapError ClientError.protocol, "0"] }
        check (stillRunning.exitCode != 0) "detached descendant exited before the test released it"
        IO.FS.writeFile release ""
        checkDescendantStopped server descendant "released detached descendant after voluntary exit" 2000
      finally
        IO.FS.writeFile release ""
        IO.sleep 50
  let large := String.ofList (List.replicate (2 * 1024 * 1024) 'x')
  -- Event-driven transport: rapid round-trips avoid the old 2-4ms polling floor.
  Client.withSession { command := "python3", args := #[server], root := ".", timeoutMs := 5000 } fun fast => do
    let t0 ← IO.monoMsNow
    for _ in List.range 40 do
      check ((← fast.request "test/barrier" .null) == toJson true) "event-driven barrier failed"
    let fastMs := (← IO.monoMsNow) - t0
    check (fastMs < 1500) s!"40 barrier RPCs were unexpectedly slow ({fastMs}ms)"
  -- Deterministic mid-write cancellation with a full ordinary outbound queue (maxQueuedMessages := 1):
  -- peer reads the header of a 2MB request and pauses before draining its body; we fill the 1-slot
  -- queue with an unrelated notification, cancel mid-write, release the peer, and verify the peer
  -- receives the complete frame, the matching $/cancelRequest ID, the queued notification, and a
  -- follow-up RPC on the same warm client.
  IO.FS.withTempDir fun dir => do
    let pauseMock := dir / "pause_cancel_mock.py"
    let headerSeen := dir / "header_seen"
    let releaseBody := dir / "release_body"
    let trafficLog := dir / "traffic.jsonl"
    IO.FS.writeFile pauseMock <|
      "import json, os, sys, time\n" ++
      "header_seen = os.environ['ROSETTA_HEADER_SEEN']\n" ++
      "release_body = os.environ['ROSETTA_RELEASE_BODY']\n" ++
      "traffic_log = os.environ['ROSETTA_TRAFFIC_LOG']\n" ++
      "def read_msg():\n" ++
      "    h = {}\n" ++
      "    while True:\n" ++
      "        l = sys.stdin.buffer.readline()\n" ++
      "        if not l: return None\n" ++
      "        if l in (b'\\r\\n', b'\\n'): break\n" ++
      "        k, v = l.decode().split(':', 1)\n" ++
      "        h[k.strip().lower()] = v.strip()\n" ++
      "    n = int(h['content-length'])\n" ++
      "    if n > 100000:\n" ++
      "        open(header_seen, 'w').write(str(n))\n" ++
      "        deadline = time.monotonic() + 5\n" ++
      "        while not os.path.exists(release_body) and time.monotonic() < deadline:\n" ++
      "            time.sleep(0.005)\n" ++
      "    body = bytearray()\n" ++
      "    while len(body) < n:\n" ++
      "        chunk = sys.stdin.buffer.read(n - len(body))\n" ++
      "        if not chunk: return None\n" ++
      "        body.extend(chunk)\n" ++
      "    return json.loads(body.decode())\n" ++
      "def send(m):\n" ++
      "    b = json.dumps({'jsonrpc': '2.0', **m}).encode()\n" ++
      "    sys.stdout.buffer.write(f'Content-Length: {len(b)}\\r\\n\\r\\n'.encode() + b)\n" ++
      "    sys.stdout.buffer.flush()\n" ++
      "while True:\n" ++
      "    m = read_msg()\n" ++
      "    if m is None: break\n" ++
      "    meth = m.get('method')\n" ++
      "    if meth == 'initialize':\n" ++
      "        send({'id': m['id'], 'result': {'capabilities': {}}})\n" ++
      "    elif meth == 'test/large':\n" ++
      "        open(traffic_log, 'a').write(json.dumps({'method': meth, 'id': m['id'], 'len': len(m.get('params', ''))}) + '\\n')\n" ++
      "        send({'id': m['id'], 'result': True})\n" ++
      "    elif meth == '$/cancelRequest':\n" ++
      "        open(traffic_log, 'a').write(json.dumps({'method': meth, 'id': m['params']['id']}) + '\\n')\n" ++
      "    elif meth == 'test/note':\n" ++
      "        open(traffic_log, 'a').write(json.dumps({'method': meth}) + '\\n')\n" ++
      "    elif meth == 'test/barrier':\n" ++
      "        open(traffic_log, 'a').write(json.dumps({'method': meth}) + '\\n')\n" ++
      "        send({'id': m['id'], 'result': True})\n" ++
      "    elif meth == 'shutdown':\n" ++
      "        send({'id': m['id'], 'result': None})\n" ++
      "    elif meth == 'exit':\n" ++
      "        break\n"
    Client.withSession {
      command := "python3", args := #[pauseMock.toString], root := dir
      maxQueuedMessages := 1, timeoutMs := 5000
      env := #[("ROSETTA_HEADER_SEEN", some headerSeen.toString),
               ("ROSETTA_RELEASE_BODY", some releaseBody.toString),
               ("ROSETTA_TRAFFIC_LOG", some trafficLog.toString)] } fun client => do
      try
        let tok ← Std.CancellationToken.new
        let task ← EIO.asTask (client.request "test/large" (toJson large) 5000 (some tok)) .dedicated
        let deadline := (← IO.monoMsNow) + 3000
        while !(← headerSeen.pathExists) && (← IO.monoMsNow) < deadline do
          IO.sleep 5
        check (← headerSeen.pathExists) "pause mock never received large frame header"
        -- Fill the single ordinary outbound queue slot while the large frame is mid-write.
        client.notify "test/note" .null
        -- Cancel mid-write; must not fail with queueFull or retire the warm session.
        tok.cancel
        let taskRes ← IO.wait task
        check (taskRes matches .error (.cancelled "test/large"))
          s!"expected cancelled error for mid-write request, got: {match taskRes with | .ok _ => "ok" | .error e => toString e}"
        check (← client.isAlive) "mid-write cancellation with full ordinary queue retired a healthy session"
        IO.FS.writeFile releaseBody "go\n"
        let noteDeadline := (← IO.monoMsNow) + 3000
        while (← IO.monoMsNow) < noteDeadline do
          if ← trafficLog.pathExists then
            if (← IO.FS.readFile trafficLog).contains "test/note" then break
          IO.sleep 5
        check ((← client.request "test/barrier" .null) == toJson true)
          "warm client failed follow-up barrier after mid-write cancellation"
      finally
        discard <| (IO.FS.writeFile releaseBody "go\n").toBaseIO
    let logText ← IO.FS.readFile trafficLog
    let entries ← (logText.splitOn "\n" |>.filter (!·.isEmpty)).mapM fun line =>
      EIO.ofExcept <| (Json.parse line).mapError ClientError.protocol
    let largeId? := entries.findSome? fun j =>
      if j.getObjValD "method" == toJson "test/large" && j.getObjValD "len" == toJson large.length then
        (j.getObjValAs? Nat "id").toOption
      else none
    let some largeId := largeId? | throw (.protocol s!"pause mock did not record complete test/large frame: {logText}")
    let cancelMatched := entries.any fun j =>
      j.getObjValD "method" == toJson "$/cancelRequest" && (j.getObjValAs? Nat "id").toOption == some largeId
    let noteSeen := entries.any fun j => j.getObjValD "method" == toJson "test/note"
    let barrierSeen := entries.any fun j => j.getObjValD "method" == toJson "test/barrier"
    check (cancelMatched && noteSeen && barrierSeen)
      s!"mid-write cancel traffic missing cancel({largeId})/note/barrier: {logText}"
  stuckWriteDescendantChecks server large
  let blocked ← Client.start {
    command := "python3", args := #[server], root := ".", timeoutMs := 2000 }
  discard <| blocked.request "test/stop-reading" .null
  -- Encode/queue a notification first, so payload preparation cannot consume
  -- the query's deadline before backpressure has even been exercised.
  blocked.notify "test/blocked" (toJson large)
  IO.sleep 20
  let before ← IO.monoMsNow
  check (← failsWith (blocked.request "test/barrier" .null 120) (fun error => error matches .deadline _))
    "backpressure defeated the request deadline"
  let blockedElapsed := (← IO.monoMsNow) - before
  check (blockedElapsed < 1500) s!"blocked write took {blockedElapsed}ms"
  check (← blocked.close).complete "blocked writer/reader tasks were not stopped"
  let active ← Client.start {
    command := "python3", args := #[server], root := ".", timeoutMs := 2000 }
  discard <| active.request "test/stop-reading" .null
  let before ← IO.monoMsNow
  check (← failsWith (active.request "test/blocked" (toJson large) 500) (fun error => error matches .deadline _))
    "active write defeated its deadline"
  let activeElapsed := (← IO.monoMsNow) - before
  -- If encoding alone exhausted the deadline, notify would still be admitted.
  -- This assertion proves that the active frame actually retired the session.
  check (← failsWith (active.notify "test/after-interruption" .null) (fun
    | .disconnected | .deadline _ | .io _ => true
    | _ => false))
    "active write was not exercised or its interrupted transport was reused"
  check (activeElapsed < 1500) "active write deadline was unbounded"
  check (← active.close).complete "interrupted active writer was not stopped"
  -- Verify a parked idle write watchdog wakes immediately on clean close.
  let idle ← Client.start { command := "python3", args := #[server], root := "." }
  IO.sleep 60
  let idleCloseStart ← IO.monoMsNow
  let idleReport ← idle.close
  check (idleReport.complete && !idleReport.forced && idleReport.workers.watchdog &&
      (← IO.monoMsNow) - idleCloseStart < 1500)
    s!"idle client watchdog did not wake cleanly on close: {repr idleReport}"
  -- Verify a parked idle write watchdog wakes on an outbound notification write
  -- and independently retires a blocked peer on deadline without any follow-up request.
  let idleBlocked ← Client.start {
    command := "python3", args := #[server], root := ".", timeoutMs := 600 }
  discard <| idleBlocked.request "test/stop-reading" .null
  IO.sleep 60
  let blockedStart ← IO.monoMsNow
  idleBlocked.notify "test/blocked" (toJson large)
  let mut retired := false
  let waitDeadline := blockedStart + 2500
  while (← IO.monoMsNow) < waitDeadline do
    if !(← idleBlocked.isAlive) then
      retired := true
      break
    IO.sleep 10
  let retiredElapsed := (← IO.monoMsNow) - blockedStart
  check retired "parked watchdog did not wake to retire notification-only blocked write"
  check (retiredElapsed < 2000) s!"notification-only blocked write retirement took {retiredElapsed}ms"
  let idleBlockedReport ← idleBlocked.close
  check (idleBlockedReport.complete && idleBlockedReport.forced)
    s!"notification-only blocked write cleanup was incomplete: {repr idleBlockedReport}"
  let small ← Client.start { command := "python3", args := #[server], root := ".", maxQueuedBytes := 4096 }
  check (← failsWith (small.request "test/large" (toJson large)) (fun error => error matches .queueFull)) "outbound bytes were unbounded"
  check ((← small.request "test/barrier" .null) == toJson true) "rejected frame corrupted the transport"
  check (← small.close).complete "outbound capacity test did not clean up"
  let capped ← Client.start {
    command := "python3", args := #[server], root := "."
    maxPendingRequests := 1 }
  let pending ← EIO.asTask (capped.request "test/first" .null) .dedicated
  awaitNotification capped "test/held"
  check (← failsWith (capped.request "test/barrier" .null) (fun error => error matches .pendingFull)) "pending requests were unbounded"
  check (← capped.close).complete "capacity test did not clean up"
  check ((← IO.wait pending) matches .error .closed) "pending capacity test request survived close"
  for method in #["test/bad-envelope", "test/bad-error", "test/oversized", "test/partial"] do
    let broken ← Client.start { command := "python3", args := #[server], root := "." }
    let before ← IO.monoMsNow
    check (← failsWith (broken.request method .null 120) (fun
      | .deadline _ => method == "test/partial"
      | .protocol _ => method != "test/partial"
      | _ => false)) s!"malformed server succeeded: {method}"
    check ((← IO.monoMsNow) - before < 1500) "malformed input blocked its caller"
    check (← broken.close).complete s!"malformed server left IO workers: {method}"
  let scopedFailure ← failsWith (Client.withSession
    { command := "python3", args := #[server], root := "." }
    (fun _ => throw <| ClientError.invalidInput "original action failure") : EIO ClientError Unit)
    (fun | .invalidInput message => message == "original action failure" | _ => false)
  check scopedFailure "scoped cleanup lost the action failure"
  let cause := IO.Error.noFileOrDirectory "fixture-owned-input" 2 "preserved cause"
  check (← failsWith (do (throw cause : IO Unit)) (fun
    | .io (.noFileOrDirectory filename code details) =>
      filename == "fixture-owned-input" && code == 2 && details == "preserved cause"
    | _ => false)) "lifting IO erased its structured cause"
  let startup ← (Client.start { command := "/rosetta-missing-fixture/server", root := "." }).toBaseIO
  let startupTyped := match startup with
    | .error (.io _) | .error .disconnected => true
    | _ => false
  let startupDetail := match startup with | .error error => toString error | .ok _ => "unexpected success"
  check startupTyped s!"process startup failure escaped the typed interface: {startupDetail}"
  -- Configurable closeTimeoutMs controls shutdown/exit grace before forced kill.
  let slowCloseOpts := Json.mkObj [("shutdownDelayMs", toJson (250 : Nat)), ("exitDelayMs", toJson (250 : Nat))]
  let tightClose ← Client.start {
    command := "python3", args := #[server], root := "."
    initializationOptions := slowCloseOpts, closeTimeoutMs := 80 }
  let tightReport ← tightClose.close
  check (tightReport.reaped && tightReport.forced)
    s!"tight closeTimeoutMs did not force-terminate slow server: {repr tightReport}"
  let generousClose ← Client.start {
    command := "python3", args := #[server], root := "."
    initializationOptions := slowCloseOpts, closeTimeoutMs := 2000 }
  let generousReport ← generousClose.close
  check (generousReport.complete && !generousReport.forced && generousReport.reaped)
    s!"generous closeTimeoutMs did not let slow server shut down cleanly: {repr generousReport}"
  cleanupFailureChecks server
  IO.println <| (Json.mkObj [("mock", "passed"), ("chattyDeadlineMs", toJson chattyElapsed),
    ("blockedWriteDeadlineMs", toJson blockedElapsed), ("activeWriteDeadlineMs", toJson activeElapsed),
    ("forcedCloseMs", toJson forcedElapsed)]).compress

public def run (server : String) : EIO ClientError Unit := do
  mockChecks server

end RosettaTestSuite.TransportAndClient
