/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

import RosettaProverProfiles

open Lean Rosetta

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError message

private def range (sl sc el ec : Nat) : Lsp.Range :=
  { start := ⟨sl, sc⟩, «end» := ⟨el, ec⟩ }

private def pureChecks : IO Unit := do
  let source := "😀alpha\r\n  βeta\n"
  check (byteOffset? source ⟨0, 1⟩ == none) "accepted half a surrogate pair"
  check (byteOffset? source ⟨0, 7⟩ == some 9) "incorrect UTF-16 end of line"
  check (byteOffset? source ⟨0, 8⟩ == none) "accepted CRLF as line content"
  check (byteOffset? source ⟨8, 0⟩ == none) "accepted nonexistent line"
  check (byteRange? source (range 1 2 0 0) == none) "accepted reversed range"
  let mixed := "😀a\rβ\r\nc\n"
  let index := SourceIndex.ofString mixed
  check (index.lineCount == 4 && index.endPosition == ⟨3, 0⟩) "wrong mixed-ending line count"
  let boundaries : Array (Lsp.Position × Nat) :=
    #[(⟨0, 3⟩, 5), (⟨1, 0⟩, 6), (⟨1, 1⟩, 8), (⟨2, 0⟩, 10), (⟨3, 0⟩, 12)]
  for (position, offset) in boundaries do
    check (index.byteOffset? position == some offset && index.position? offset == some position)
      s!"wrong mixed-ending byte conversion at {position}"
  check (index.position? 2 == none && index.position? 9 == none && index.position? 13 == none)
    "accepted a byte inside a UTF-8 character or CRLF, or past EOF"
  check (index.clampedByteRange? (range 0 99 1 99) == some (range 0 3 1 1, 5, 8) &&
    index.clampedByteRange? (range 0 99 0 100) == some (range 0 3 0 3, 5, 5) &&
    index.clampedByteRange? (range 0 100 0 99) == none &&
    index.clampedByteRange? (range 0 1 1 99) == none && index.clampedByteRange? (range 0 0 4 0) == none)
    "server range clamping hid invalid positions or lost end-of-line semantics"
  let mixedProjection ← IO.ofExcept <| compose #[.generated "pre\r\n",
    .source { uri := "mixed", source := index, range := range 0 2 3 0 }]
  let mixedMapped ← IO.ofExcept <| mixedProjection.mapRange (range 1 0 3 1)
  check (mixedMapped.locations.size == 1 && mixedMapped.locations[0]!.range == range 0 2 2 1)
    "projection mapping through mixed endings changed source coordinates"
  let sourceIndex := SourceIndex.ofString source
  let projection ← IO.ofExcept <| compose #[
    .generated "//\n", .source { uri := "source", source := sourceIndex, range := range 0 0 0 7 },
    .generated "\n", .source { uri := "source-two", source := sourceIndex, range := range 1 2 1 6 },
    .generated "\n}" ]
  check (projection.text == "//\n😀alpha\nβeta\n}") "projection changed source text"
  let mapped ← IO.ofExcept <| projection.mapRange (range 1 2 1 7)
  check (mapped.locations.size == 1 && !mapped.containsGenerated &&
    mapped.locations[0]!.range == range 0 2 0 7) "incorrect mapped source range"
  let cross ← IO.ofExcept <| projection.mapRange (range 1 6 2 2)
  check (cross.locations.size == 2 && cross.containsGenerated &&
    cross.locations[1]!.range == range 1 2 1 4 && cross.locations[1]!.uri == "source-two")
    "cross-piece mapping lost provenance"
  let point ← IO.ofExcept <| projection.mapRange (range 2 0 2 0)
  check (point.locations.size == 1 && point.locations[0]!.range == range 1 2 1 2)
    "empty range chose the preceding piece"
  check (!(projection.mapRange (range 1 1 1 2)).isOk) "mapped an invalid surrogate position"
  let (normalized, mapped) ← IO.ofExcept <| projection.mapServerRange (range 1 2 1 99)
  check (normalized == range 1 2 1 7 && mapped.locations[0]?.any (·.range == range 0 2 0 7) &&
    !(projection.mapRange (range 1 2 1 99)).isOk)
    "strict and server range projection did not distinguish oversized columns"
  let emptyIndex := SourceIndex.ofString ""
  let empty ← IO.ofExcept <| compose #[.source {
    uri := "empty-source", source := emptyIndex, range := emptyIndex.fullRange }]
  let emptyMapped ← IO.ofExcept <| empty.mapRange (range 0 0 0 0)
  check (emptyMapped.locations.size == 1 && emptyMapped.locations[0]!.uri == "empty-source")
    "empty authored fragment lost its source identity"
  let first := SourceIndex.ofString "😀"
  let second := SourceIndex.ofString "β"
  let seam ← IO.ofExcept <| compose #[
    .source { uri := "same", source := first, range := first.fullRange },
    .source { uri := "empty", source := emptyIndex, range := emptyIndex.fullRange },
    .source { uri := "same", source := second, range := second.fullRange },
    .source { uri := "end", source := emptyIndex, range := emptyIndex.fullRange }]
  let fragments ← IO.ofExcept <| seam.mapRange (range 0 0 0 3)
  check (fragments.locations.map (·.source.text) == #["😀", "β"])
    "projected slices mixed distinct source snapshots of the same URI or included empty slices"
  let boundary ← IO.ofExcept <| seam.mapRange (range 0 2 0 2)
  check (boundary.locations.size == 1 && boundary.locations[0]!.source.text == "β")
    "a point at a seam was assigned to an empty or preceding slice"
  let eof ← IO.ofExcept <| seam.mapRange (range 0 3 0 3)
  check (eof.locations.size == 1 && eof.locations[0]!.uri == "end")
    "an EOF point lost its final empty source segment"
  -- Inverse `Projection.projectPosition?` maps source positions forward into composed text.
  check (projection.projectPosition? "source" ⟨0, 0⟩ == some ⟨1, 0⟩)
    "projectPosition? missed start of emoji piece"
  check (projection.projectPosition? "source" ⟨0, 2⟩ == some ⟨1, 2⟩)
    "projectPosition? shifted UTF-16 offset after emoji"
  check (projection.projectPosition? "source" ⟨0, 7⟩ == some ⟨1, 7⟩)
    "projectPosition? missed exact end of piece"
  check ((projection.projectPosition? "source" ⟨0, 1⟩).isNone)
    "projectPosition? accepted surrogate-interior UTF-16 offset"
  check ((projection.projectPosition? "source" ⟨0, 8⟩).isNone)
    "projectPosition? accepted column beyond piece end"
  check ((projection.projectPosition? "source-two" ⟨1, 1⟩).isNone)
    "projectPosition? accepted position before slice start"
  check (projection.projectPosition? "source-two" ⟨1, 2⟩ == some ⟨2, 0⟩ &&
      projection.projectPosition? "source-two" ⟨1, 5⟩ == some ⟨2, 3⟩ &&
      projection.projectPosition? "source-two" ⟨1, 6⟩ == some ⟨2, 4⟩)
    "projectPosition? failed on sliced second piece"
  check ((projection.projectPosition? "missing" ⟨0, 0⟩).isNone)
    "projectPosition? accepted unknown URI"
  -- Shared boundary across adjacent slices of the same URI prefers the following piece (matching mapRange).
  let splitSrc := SourceIndex.ofString "abcd"
  let splitProj ← IO.ofExcept <| compose #[
    .source { uri := "u", source := splitSrc, range := range 0 0 0 2 },
    .generated "\n  ",
    .source { uri := "u", source := splitSrc, range := range 0 2 0 4 }]
  check (splitProj.projectPosition? "u" ⟨0, 1⟩ == some ⟨0, 1⟩ &&
      splitProj.projectPosition? "u" ⟨0, 2⟩ == some ⟨1, 2⟩ &&
      splitProj.projectPosition? "u" ⟨0, 4⟩ == some ⟨1, 4⟩)
    "projectPosition? failed shared-boundary precedence across adjacent pieces"
  check (empty.projectPosition? "empty-source" ⟨0, 0⟩ == some ⟨0, 0⟩)
    "projectPosition? failed on empty source segment"
  let targetRange := range 1 0 3 0
  let selection := range 1 4 1 8
  let targets ← IO.ofExcept <| definitionTargets <| .arr #[
    Json.mkObj [("uri", "file:///one"), ("range", toJson selection)],
    Json.mkObj [("targetUri", "file:///two"), ("targetRange", toJson targetRange),
      ("targetSelectionRange", toJson selection)]]
  check (targets.size == 2 && targets[1]!.range == targetRange &&
    targets[1]!.selectionRange == selection) "definition targets lost information"
  let provider := Json.mkObj [("legend", Json.mkObj [
    ("tokenTypes", toJson #["function"]), ("tokenModifiers", toJson #["declaration"])])]
  let validTokens := Json.mkObj [("data", toJson #[0, 2, 5, 0, 1])]
  let spans ← IO.ofExcept <| semanticSpans source provider validTokens
  check (spans.size == 1) "valid Unicode semantic token was rejected"
  for data in #[#[0, 1, 1, 0, 0], #[0, 2, 1, 9, 0], #[0, 2, 1, 0, 2], #[0, 2]] do
    check (!(semanticSpans source provider (Json.mkObj [("data", toJson data)])).isOk)
      "invalid semantic token was accepted"

private def bundleChecks : IO Unit := do
  let request : Request := {
    key := "body", context := "demo", kind := .code
    text := "abcd\n", origins := #[⟨"file:///authored", 10, 2⟩, ⟨"file:///authored", 11, 0⟩] }
  let bundle : Bundle := {
    requests := #[{
      key := request.key, context := request.context, kind := request.kind, text := request.text
      languageId := "test", tokens := .ok #[], diagnostics := #[], queries := #[] }]
    contexts := #[{
      key := "demo", languageId := "test", diagnosticCoverage := "test"
      completion := .null, provenance := Json.mkObj [("revision", toJson "caller-owned")], generatedDiagnostics := #[] }] }
  IO.ofExcept bundle.validate
  let some initial := bundle.requests[0]? | throw <| IO.userError "missing test snapshot"
  for spans in #[
      #[{ range := range 0 0 0 3, tokenType := "test", modifiers := #[] },
        { range := range 0 2 0 4, tokenType := "test", modifiers := #[] }],
      #[{ range := range 0 1 0 1, tokenType := "test", modifiers := #[] }],
      #[{ range := range 0 1 1 0, tokenType := "test", modifiers := #[] }],
      #[{ range := range 0 2 0 4, tokenType := "test", modifiers := #[] },
        { range := range 0 0 0 2, tokenType := "test", modifiers := #[] }]] do
    let saved := { initial with tokens := .ok spans }
    check (!({ bundle with requests := #[saved] }.validate).isOk)
      "saved bundle accepted invalid spans rejected by the live contract"
  for rev in #[1, 2] do
    check (!({ bundle with formatRevision := rev }.validate).isOk) s!"accepted obsolete bundle revision {rev}"
  let oversized := { initial with diagnostics := #[
    { range := range 0 0 0 99, message := "oversized saved range" }] }
  check (!({ bundle with requests := #[oversized] }.validate).isOk)
    "bundle validation clamped a saved diagnostic range"
  let json ← IO.ofExcept bundle.toJsonString
  check (!json.contains "origins" && !json.contains "file:///authored")
    "saved bundle rev 3 should not embed authored origins or host file URIs"
  let replay ← IO.ofExcept <| Bundle.parseJson json
  check (toJson replay == toJson bundle) "bundle replay lost caller provenance"
  let live := { request with origins := #[⟨"file:///relocated", 40, 4⟩, ⟨"file:///relocated", 41, 0⟩] }
  let found ← IO.ofExcept (replay.find live)
  check (found.matchesRequest live) "bundle lookup did not match the relocated live request"
  let mapped ← IO.ofExcept (live.authoredLocations (range 0 1 0 3))
  check (mapped[0]?.any fun location =>
    location.uri == "file:///relocated" && location.range == range 40 5 40 7)
    "replayed evidence did not use both the new URI and the shifted origin"
  for changed in #[{ live with text := "different\n" },
      { live with context := "other" }, { live with kind := .reference }] do
    check (!found.matchesRequest changed && (match replay.find changed with
      | .error "analysis request changed: body" => true | _ => false))
      "bundle replay accepted changed request content"
  check (match replay.find { live with origins := #[] } with
    | .error "invalid authored line map: body" => true | _ => false)
    "bundle replay accepted a malformed live line map"
  for badOrigins in #[#[], #[⟨"file:///relocated", 40, 4⟩],
      #[⟨"file:///relocated", 40, 4⟩, ⟨"file:///relocated", 41, 0⟩, ⟨"file:///relocated", 42, 0⟩]] do
    check (match ({ live with origins := badOrigins }.authoredLocations (range 0 1 0 3)) with
      | .error "invalid authored line map: body" => true | _ => false)
      "authoredLocations accepted a partial or oversized origin map"
  for rev in #[1, 2] do
    let obsolete := { bundle with formatRevision := rev }
    let obsoleteJson := (toJson obsolete).compress
    check (!obsolete.toJsonString.isOk && !(Bundle.parseJson obsoleteJson).isOk)
      s!"bundle JSON helpers accepted obsolete revision {rev}"
  check (!(Bundle.parseJson "{").isOk) "bundle parser accepted malformed JSON"
  let mapped ← IO.ofExcept <| request.authoredLocations (range 0 1 0 3)
  check (mapped[0]?.any (·.range == range 10 3 10 5)) "authored diagnostic mapping is not derived correctly"

  let mixed := { request with text := "😀a\rβ\r\nc\n", origins := #[
    ⟨"file:///authored", 10, 2⟩, ⟨"file:///authored", 11, 0⟩,
    ⟨"file:///authored", 12, 1⟩, ⟨"file:///authored", 13, 0⟩] }
  let mapped ← IO.ofExcept <| mixed.authoredLocations (range 0 2 2 1)
  check (mapped.map (·.range) == #[range 10 4 10 5, range 11 0 11 1, range 12 1 12 2])
    "authored diagnostics used different line endings from source projection"
  let some initial := bundle.requests[0]? | throw <| IO.userError "missing test snapshot"
  let mixedSnapshot := { initial with text := mixed.text, tokens := .ok #[
    { range := range 1 0 1 1, tokenType := "test", modifiers := #[] }] }
  IO.ofExcept ({ bundle with requests := #[mixedSnapshot] }.validate)
  let invalid := { mixedSnapshot with tokens := .ok #[
    { range := range 1 0 1 2, tokenType := "test", modifiers := #[] }] }
  check (!({ bundle with requests := #[invalid] }.validate).isOk)
    "saved tokens accepted an oversized column"

private def sourceSnapshotChecks : IO Unit := do
  let diagnostic : Lsp.Diagnostic := { range := range 1 0 1 1, message := "sample" }
  let query : QuerySnapshot := {
    range := range 0 2 0 5, hover := .ok (some ⟨"plaintext", "type info"⟩), definitions := .ok #[] }
  let snapshot : SourceSnapshot := {
    uri := "file:///source.cpp", range := range 4 2 5 1, text := "😀foo\nx", languageId := "cpp"
    tokens := .ok #[{ range := query.range, tokenType := "function", modifiers := #[] }]
    diagnostics := #[diagnostic], queries := #[query] }
  IO.ofExcept snapshot.validate
  let json ← IO.ofExcept snapshot.toJsonString
  let saved ← IO.ofExcept (SourceSnapshot.parseJson json)
  check (toJson snapshot == toJson saved) "source snapshot JSON changed the evidence"
  for invalid in #[{ snapshot with uri := "" }, { snapshot with range := range 5 0 4 1 },
      { snapshot with tokens := .ok #[{ range := range 0 1 0 5, tokenType := "function", modifiers := #[] }] },
      { snapshot with queries := #[{ query with range := range 0 0 0 6 }] },
      { snapshot with queries := #[{ query with localTargets := #["other"] }] },
      { snapshot with diagnostics := #[{ diagnostic with range := range 1 0 1 2 }] }] do
    check (!invalid.validate.isOk && !invalid.toJsonString.isOk &&
      !(SourceSnapshot.parseJson (toJson invalid).compress).isOk)
      "source snapshot validation accepted malformed saved coordinates"
  let multiline := { snapshot with
    text := "α\n😀", range := range 7 4 8 2
    tokens := .ok #[], diagnostics := #[], queries := #[] }
  let empty := { multiline with text := "", range := range 7 4 7 4 }
  for valid in #[multiline, empty,
      { multiline with text := "α\r\n😀" },
      { multiline with text := "😀", range := range 7 4 7 6 }] do
    IO.ofExcept valid.validate
    let restored ← IO.ofExcept (valid.toJsonString >>= SourceSnapshot.parseJson)
    check (toJson restored == toJson valid) "exact UTF-16 snapshot range did not survive replay"
  for wrongRange in #[range 7 4 7 4, range 7 4 8 1, range 7 4 9 2] do
    let invalid := { multiline with range := wrongRange }
    let rejectsExtent {α : Type} : Except String α → Bool
      | .error error => error == "source snapshot range does not match the captured text"
      | .ok _ => false
    check (rejectsExtent invalid.validate && rejectsExtent invalid.toJsonString &&
      rejectsExtent (SourceSnapshot.parseJson (toJson invalid).compress))
      s!"snapshot accepted an extent inconsistent with its text: {toJson wrongRange}"
  check (!(SourceSnapshot.parseJson "{").isOk) "source snapshot accepted malformed JSON"

private def awaitNotification (client : Client) (method : String) : IO Unit := do
  let deadline := (← IO.monoMsNow) + 2000
  repeat
    let (notifications, _) ← client.notifications
    if notifications.any (fun message =>
        (message.getObjValAs? String "method").toOption == some method) then return
    check ((← IO.monoMsNow) < deadline) s!"missing notification: {method}"
    IO.sleep 2

private def failsWith (action : EIO ClientError α) (accept : ClientError → Bool) : EIO ClientError Bool := do
  try
    discard action
    return false
  catch error => return accept error

private def heldParams (document : Document) (tag : String) : Json := Json.mkObj [
  ("textDocument", Json.mkObj [("uri", toJson document.uri)]), ("tag", toJson tag)]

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

private def localDefinitionChecks (server : String) : EIO ClientError Unit := do
  let profile : ContextProfile := {
    key := "demo", languageId := "test"
    client := {
      command := "python3", args := #[server], root := "."
      initializationOptions := Json.mkObj [("mode", toJson "local-definition")] }
    overlay := AnalysisOverlay.static "/tmp/rosetta-analysis.mock"
    collectDiagnostics := fun _ _ => pure { coverage := "mock", diagnostics := #[
      { range := range 0 0 0 99, message := "source" },
      { range := range 0 99 1 0, message := "generated" }] } }
  let declaration : Request := {
    key := "decl", context := profile.key, kind := .code
    text := "x", origins := #[⟨"authored", 0, 0⟩] }
  let exact := { declaration with key := "exact", kind := .reference }
  let oversized := { exact with key := "oversized" }
  let bundle ← analyze #[profile] #[declaration, exact, oversized]
  let snapshot ← IO.ofExcept <| bundle.find declaration
  check (snapshot.diagnostics.map (·.range) == #[range 0 0 0 1] &&
    bundle.contexts[0]?.any (fun context =>
      context.generatedDiagnostics.map (·.range) == #[range 0 1 1 0]))
    "analysis did not normalize live diagnostic columns before saving source and generated ranges"
  for (request, endCharacter) in #[(exact, 1), (oversized, 99)] do
    let snapshot ← IO.ofExcept <| bundle.find request
    let #[query] := snapshot.queries | check false s!"{request.key}: expected one reference query"
    let .ok #[target] := query.definitions | check false s!"{request.key}: expected one definition target"
    check (target.uri == (System.Uri.pathToUri (← profile.overlay).document : String) &&
      target.range == range 0 0 1 0 && target.selectionRange == range 0 0 0 endCharacter)
      s!"{request.key}: analysis changed the reported definition target"
    check (query.localTargets == #["decl"])
      s!"{request.key}: expected local definition target decl, got {repr query.localTargets}"

private def analysisFailureChecks (server : String) : EIO ClientError Unit := do
  for mode in #["server-error", "disconnect", "protocol"] do
    let profile : ContextProfile := {
      key := "demo", languageId := "test"
      client := {
        command := "python3", args := #[server], root := "."
        initializationOptions := Json.mkObj [("mode", toJson "workspace"), ("tokenMode", toJson mode)] }
      overlay := AnalysisOverlay.static "/tmp/rosetta-analysis.mock"
      collectDiagnostics := fun _ _ => pure { coverage := "mock", diagnostics := #[] } }
    let request : Request := {
      key := "body", context := "demo", kind := .code
      text := "x", origins := #[⟨"authored", 0, 0⟩] }
    let result ← (analyze #[profile] #[request]).toBaseIO
    check (match mode, result with
      | "server-error", .ok bundle => bundle.requests[0]?.any (fun snapshot => snapshot.tokens matches .failed _)
      | "disconnect", .error (.documentCleanup _ _ .disconnected (some .disconnected)) => true
      | "protocol", .error (.protocol _) => true
      | _, _ => false) s!"analysis erased or misclassified {mode}: {repr result.toOption.isSome}"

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
  cleanupFailureChecks server
  IO.println <| (Json.mkObj [("mock", "passed"), ("chattyDeadlineMs", toJson chattyElapsed),
    ("blockedWriteDeadlineMs", toJson blockedElapsed), ("activeWriteDeadlineMs", toJson activeElapsed),
    ("forcedCloseMs", toJson forcedElapsed)]).compress

private def queryParams (uri : String) (line character : Nat) : Json := Json.mkObj [
  ("textDocument", Json.mkObj [("uri", toJson uri)]),
  ("position", toJson (⟨line, character⟩ : Lsp.Position))]

open ProverProfiles in
private def profileChecks : EIO ClientError Unit := do
  let options := Json.mkObj [
    ("checkOnSave", toJson true),
    ("custom", toJson "preserved"),
    ("cargo", Json.mkObj [("features", toJson #["custom-feature"]), ("buildScripts", Json.mkObj [
      ("invocationStrategy", toJson "per_workspace"), ("enable", toJson true)])]),
    ("diagnostics", Json.mkObj [("enable", toJson false), ("disabled", toJson #["example"])])]
  let config : Config := { client := {
    command := "unused", root := ".", initializationOptions := options
    experimentalCapabilities := Json.mkObj [("customExtension", toJson true), ("serverStatusNotification", toJson false)] } }
  let rust ← rustProfile "rust" { toConfig := config, document := "src/lib.rs" }
  let actual := rust.client.initializationOptions
  let scripts := (actual.getObjValD "cargo").getObjValD "buildScripts"
  let diagnosticOptions := actual.getObjValD "diagnostics"
  check (actual.getObjValD "custom" == toJson "preserved" &&
    (actual.getObjValD "cargo").getObjValD "features" == toJson #["custom-feature"] &&
    scripts.getObjValD "invocationStrategy" == toJson "per_workspace" &&
    scripts.getObjValD "enable" == toJson false &&
    actual.getObjValD "checkOnSave" == toJson false &&
    diagnosticOptions.getObjValD "enable" == toJson true &&
    diagnosticOptions.getObjValD "disabled" == toJson #["example"] &&
    rust.client.experimentalCapabilities.getObjValD "customExtension" == toJson true &&
    rust.client.experimentalCapabilities.getObjValD "serverStatusNotification" == toJson true)
    "Rust profile discarded caller configuration or failed to apply its policy"
  for (reference, offset) in #[("αλφα::step", "αλφα::".utf8ByteSize), ("math::β", 6),
      ("::math::r#type", 8), ("step(x::y)", 0)] do
    check (rust.referenceQueryOffset reference == offset) s!"incorrect Rust reference offset: {reference}"
  let coqOptions := Json.mkObj [("check_only_on_request", toJson true),
    ("eager_diagnostics", toJson true), ("send_diags", toJson false), ("max_errors", toJson (0 : Nat))]
  let coq ← coqProfile "rocq" {
    toConfig := { config with client := { config.client with initializationOptions := coqOptions } }
    document := "Probe.v" }
  let actual := coq.client.initializationOptions
  check (actual.getObjValD "max_errors" == toJson (0 : Nat) &&
    actual.getObjValD "check_only_on_request" == toJson false &&
    actual.getObjValD "eager_diagnostics" == toJson false &&
    actual.getObjValD "send_diags" == toJson true)
    "Rocq profile discarded the error limit or failed to apply its diagnostic policy"
  let invalid ← (rustClientConfig { config.client with initializationOptions := toJson true }).toBaseIO
  check (invalid matches .error (.invalidInput _)) "malformed profile options lost typed error"

open ProverProfiles in
private def directProfileChecks (server : String) : EIO ClientError Unit := do
  let server ← IO.FS.realPath server
  IO.FS.withTempDir fun root => do
    let mock := fun (prover : String) => ({
      command := "python3", args := #[server.toString], root
      initializationOptions := Json.mkObj [("mode", "profile"), ("prover", toJson prover)]
    } : ClientConfig)
    let file := root / "member"
    IO.FS.writeFile file "fixture"
    let uri := System.Uri.pathToUri file
    let text ← IO.FS.readFile file
    Client.withSession (← rustClientConfig (mock "rust")) fun client =>
      client.withDocument uri "rust" text fun doc => do
        let evidence ← rustDiagnostics doc 2000
        check (evidence.diagnostics.isEmpty &&
          evidence.completion.getObjValD "observedProcessStatus" == Json.mkObj [("quiescent", toJson true)] &&
          evidence.completion.getObjValD "admittedDocumentVersion" == toJson doc.version)
          "Layer 1 Rust did not observe status and pull current diagnostics"
    Client.withSession (← coqClientConfig (mock "coq")) fun client =>
      client.withDocument uri "coq" text fun doc => do
        let evidence ← coqDiagnostics doc 2000
        check (evidence.diagnostics.map (·.message) == #["coq diagnostic"] &&
          evidence.completion.getObjValD "version" == toJson doc.version &&
          (evidence.completion.getObjValD "completed").getObjValD "status" == toJson #["Yes"])
          "Layer 1 Rocq did not wait for final diagnostics before asking for completion"
    Client.withSession (← clangdClientConfig (mock "clangd")) fun client => do
      client.withDocument uri "c" text fun doc => do
        let evidence ← clangdDiagnostics doc 2000
        check (evidence.coverage == "clangd current-version push diagnostics" &&
          evidence.diagnostics.map (·.message) == #["clangd diagnostic"] &&
          evidence.completion.getObjValD "admittedDocumentVersion" == toJson doc.version)
          "Layer 1 clangd did not return current-version evidence"
      client.withDocument uri "c" "hold diagnostics" fun doc => do
        discard <| client.request "test/null" .null
        check ((← doc.diagnostics).any (·.version?.isNone)) "expected an unversioned diagnostic fixture"
        check (← failsWith (clangdDiagnostics doc 25)
          (fun error => error matches .deadline "clangd current-version diagnostics"))
          "clangd accepted unversioned diagnostics"
        let cancel ← Std.CancellationToken.new
        let waiting ← IO.Promise.new
        let task ← EIO.asTask (do
          waiting.resolve ()
          clangdDiagnostics doc 2000 (some cancel)) .dedicated
        IO.wait waiting.result!
        IO.sleep 20
        cancel.cancel
        check ((← IO.wait task) matches .error (.cancelled "clangd current-version diagnostics"))
          "clangd did not cancel its diagnostic wait"
    let config : IsabelleConfig := {
      executable := "./isabelle", root := root / ".", logic := "Pure", imports := #["Pure"]
      sessionDirectories := #["sessions"] }
    let isabelle ← isabelleClientConfig config
    check (isabelle.root == (← IO.FS.realPath root) && (System.FilePath.mk isabelle.command).isAbsolute &&
      isabelle.args == #["vscode_server", "-o", "vscode_pide_extensions=true", "-o",
        "vscode_caret_perspective=0", "-l", "Pure", "-n", "-d", "sessions"] &&
      isabelle.retainedNotificationMethods == #["PIDE/decoration"])
      "Layer 1 Isabelle lost session settings"
    check (← failsWith (isabelleClientConfig { config with imports := #[] })
      (fun error => error matches .invalidInput _)) "Layer 1 Isabelle accepted missing imports"
    let peer := mock "isabelle"
    Client.withSession { isabelle with
        command := peer.command, args := peer.args
        initializationOptions := peer.initializationOptions } fun client =>
      client.withDocument uri "isabelle" text fun doc => do
        discard <| client.request "test/null" .null
        check ((← doc.diagnostics).any (·.version? == some doc.version))
          "Layer 1 Isabelle did not admit its document"

open ProverProfiles in
private def clangdProfileChecks (server : String) : EIO ClientError Unit := do
  let server ← IO.FS.realPath server
  IO.FS.withTempDir fun root => do
    let root ← IO.FS.realPath root
    let database := root / "with spaces"
    let raw : ClientConfig := {
      command := "python3", args := #[server.toString], root
      initializationOptions := Json.mkObj [("mode", "analysis"), ("pushDiagnostics", toJson true)] }
    let configured ← clangdClientConfig { raw with root := "." } (some "build")
    let cwd ← IO.FS.realPath "."
    check (configured.args == raw.args ++ #["--offset-encoding=utf-16", "--background-index=false",
      s!"--compile-commands-dir={cwd / "build"}"])
      "relative clangd database was not resolved against the project root"
    let configured ← clangdClientConfig raw (some database) true
    check (configured.args == raw.args ++ #["--offset-encoding=utf-16", "--background-index",
      s!"--compile-commands-dir={database}"])
      "clangd lost the absolute database or background-index option"
    for flag in #["--compile-commands-dir", "--compile-commands-dir=other", "--background-index",
        "--background-index=false", "-background-index=0", "--offset-encoding", "--offset-encoding=utf-16",
        "-offset-encoding", "-offset-encoding=utf-8"] do
      check (← failsWith (clangdClientConfig { raw with args := raw.args.push flag })
        (fun error => error matches .invalidInput _)) s!"clangd accepted a conflicting flag: {flag}"
    check (← failsWith (clangdClientConfig raw (some ""))
      (fun error => error matches .invalidInput _)) "clangd accepted an empty database directory"

    let config : ClangdConfig := { client := raw, document := "fixture.cpp", preamble := "#define USER 1" }
    check (← failsWith (clangdProfile "bad" { config with languageId := "java" })
      (fun error => error matches .invalidInput _)) "clangd accepted an unsupported language ID"
    for kind in #["objective-c", "objective-cpp"] do
      check ((← clangdProfile kind { config with languageId := kind }).languageId == kind)
        "clangd rejected an Objective-C language ID"
    let overlay ← AnalysisOverlay.static "fixture.c" "before\n" "after\n"
    check (overlay.document == "fixture.c" && overlay.preamble == "before\n" && overlay.postamble == "after\n")
      "static overlay discarded its path or envelope"

    for (language, file) in #[("c", "fixture.c"), ("cpp", "fixture.cpp")] do
      let cpp := language == "cpp"
      let profile ← clangdProfile language { config with
        document := file, languageId := language, backgroundIndex := cpp
        compileCommandsDir? := some (if cpp then database else "build") }
      let expectedArgs := if cpp then #["--background-index", s!"--compile-commands-dir={database}"]
        else #["--background-index=false", s!"--compile-commands-dir={root / "build"}"]
      check (profile.client.args == raw.args ++ #["--offset-encoding=utf-16"] ++ expectedArgs)
        "clangd profile did not apply its client settings"
      let overlay ← profile.overlay
      check (overlay.document == file && overlay.postamble.isEmpty && overlay.preamble == "#define USER 1\n")
        "clangd did not compose its preamble"
      let withLineEnd ← clangdProfile language { config with preamble := config.preamble ++ "\n" }
      check ((← withLineEnd.overlay).preamble == overlay.preamble) "clangd duplicated the preamble newline"
      for (reference, offset) in #[("step", 0), ("arithmetic::step", 12), ("::arithmetic::step", 14),
          ("αλφα::β", "αλφα::".utf8ByteSize), ("::a::value2", 5), ("step(1)", 0),
          ("arithmetic::2step", 0), ("ns::r#type", 0), ("ns::::step", 0), ("ns::", 0)] do
        check (profile.referenceQueryOffset reference == offset) s!"incorrect clangd reference offset: {reference}"
      let code : Request := {
        key := "body", context := language, kind := .code
        text := if language == "c" then "int step(int n) { return n + USER; }"
          else "namespace arithmetic { int step(int n) { return n + USER; } }"
        origins := #[⟨"authored", 0, 0⟩] }
      let first := { code with
        key := "first", kind := .reference
        text := if language == "c" then "step" else "arithmetic::step" }
      let second := { first with
        key := "second"
        text := if language == "c" then "step" else "::arithmetic::step" }
      let between := { code with key := "between", text := "// between references" }
      let allocated ← IO.mkRef 0
      let texts ← IO.mkRef (#[] : Array (String × String))
      let profile := { profile with
        overlay := do
          let serial ← allocated.get
          allocated.set (serial + 1)
          pure { overlay with document := s!"{serial}-{file}", postamble := "// end overlay\n" }
        collectDiagnostics := fun doc cancel? => do
          let text ← doc.text
          texts.modify (·.push (doc.uri, text))
          profile.collectDiagnostics doc cancel? }
      Client.withSession profile.client fun client => do
        let before := "/* Ω😀 */ int "
        let column := before.utf16Length
        let utf16Uri := System.Uri.pathToUri (root / file)
        client.withDocument utf16Uri language (before ++ "x;") fun doc => do
          let hover ← doc.hover ⟨0, column⟩
          let definitions ← doc.definitions ⟨0, column⟩
          check (hover.any (·.text == "mock hover x") &&
            definitions.any (·.selectionRange == range 0 column 0 (column + 1)))
            "clangd positions after Unicode and emoji were not UTF-16"
        for serial in [0:2] do
          let bundle ← analyzeWithClient client profile #[code, first, between, second] { maxQueriesPerCodeBlock := 0 }
          check (bundle.contexts[0]?.any (fun c => c.languageId == language &&
            c.diagnosticCoverage == "clangd current-version push diagnostics"))
            "clangd did not record its language or diagnostic coverage"
          for reference in #[first, second] do
            let snapshot ← IO.ofExcept (bundle.find reference)
            check (match snapshot.queries with
              | #[{ hover := .ok (some hover), localTargets, .. }] =>
                hover.text == "mock hover step" && localTargets == #[code.key]
              | _ => false) "clangd did not query the final identifier in a reference"
          let some (uri, text) := (← texts.get)[serial]? | throw (.protocol "missing clangd overlay")
          let expected := overlay.preamble ++ code.text ++ "\n" ++
            "__attribute__((__unused__)) static void rosetta_reference_0(void) { (void)(" ++ first.text ++ "); }\n" ++
            between.text ++ "\n" ++
            "__attribute__((__unused__)) static void rosetta_reference_1(void) { (void)(" ++ second.text ++ "); }\n" ++
            "// end overlay\n"
          check (uri == System.Uri.pathToUri (root / s!"{serial}-{file}") && text == expected)
            "clangd did not compose distinct indexed reference wrappers in a fresh overlay"
      check ((← allocated.get) == 2) "analysis did not allocate a fresh overlay exactly once per run"

private def probe (language command root : String) : EIO ClientError Unit := do
  let root ← IO.FS.realPath root
  let config : ProverProfiles.Config := { client := { command, root, timeoutMs := 15000 } }
  let profile ← match language with
    | "rust" => ProverProfiles.rustProfile language { toConfig := config, document := "src/lib.rs" }
    | "rocq" => ProverProfiles.coqProfile language { toConfig := config, document := "Probe.v" }
    | _ => throw <| ClientError.invalidInput s!"unknown probe language: {language}"
  let file := root / (← profile.overlay).document
  let text ← IO.FS.readFile file
  let uri := (System.Uri.pathToUri file : String)
  Client.withSession profile.client fun client => do
    let mut document ← client.openDocument uri profile.languageId text
    let baseline ← profile.collectDiagnostics document none
    let (line, character) := if language == "rust" then (7, 32) else (6, 7)
    let result ← document.request "textDocument/definition" (queryParams uri line character)
    let targets ← IO.ofExcept <| definitionTargets result
    let hover ← document.request "textDocument/hover" (queryParams uri line character)
    let (blockLine, blockCharacter) := if language == "rust" then (4, 36) else (2, 20)
    let blockDefinition ← document.request "textDocument/definition" (queryParams uri blockLine blockCharacter)
    let blockTargets ← IO.ofExcept <| definitionTargets blockDefinition
    check (targets.any fun target => blockTargets.any fun block =>
      target.uri == block.uri && target.selectionRange == block.selectionRange)
      "block and named reference did not resolve to the same declaration"
    let caps ← client.capabilities
    let spans ← if caps.getObjValD "semanticTokensProvider" == .null then pure #[] else do
      let spans ← document.semanticTokens
      check (!spans.isEmpty) "server advertised semantic tokens but returned no spans"
      pure spans
    check (!(baseline.diagnostics.any (·.severity? == some .error))) "valid authored block has errors"

    -- Analyze an unsaved invalid fragment in the real project. The prefix is
    -- generated context; only the fragment has an authored-source location.
    let invalid := if language == "rust" then "fn invalid( {\n"
      else "Check missing_name.\n"
    let invalidSource := SourceIndex.ofString invalid
    let projection ← IO.ofExcept <| compose #[.generated (text ++ "\n"),
      .source { uri := "verso-source://spike/invalid", source := invalidSource, range := invalidSource.fullRange }]
    document ← document.change projection.text
    let errors ← profile.collectDiagnostics document none
    let invalidHasError := errors.diagnostics.any (·.severity? == some .error)
    let mut mappedLocations := #[]
    for diagnostic in errors.diagnostics do
      let (_, mapped) ← IO.ofExcept <| projection.mapServerRange diagnostic.range
      for location in mapped.locations do
        mappedLocations := mappedLocations.push <| Json.mkObj [
          ("uri", toJson location.uri), ("range", toJson location.range),
          ("message", toJson diagnostic.message)]
    document ← document.change text
    let restored ← profile.collectDiagnostics document none
    check (!(restored.diagnostics.any (·.severity? == some .error))) "error survived document restoration"

    let mut detachedDefinition := Json.null
    if language == "rust" then
      let detachedUri := (System.Uri.pathToUri (root / "Detached.rs") : String)
      let detached ← client.openDocument detachedUri "rust"
        "use rosetta_spike::step;\nfn probe() { let _ = step; }\n"
      detachedDefinition ← detached.request "textDocument/definition" (queryParams detachedUri 1 22)
    let (notifications, dropped) ← client.notifications
    let diagnostics ← document.diagnostics
    let output := Json.mkObj [
      ("language", toJson language), ("capabilities", caps),
      ("definition", result), ("targets", toJson targets), ("hover", hover),
      ("blockDefinition", blockDefinition), ("semanticSpans", toJson spans),
      ("baselineDiagnostics", toJson baseline.diagnostics), ("completion", baseline.completion),
      ("invalidCompletion", errors.completion), ("invalidDiagnostics", toJson errors.diagnostics),
      ("mappedDiagnostics", toJson mappedLocations), ("restoredDiagnostics", toJson restored.diagnostics),
      ("detachedDefinition", detachedDefinition),
      ("diagnostics", toJson diagnostics), ("notifications", toJson notifications),
      ("droppedNotifications", toJson dropped), ("stderr", toJson (← client.stderr))]
    IO.println output.compress
    check invalidHasError "invalid fragment produced no error"
    check (!mappedLocations.isEmpty) "real diagnostic did not map to the authored fragment"
    check (!targets.isEmpty) s!"{language}: no definition targets"
    check (hover != Json.null) s!"{language}: no hover"

private def assertCheck (condition : Bool) (message : String) : EIO ClientError Unit :=
  unless condition do throw <| ClientError.invalidInput message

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

private def snapshotInterruptionChecks (config : ClientConfig) (file : System.FilePath)
    (location : Lsp.Location) (text : String) : EIO ClientError Unit := do
  let method := "textDocument/semanticTokens/range"
  let request : Request := {
    key := "source", context := "workspace", kind := .code, text
    origins := #[⟨"authored", 0, 0⟩, ⟨"authored", 1, 0⟩] }
  let profile : ContextProfile := {
    key := request.context, languageId := "test-language", client := config, overlay := AnalysisOverlay.static file
    collectDiagnostics := fun document cancel? => do
      let snap ← snapshotRange document location.range { maxQueriesPerCodeBlock := 0, cancel? }
      check (match snap.tokens with
        | .ok spans => spans.any fun span => span.tokenType == "function" && span.range == range 0 7 0 14
        | _ => false)
        "diagnostic snapshot lost semantic coloring"
      return { coverage := "snapshot", diagnostics := #[] } }
  Client.withSession config fun client => do
    let cancel ← Std.CancellationToken.new
    client.notify "test/hold-next-token" .null
    let run (options : AnalysisOptions) := analyzeWithClient client profile #[request] options
    let task ← EIO.asTask (run { maxQueriesPerCodeBlock := 0, cancel? := some cancel }) .dedicated
    awaitNotification client "test/held-highlight"
    discard <| client.request "test/barrier" .null
    cancel.cancel
    check (match ← IO.wait task with | .error (.cancelled actual) => actual == method | _ => false)
      "diagnostic snapshot did not forward cancellation to its in-flight request"
    check ((← client.document? location.uri).isNone) "cancelled diagnostic snapshot leaked its overlay"
    let cancellations ← IO.ofExcept <| (← client.request "test/cancellations" .null).getArr?
    check (cancellations.size == 1) "server did not receive diagnostic snapshot cancellation"
    discard <| client.request "test/release-document" .null

    client.notify "test/hold-next-token" .null
    let started ← IO.monoMsNow
    check (← failsWith (snapshotLocation client profile.languageId location
        { maxQueriesPerCodeBlock := 0, requestTimeoutMs? := some 500 })
      (fun error => match error with | .deadline actual => actual == method | _ => false))
      "workspace snapshot did not forward its request deadline"
    check ((← IO.monoMsNow) - started < 3000) "workspace snapshot used the default deadline"
    check ((← client.document? location.uri).isNone) "expired workspace snapshot leaked its overlay"
    discard <| client.request "test/release-document" .null

    let bundle ← run { maxQueriesPerCodeBlock := 0 }
    check (bundle.contexts[0]?.any (·.diagnosticCoverage == "snapshot"))
      "analysis did not reuse the session after snapshot interruption"

private def featureInterruptionChecks (client : Client) (label method : String)
    (run : Nat → Option Std.CancellationToken → EIO ClientError α) : EIO ClientError Unit := do
  let hold (phase : String) := do
    let signal := s!"test/held/{label}/{method}/{phase}"
    client.notify "test/hold-feature" <| Json.mkObj [("method", toJson method), ("signal", toJson signal)]
    return signal
  let cancel ← Std.CancellationToken.new
  let signal ← hold "cancel"
  let task ← EIO.asTask (run 3000 (some cancel)) .dedicated
  awaitNotification client signal
  cancel.cancel
  check (match ← IO.wait task with | .error (.cancelled actual) => actual == method | _ => false)
    s!"{label} did not forward cancellation to {method}"
  let signal ← hold "timeout"
  let started ← IO.monoMsNow
  check (← failsWith (run 350 none)
    (fun error => match error with | .deadline actual => actual == method | _ => false))
    s!"{label} did not forward its deadline to {method}"
  check ((← IO.monoMsNow) - started < 2500) s!"{label} used the default deadline for {method}"
  awaitNotification client signal

private def snapshotRangeChecks (server : String) : EIO ClientError Unit :=
  Client.withSession {
      command := "python3", args := #[server], root := "."
      initializationOptions := Json.mkObj [("mode", toJson "analysis")] } fun client => do
    let uri := "file:///snapshot.cpp"
    let text := "outside\n😀abcdef word\nnext tail\nlast"
    let selection := range 1 4 2 7
    let owner ← client.openDocument uri "cpp" "old"
    check (owner.languageId == "cpp") "openDocument lost the language ID"
    let doc ← owner.change text
    check (doc.languageId == "cpp") "change lost the language ID"
    check (← failsWith (snapshotDocument owner.toDocument) (fun error => error matches .staleDocument ..))
      "snapshotDocument accepted a stale handle"
    check ((← client.document? uri).any (·.languageId == "cpp")) "document? lost the language ID"
    let pushed : Array Lsp.Diagnostic := #[
      { range := range 0 0 0 7, message := "outside" },
      { range := range 1 2 2 99, message := "overlap" }]
    discard <| client.request "test/publish-diagnostics" <| Json.mkObj [
      ("uri", toJson uri), ("version", toJson doc.version), ("diagnostics", toJson pushed)]
    client.withDocument uri "cpp" text fun borrowed => do
      check (borrowed.languageId == "cpp") "withDocument lost the borrowed language ID"
      let snapshot ← snapshotRange borrowed selection { maxQueriesPerCodeBlock := 1 }
      check (snapshot.uri == uri && snapshot.range == selection && snapshot.languageId == "cpp" &&
        snapshot.text == "cdef word\nnext ta") "snapshot did not slice the UTF-16 range exactly"
      check (match snapshot.tokens with
        | .ok spans => spans.map (·.range) == #[range 0 0 0 4, range 0 5 0 9, range 1 0 1 4, range 1 5 1 7]
        | _ => false) "semantic tokens were not clipped and projected"
      check (snapshot.diagnostics.size == 1 && snapshot.diagnostics[0]?.any (fun diagnostic =>
        diagnostic.message == "overlap" && diagnostic.range == range 0 0 1 7))
        "snapshot did not trim overlapping diagnostics to the slice"
      check (snapshot.queries.size == 1 && snapshot.queries[0]?.any (fun query =>
        query.range == range 0 0 0 4 && query.localTargets.isEmpty &&
        (match query.hover with | .ok (some hover) => hover.text == "mock hover abcdef" | _ => false) &&
        (match query.definitions with
          | .ok targets => targets[0]?.any fun target => target.selectionRange == range 1 2 1 8
          | _ => false)))
        "bounded queries lost their relative ranges or workspace definition targets"
      let filtered ← snapshotRange borrowed selection { queryTokenTypes := #["type"] }
      check (filtered.queries.isEmpty && toJson filtered.tokens == toJson snapshot.tokens)
        "queryTokenTypes affected coloring or failed to filter the queries"
      let evidence : DiagnosticEvidence := {
        coverage := "test", completion := .null
        diagnostics := #[{ range := range 2 5 2 9, message := "supplied" }]
        tokens? := some (.ok #[{ range := range 2 5 2 9, tokenType := "property", modifiers := #[] }]) }
      let supplied ← snapshotRange borrowed selection {} (some evidence)
      check (supplied.diagnostics[0]?.any (fun diagnostic =>
        diagnostic.message == "supplied" && diagnostic.range == range 1 5 1 7))
        "supplied diagnostics did not replace pushed diagnostics"
      check (match supplied.tokens with
        | .ok spans => spans.size == 1 && spans[0]?.any (fun span =>
            span.tokenType == "property" && span.range == range 1 5 1 7)
        | _ => false) "supplied tokens did not replace the RPC tokens"
      check (supplied.queries[0]?.any (fun query => match query.hover with
        | .ok (some hover) => hover.text == "mock hover tail" | _ => false))
        "queries did not use the supplied spans in workspace coordinates"
      let whole ← snapshotDocument borrowed { maxQueriesPerCodeBlock := 0 }
      check (whole.text == text && whole.range == (SourceIndex.ofString text).fullRange &&
        whole.diagnostics.size == 2 && whole.queries.isEmpty)
        "snapshotDocument did not capture the full admitted text"
      for invalid in #[range 1 1 1 4, range 1 0 4 0, range 2 0 1 0] do
        check (← failsWith (snapshotRange borrowed invalid)
          (fun error => error matches .invalidInput _)) "snapshot accepted an invalid document range"
      featureInterruptionChecks client "snapshotRange" "textDocument/hover" fun timeoutMs cancel? =>
        snapshotRange borrowed selection { requestTimeoutMs? := some timeoutMs, cancel? }
    doc.close
    client.withDocument uri "c" "word" fun opened =>
      check (opened.languageId == "c") "withDocument lost the new overlay's language ID"

private def hoverDecodingChecks (document : Document) (position : Lsp.Position) :
    EIO ClientError Unit := do
  let hoverResult (result : Json) := do
    document.client.notify "test/hover-result" result
    document.hover position
  let hover (contents : Json) := hoverResult (Json.mkObj [("contents", contents)])
  let marked := Json.mkObj [("language", "test-language"), ("value", "source")]
  let valid : Array (Json × String × String) := #[
    (Json.mkObj [("kind", "plaintext"), ("value", "plain")], "plaintext", "plain"),
    (Json.mkObj [("kind", "markdown"), ("value", "**rich**")], "markdown", "**rich**"),
    (.str "literal", "plaintext", "literal"),
    (marked, "plaintext", "source"),
    (.arr #[marked, .str "literal"], "plaintext", "source\n\nliteral")]
  for (contents, format, text) in valid do
    let result ← hover contents
    check (result.any (fun item => item.format == format && item.text == text))
      s!"Document.hover lost valid contents: {contents.compress}"

  let valueOnly := Json.mkObj [("value", "hello")]
  for contents in #[Json.mkObj [("kind", toJson (7 : Nat)), ("value", "hello")],
      Json.mkObj [("kind", "html"), ("value", "hello")],
      Json.mkObj [("kind", .null), ("language", "test-language"), ("value", "hello")],
      Json.mkObj [("kind", "markdown"), ("value", .bool true)],
      valueOnly, .arr #[valueOnly],
      .arr #[Json.mkObj [("language", .bool true), ("value", "source")]],
      .arr #[Json.mkObj [("language", "test-language")]], .bool true] do
    check (← failsWith (hover contents) (fun error => error matches .protocol _))
      s!"Document.hover accepted malformed contents: {contents.compress}"

  let withRange := fun value => Json.mkObj [("contents", "x"), ("range", value)]
  for validRange in #[.null, toJson (range 0 7 0 14)] do
    let result ← hoverResult (withRange validRange)
    check (result.any (·.text == "x")) "Document.hover lost contents with a valid optional range"
  check (← failsWith (hoverResult (withRange (.bool true))) (fun error => error matches .protocol _))
    "Document.hover accepted a malformed range"

private def workspaceFeatureChecks (config : ClientConfig) (uri text : String) :
    EIO ClientError Unit := Client.withSession { config with timeoutMs := 4000 } fun client => do
  let position : Lsp.Position := ⟨0, 9⟩
  let closed ← client.withDocument uri "test-language" text fun document => do
    let hover ← document.hover position
    check (hover.any (fun hover => hover.format == "plaintext" && hover.text == "MyType measure()\n\nIndexed member"))
      "Document.hover lost the MarkedString result"
    check ((← document.hover ⟨0, 0⟩).isNone) "Document.hover did not preserve null"
    hoverDecodingChecks document position
    featureInterruptionChecks client "hover" "textDocument/hover"
      (fun timeout cancel? => document.hover position timeout cancel?)
    return document
  check (← failsWith (closed.hover position)
    (fun error => match error with
      | .staleDocument uri version none => uri == closed.uri && version == closed.version
      | _ => false)) "Document.hover accepted a stale handle"

  let container := some "Container"
  let apis : Array (String × String × (String → Nat → Option Std.CancellationToken → EIO ClientError Unit)) := #[
    ("workspaceSymbols", "workspace/symbol", fun name timeout cancel? => discard <| client.workspaceSymbols name timeout cancel?),
    ("lookupSymbols", "workspace/symbol", fun name timeout cancel? => discard <| client.lookupSymbols name container timeout cancel?),
    ("lookupSymbol", "workspace/symbol", fun name timeout cancel? => discard <| client.lookupSymbol name container timeout cancel?),
    ("snapshotSymbol", "analysis", fun name timeout cancel? =>
      discard <| snapshotSymbol client "test-language" name container
        { maxQueriesPerCodeBlock := 0, requestTimeoutMs? := some timeout, cancel? })]
  let cancel ← Std.CancellationToken.new
  cancel.cancel
  for (label, preCancelMethod, run) in apis do
    check (← failsWith (run "measure" 3000 (some cancel))
      (fun error => match error with | .cancelled actual => actual == preCancelMethod | _ => false))
      s!"{label} accepted pre-cancelled work"
    featureInterruptionChecks client label "workspace/symbol" (run "measure")
    let deferred := if label == "workspaceSymbols" then "raw-defer" else "deferred"
    featureInterruptionChecks client label "workspaceSymbol/resolve" (run deferred)
  featureInterruptionChecks client "snapshotSymbol" "textDocument/semanticTokens/range"
    (fun timeout cancel? => snapshotSymbol client "test-language" "measure" container
      { maxQueriesPerCodeBlock := 0, requestTimeoutMs? := some timeout, cancel? })
  check ((← client.document? uri).isNone) "interrupted snapshotSymbol leaked its document"

/-- The indexed declaration starts at a return type whose definition is in another file.
The preceding Unicode comment and the CRLF terminator exercise exact source slicing. -/
private def snapshotSymbolChecks (config : ClientConfig) (expected : Lsp.Location) :
    EIO ClientError Unit := Client.withSession config fun client => do
  let container := some "Container"
  let (symbol, snapshot) ← snapshotSymbol client "cpp" "measure" container
  check (symbol == expected && snapshot.uri == symbol.uri && snapshot.range == symbol.range &&
    snapshot.text == "MyType measure();" && snapshot.languageId == "cpp")
    "symbol snapshot did not capture the indexed workspace slice"
  check (!snapshot.queries.isEmpty && snapshot.queries.all (·.localTargets.isEmpty))
    "symbol snapshot did not collect standalone queries"
  let warning : Lsp.Diagnostic := { range := range 0 16 0 23, message := "ready" }
  let (_, observed) ← snapshotSymbol client "cpp" "measure" container
      (collectDiagnostics? := some fun doc _ => do
        check (doc.languageId == "cpp" && doc.uri == expected.uri) "collector received a different document"
        pure { coverage := "test", completion := .null, diagnostics := #[warning] })
  check (observed.diagnostics[0]?.any (fun diagnostic =>
    diagnostic.message == "ready" && diagnostic.range == range 0 7 0 14))
    "symbol snapshot did not project the readiness evidence"
  for name in #["missing", "measure"] do
    check (← failsWith (snapshotSymbol client "cpp" name) (fun error => error matches .invalidInput _))
      "symbol snapshot accepted missing or ambiguous symbols"
  featureInterruptionChecks client "snapshotSymbol" "workspace/symbol" fun timeoutMs cancel? =>
    snapshotSymbol client "cpp" "measure" container { requestTimeoutMs? := some timeoutMs, cancel? }
  let cancel ← Std.CancellationToken.new
  check (← failsWith
    (snapshotSymbol client "cpp" "measure" container { cancel? := some cancel }
      (some fun _ cancel? => do
        let some token := cancel? | throw (.invalidInput "missing collector cancellation")
        token.cancel
        pure { coverage := "test", completion := .null, diagnostics := #[] }))
    (fun error => error matches .cancelled _)) "symbol snapshot did not honor collector cancellation"
  check ((← client.document? symbol.uri).isNone) "symbol snapshots left their scoped overlay open"
  -- A live modified overlay must be borrowed instead of re-reading stale disk text.
  let modified := "/* 😀 */ Edited measure();\r\n"
  let live ← client.openDocument expected.uri "cpp" modified
  try
    let (liveSymbol, liveSnapshot) ← snapshotSymbol client "cpp" "measure" container
    check (liveSymbol == expected && liveSnapshot.text == "Edited measure();" &&
      liveSnapshot.range == expected.range)
      "symbol snapshot did not borrow the live modified overlay"
    let emptyRange := range 0 9 0 9
    let emptySnap ← snapshotRange live.toDocument emptyRange {}
      (some { coverage := "test", completion := .null, diagnostics := #[] })
    check (emptySnap.text.isEmpty && emptySnap.range == emptyRange && emptySnap.diagnostics.isEmpty)
      "empty slice snapshot did not preserve an empty range"
    let eofPos := (SourceIndex.ofString modified).endPosition
    let eofRange : Lsp.Range := ⟨eofPos, eofPos⟩
    let point : Lsp.Diagnostic := { range := eofRange, message := "eof" }
    let eofSnap ← snapshotRange live.toDocument eofRange {}
      (some { coverage := "test", completion := .null, diagnostics := #[point] })
    check (eofSnap.text.isEmpty && eofSnap.range == eofRange &&
      eofSnap.diagnostics.size == 1 && eofSnap.diagnostics[0]!.range == range 0 0 0 0)
      "EOF empty slice snapshot did not project a point diagnostic"
  finally
    live.close
  check ((← client.document? symbol.uri).isNone) "closed live overlay remained admitted"

def workspaceChecks (server : String) : EIO ClientError Unit :=
  IO.FS.withTempFile fun indexHandle indexFile => IO.FS.withTempFile fun targetHandle targetFile => do
    let symbolText := "/* 😀 */ MyType measure();\r\n"
    indexHandle.putStr symbolText
    indexHandle.flush
    targetHandle.putStr "struct MyType {};\nMyType measure();\nMyType measure(int);\n"
    targetHandle.flush
    let sourceUri := (System.Uri.pathToUri indexFile : String)
    let targetUri := (System.Uri.pathToUri targetFile : String)
    let indexedLocation : Lsp.Location := { uri := sourceUri, range := range 0 9 0 26 }
    let container := some "Container"
    let workspaceConfig (uri : String) (options : List (String × Json)) : ClientConfig := {
        command := "python3", args := #[server], root := "."
        initializationOptions := Json.mkObj <| [
          ("mode", toJson "workspace"), ("sourceUri", toJson uri), ("targetUri", toJson targetUri)] ++ options }
    workspaceFeatureChecks (workspaceConfig sourceUri []) sourceUri symbolText
    snapshotSymbolChecks (workspaceConfig sourceUri []) indexedLocation
    let rangeOnly := workspaceConfig sourceUri [
      ("tokenMode", "range"), ("expectedTokenRange", toJson indexedLocation.range)]
    Client.withSession rangeOnly fun client => do
      let (_, indexed) ← snapshotSymbol client "cpp" "measure" container
      let direct ← client.withDocument sourceUri "cpp" symbolText fun doc =>
        snapshotRange doc indexedLocation.range
      for snapshot in #[indexed, direct] do
        assertCheck (match snapshot.tokens with
          | .ok spans => spans.map (·.range) == #[range 0 0 0 6, range 0 7 0 14]
          | _ => false) "range-only server did not color the requested slice"
        assertCheck (snapshot.queries.size == 2 && snapshot.queries[0]?.any (fun query =>
          query.range == range 0 0 0 6 &&
          (match query.hover with | .ok (some hover) => hover.text.startsWith "MyType" | _ => false) &&
          (match query.definitions with
            | .ok targets => targets[0]?.any (·.uri == targetUri)
            | _ => false))) "range-only tokens did not drive successful hover and definition queries"
    IO.FS.withTempFile fun shortHandle shortFile => do
      let shortText := "/* 😀 */ MyType"
      shortHandle.putStr shortText
      shortHandle.flush
      let shortUri := (System.Uri.pathToUri shortFile : String)
      let oversized := { indexedLocation with uri := shortUri }
      Client.withSession (workspaceConfig shortUri [("tokenMode", "none")]) fun client => do
        let (symbol, snapshot) ← snapshotSymbol client "cpp" "measure" container
        assertCheck (symbol == oversized && snapshot.range == range 0 9 0 15 &&
          snapshot.text == "MyType") "symbol snapshot did not preserve the original match and clamp its slice"
        client.withDocument shortUri "cpp" shortText fun doc => do
          assertCheck (← failsWith (snapshotRange doc oversized.range)
            (fun error => error matches .invalidInput _)) "caller-supplied snapshot range was clamped"
    Client.withSession { workspaceConfig sourceUri [] with
        retainedNotificationMethods := #["test/status", "test/null-status", "missing/readiness"] } fun client => do
      assertCheck ((← client.latestNotification "test/status").any (fun params =>
        (params.getObjValAs? Bool "ready").toOption == some false))
        "notification sent during initialization was lost"
      let location ← client.lookupSymbol "measure" container
      assertCheck (location == indexedLocation) "lookup did not return the indexed location"
      assertCheck ((← client.lookupSymbols "measure" container) == #[indexedLocation])
        "exact workspace matches included a duplicate or another container"
      let secondLocation := { indexedLocation with range := range 0 10 0 26 }
      assertCheck ((← client.lookupSymbols "measure") == #[indexedLocation, secondLocation])
        "exact workspace matches omitted ambiguity or changed server order"
      assertCheck ((← client.lookupSymbols "missing").isEmpty)
        "exact workspace matches did not return an empty array for a missing symbol"
      assertCheck (← failsWith (client.lookupSymbol "missing")
        (fun error => error matches .invalidInput _)) "lookup accepted a missing symbol"
      assertCheck (← failsWith (client.lookupSymbol "measure")
        (fun error => error matches .invalidInput _)) "unqualified lookup accepted ambiguous addresses"
      assertCheck (← failsWith (client.lookupSymbol "" container)
        (fun error => error matches .invalidInput _)) "lookup accepted an empty symbol name"
      assertCheck (← failsWith (client.lookupSymbol "empty-container" (some ""))
        (fun error => error matches .invalidInput _)) "lookup accepted an empty supplied container"
      let literal ← client.lookupSymbol " literal::measure " (some " Parent::Container ")
      assertCheck (literal == indexedLocation) "lookup did not use the literal symbol name and container"
      assertCheck (← failsWith (client.lookupSymbol " literal::measure " (some "Parent::Container"))
        (fun error => error matches .invalidInput _)) "lookup accepted a different container spelling"
      let raw ← client.workspaceSymbols "raw-defer"
      assertCheck (raw.size == 1 && (raw[0]?).any (fun symbol =>
        symbol.name == "raw-deferred" && symbol.containerName?.isNone &&
          symbol.location.uri == sourceUri && symbol.location.range == range 0 0 0 5))
        "raw workspace search filtered or failed to resolve a fuzzy candidate"
      let deferred ← client.lookupSymbol "deferred" container
      assertCheck (deferred.uri == sourceUri && deferred.range == range 0 0 0 5)
        "lookup did not resolve the deferred exact match amid irrelevant candidates"
      assertCheck (← failsWith (client.lookupSymbol "deferred" (some "Other"))
        (fun error => error matches .protocol _)) "lookup hid a malformed resolution for a matching symbol"
      assertCheck (← failsWith (client.lookupSymbol "deferredMore" container)
        (fun error => error matches .server (-32097) _ _)) "lookup hid a server error for a matching symbol"
      for name in #["bad-name", "bad-container"] do
        assertCheck (← failsWith (client.lookupSymbol name container)
          (fun error => error matches .protocol _)) s!"lookup hid an invalid workspace symbol identity: {name}"
      for name in #["bad-uri", "bad-range"] do
        assertCheck (← failsWith (client.lookupSymbol name container)
          (fun error => error matches .protocol _)) s!"lookup hid an invalid workspace symbol location: {name}"
      for name in #["bad-deferred-kind", "bad-deferred-container", "bad-deferred-tags"] do
        assertCheck (← failsWith (client.lookupSymbols name) (fun error => error matches .protocol _))
          s!"exact lookup failed to reject a malformed deferred symbol before resolving it: {name}"
        assertCheck (← failsWith (client.workspaceSymbols name) (fun error => error matches .protocol _))
          s!"raw lookup failed to reject a malformed deferred symbol before resolving it: {name}"
      for name in #["change-name", "change-kind", "change-container", "change-uri", "reverse-range",
                    "reversed-location"] do
        assertCheck (← failsWith (client.lookupSymbols name) (fun error => error matches .protocol _))
          s!"exact lookup accepted an inconsistent workspace symbol: {name}"
        assertCheck (← failsWith (client.workspaceSymbols name) (fun error => error matches .protocol _))
          s!"raw lookup accepted an inconsistent workspace symbol: {name}"
      let completed ← client.workspaceSymbols "complete-container"
      assertCheck (completed.size == 1 && completed[0]?.any (·.containerName? == some "Other"))
        "resolution could not supply a previously absent container"
      assertCheck ((← client.lookupSymbols "complete-container" (some "Other")).isEmpty)
        "exact lookup matched a container that was absent before resolution"
      let remoteUri := sourceUri.replace "file:///" "file://authority/"
      assertCheck (← failsWith (snapshotLocation client "test-language" { indexedLocation with uri := remoteUri }
          { maxQueriesPerCodeBlock := 0 })
        (fun error => error matches .unsupported _)) "a remote authority could read a local path"
      let traffic ← client.request "test/workspace-traffic" .null
      assertCheck (traffic == Json.mkObj [("documentOpens", toJson 0), ("definitionRequests", toJson 0)])
        s!"workspace lookup sent document traffic: {traffic}"
      let tokensOnly : AnalysisOptions := { maxQueriesPerCodeBlock := 0 }
      let (symLoc, source) ← snapshotSymbol client "test-language" "measure" container tokensOnly
      let locSnap ← snapshotLocation client "test-language" indexedLocation tokensOnly
      assertCheck (symLoc == indexedLocation && toJson source == toJson locSnap)
        "symbol snapshot differed from the location snapshot at the indexed location"
      assertCheck (source.uri == indexedLocation.uri && source.range == indexedLocation.range &&
        source.languageId == "test-language" && source.text == "MyType measure();")
        "symbol snapshot did not preserve the indexed declaration"
      assertCheck (match source.tokens with
        | .ok spans => spans.any fun span => span.tokenType == "function" &&
            span.range == range 0 7 0 14 && span.modifiers == #["declaration"]
        | _ => false) "semantic coloring was lost"
      assertCheck ((← client.document? sourceUri).isNone) "reading the indexed source left its document open"
      let traffic ← client.request "test/workspace-traffic" .null
      assertCheck ((traffic.getObjValAs? Nat "definitionRequests").toOption == some 0)
        s!"reading source sent a definition request: {traffic}"
      client.withDocument sourceUri "test-language" symbolText fun document => do
        let scopedSnap ← snapshotRange document indexedLocation.range tokensOnly
        assertCheck (toJson scopedSnap == toJson locSnap)
          "the scoped snapshot lost the workspace range or semantic coloring"
        let #[definition] ← document.definitions indexedLocation.range.start
          | throw <| ClientError.invalidInput "explicit navigation lost the type definition target"
        assertCheck (definition.uri == targetUri && definition.range == range 0 0 0 17 &&
          definition.selectionRange == range 0 7 0 13 &&
          definition.originSelectionRange? == some (range 0 9 0 15)) "type definition link ranges were ignored"
        let typeSource ← snapshotLocation client "test-language" { uri := definition.uri, range := definition.range } tokensOnly
        assertCheck (typeSource.text == "struct MyType {};")
          "explicit navigation did not lead to the type declaration"
        let #[first, second] ← document.definitions ⟨0, 16⟩
          | throw <| ClientError.invalidInput "explicit navigation lost multiple definition targets"
        assertCheck (first.uri == targetUri && first.range == range 1 7 1 14 &&
          second.uri == targetUri && second.range == range 2 7 2 14)
          "explicit navigation changed the locations of the overloaded declarations"
      -- Workspace helpers must prefer an admitted overlay and borrow it.
      let overlayText := "/* 😀 */ MyType collect();\r\n"
      let overlay ← client.openDocument sourceUri "test-language" overlayText
      check (← failsWith (overlay.semanticTokens (sourceIndex? := some (SourceIndex.ofString symbolText)))
        (fun error => error matches .invalidInput _))
        "token decoding accepted the disk index for a different unsaved overlay"
      assertCheck ((← client.lookupSymbol "measure" container) == indexedLocation)
        "workspace lookup depended on the overlay contents"
      check (← failsWith (snapshotSymbol client "another-language" "measure" container tokensOnly)
        (fun error => error matches .invalidInput "cannot change a borrowed document language"))
        "source highlighting accepted an overlay with a different language"
      let (_, overlaid) ← snapshotSymbol client "test-language" "measure" container tokensOnly
      assertCheck (overlaid.text == "MyType collect();")
        "workspace helper ignored the open overlay"
      assertCheck ((← overlay.text) == overlayText) "workspace helper closed a borrowed document"
      let borrowed ← client.withDocument sourceUri "test-language" overlayText fun document => pure document.version
      assertCheck (borrowed == overlay.version) "identical overlay was reopened"
      let mismatch ← (client.withDocument sourceUri "test-language" "other" fun _ => pure ()).toBaseIO
      assertCheck (match mismatch with | .error (.invalidInput _) => true | _ => false)
        "scoped helper replaced a borrowed overlay"
      check (← failsWith (client.withDocument sourceUri "another-language" overlayText fun _ => pure ())
        (fun error => error matches .invalidInput "cannot change a borrowed document language"))
        "scoped helper accepted identical text with a different language"
      client.notify "test/hold-next-token" .null
      let highlighting ← EIO.asTask (snapshotSymbol client "test-language" "measure" container tokensOnly) .dedicated
      awaitNotification client "test/held-highlight"
      let edited ← overlay.change overlayText
      let stale ← IO.wait highlighting
      assertCheck (match stale with
        | .error (.documentCleanup uri version (.staleDocument _ expected actual?)
            (some (.staleDocument ..))) =>
          uri == sourceUri && version == overlay.version && expected == version && actual? == some edited.version
        | _ => false) "workspace highlighting failed to release the stale borrowed version"
      discard <| client.request "test/release-document" .null
      check (← failsWith (client.withDocument sourceUri "another-language" overlayText fun _ => pure ())
        (fun error => error matches .invalidInput "cannot change a borrowed document language"))
        "editing an overlay lost its admitted language"
      client.withDocument sourceUri "test-language" overlayText fun document =>
        assertCheck (document.version == edited.version) "scoped helper failed to borrow the edited version"
      edited.close
      client.withDocument sourceUri "test-language" overlayText fun _ => pure ()
      assertCheck ((← client.document? sourceUri).isNone) "owned scoped document was not closed"
      for edit in #[false, true] do
        for failAction in #[false, true] do
          let owner ← client.openDocument sourceUri "test-language" overlayText
          let updated ← IO.mkRef (none : Option OwnedDocument)
          let result ← (client.withDocument sourceUri "test-language" overlayText fun borrowed => do
            if edit then updated.set (some (← owner.change "changed overlay")) else owner.close
            assertCheck (← failsWith borrowed.text (fun error => error matches .staleDocument _ _ _))
              "the borrowed view survived a mutation by its owner"
            if failAction then throw (α := Unit) <| ClientError.invalidInput "borrowed action failed"
            ).toBaseIO
          let current? ← client.document? sourceUri
          assertCheck (match result with
            | .error (.documentCleanup uri version (.staleDocument _ expected actual?) original?) =>
              uri == sourceUri && version == owner.version && expected == version && actual? == current?.map (·.version) &&
              (if failAction then original? matches some (.invalidInput "borrowed action failed")
               else original?.isNone)
            | _ => false) "borrowed release lost version invalidation or the primary error"
          if edit then
            let some current := current? | throw <| ClientError.invalidInput "borrowed release closed owner's overlay"
            assertCheck ((← current.text) == "changed overlay") "borrowed release changed owner's overlay"
            let some edited ← updated.get | throw <| ClientError.invalidInput "missing edited owner handle"
            edited.close
          else assertCheck current?.isNone "borrowed release reopened a closed document"
      let owner ← client.openDocument sourceUri "test-language" overlayText
      let failedBorrow ← (client.withDocument sourceUri "test-language" overlayText fun _ =>
        throw (α := Unit) <| ClientError.invalidInput "borrowed action failed").toBaseIO
      assertCheck (failedBorrow matches .error (.invalidInput "borrowed action failed"))
        "successful borrowed release changed the primary error"
      assertCheck ((← owner.text) == overlayText) "borrowed release closed the owner's valid overlay"
      owner.close
      let clipped ← snapshotLocation client "test-language" { indexedLocation with range := range 0 10 0 17 } tokensOnly
      assertCheck (clipped.text == "yType m" &&
        match clipped.tokens with
        | .ok spans =>
          spans.any (fun span => span.range == range 0 0 0 5 && span.tokenType == "type") &&
          spans.any (fun span => span.range == range 0 6 0 7 && span.tokenType == "function")
        | _ => false)
        "clipping a snapshot lost text or semantic coloring at a source boundary"
      let multiline ← snapshotLocation client "test-language" { indexedLocation with range := range 0 0 1 0 } tokensOnly
      assertCheck (multiline.text == symbolText)
        "source slice lost Unicode or its CRLF terminator"
      let traffic ← client.request "test/workspace-traffic" .null
      assertCheck ((traffic.getObjValAs? Nat "definitionRequests").toOption == some 2)
        s!"workspace helpers sent additional definition requests: {traffic}"
      discard <| client.request "test/readiness" (Json.mkObj [])
      let matched ← client.waitForNotification "test/status" (fun params =>
        (params.getObjValAs? Bool "ready").toOption == some true) 1000
      assertCheck (matched.getObjValD "ready" == toJson true) "wait lost the matching status"
      let (notifications, dropped) ← client.notifications
      assertCheck (notifications.size == 512 && dropped > 0) "notification trace was not bounded"
      assertCheck (!(notifications.any fun message =>
        (message.getObjValAs? String "method").toOption == some "test/status"))
        "readiness regression did not evict the journal entry"
      assertCheck ((← client.latestNotification "test/null-status") == some Json.null)
        "null notification params were confused with an absent notification"
      discard <| client.request "test/not-ready" (Json.mkObj [])
      let busy ← (client.waitForNotification "test/status" (fun params =>
        (params.getObjValAs? Bool "ready").toOption == some true) 0).toBaseIO
      assertCheck (match busy with | .error (.deadline _) => true | _ => false)
        "an older ready notification hid a newer busy notification"
      let timedOut ← (client.waitForNotification "missing/readiness" (fun _ => true) 0).toBaseIO
      assertCheck (match timedOut with | .error (.deadline _) => true | _ => false)
        "readiness wait did not respect its deadline"
      let unconfigured ← (client.waitForNotification "unconfigured/status" (fun _ => true) 0).toBaseIO
      assertCheck (match unconfigured with | .error (.invalidInput _) => true | _ => false)
        "readiness wait accepted an unconfigured notification method"
      IO.println "Indexed workspace source, explicit definitions, and Unicode highlighting passed"
    snapshotInterruptionChecks (workspaceConfig sourceUri []) indexFile indexedLocation symbolText
    let uri := "untitled:workspace-symbol"
    let virtualLocation := { indexedLocation with uri }
    let tokensOnly : AnalysisOptions := { maxQueriesPerCodeBlock := 0 }
    for definitionProvider in #[Json.bool true, Json.bool false, Json.null] do
      Client.withSession (workspaceConfig uri [
          ("definitionProvider", definitionProvider), ("tokenMode", "none")]) fun client => do
        assertCheck ((← client.lookupSymbol "measure" container) == virtualLocation)
          s!"lookup could not return an unopened virtual symbol with definition provider {definitionProvider}"
        let readSource := snapshotSymbol client "test-language" "measure" container tokensOnly
        assertCheck (← failsWith readSource (fun error => error matches .unsupported _))
          "symbol snapshot accepted a non-file URI"
        let traffic ← client.request "test/workspace-traffic" .null
        assertCheck (traffic == Json.mkObj [("documentOpens", toJson 0), ("definitionRequests", toJson 0)])
          s!"an unopened virtual symbol sent document traffic: {traffic}"
        client.withDocument uri "test-language" symbolText fun document => do
          let source ← snapshotRange document virtualLocation.range tokensOnly
          assertCheck (source.uri == virtualLocation.uri && source.range == virtualLocation.range &&
            source.languageId == "test-language" && source.text == "MyType measure();" &&
            source.tokens matches .unsupported)
            "a temporary virtual snapshot failed to use its admitted text"
        let traffic ← client.request "test/workspace-traffic" .null
        assertCheck (traffic == Json.mkObj [("documentOpens", toJson 1), ("definitionRequests", toJson 0)])
          s!"reading a snapshot through its scoped view reopened the virtual document: {traffic}"
        let overlay ← client.openDocument uri "test-language" symbolText
        let (symLoc, source) ← readSource
        assertCheck (symLoc == virtualLocation && source.uri == virtualLocation.uri &&
          source.range == virtualLocation.range && source.text == "MyType measure();" &&
          source.tokens matches .unsupported)
          "symbol snapshot lost the plain text of the virtual overlay"
        assertCheck ((← overlay.text) == symbolText) "reading a virtual symbol closed its overlay"
        overlay.close
        let traffic ← client.request "test/workspace-traffic" .null
        assertCheck (traffic == Json.mkObj [("documentOpens", toJson 2), ("definitionRequests", toJson 0)])
          s!"reading a virtual symbol sent unexpected document traffic: {traffic}"
    for tokenMode in #["range", "full", "null", "none", "absent"] do
      Client.withSession (workspaceConfig sourceUri [("tokenMode", toJson tokenMode)]) fun client => do
        assertCheck ((← client.latestNotification "test/status").isNone)
          "retained state leaked into another session"
        let (_, source) ← snapshotSymbol client "test-language" "measure" container tokensOnly
        assertCheck (source.text == "MyType measure();")
          s!"{tokenMode}: source slice changed"
        let hasFunction := match source.tokens with
          | .ok spans => spans.any (·.tokenType == "function")
          | _ => false
        assertCheck (hasFunction == (tokenMode == "range" || tokenMode == "full"))
          s!"{tokenMode}: token result was mishandled"
        if tokenMode == "none" || tokenMode == "absent" then
          let wholeRange := range 0 0 1 0
          let plain ← snapshotLocation client "test-language" { indexedLocation with range := wholeRange } tokensOnly
          assertCheck (plain.text == symbolText && plain.tokens matches .unsupported)
            "unsupported tokens changed Unicode or CRLF in the exact snapshot"
          assertCheck (← failsWith (snapshotLocation client "test-language" {
            indexedLocation with range := range 0 100 0 99 } tokensOnly)
            (fun error => error matches .protocol _))
            "unsupported tokens hid a reversed source range"
          client.withDocument sourceUri "test-language" symbolText fun document => do
            assertCheck (← failsWith (document.semanticTokens (some wholeRange))
              (fun error => error matches .unsupported _)) "the direct token request lost its capability error"
        if tokenMode == "range" then
          client.withDocument sourceUri "test-language" symbolText fun document => do
            assertCheck (← failsWith document.semanticTokens (fun error => error matches .unsupported _))
              "range-only server received a full-document request"
    Client.withSession (workspaceConfig sourceUri [("tokenMode", "range"),
        ("expectedTokenRange", toJson (range 0 26 1 6))]) fun client => do
      let mixedText := symbolText.replace "\r\n" "\r" ++ "😀tail\n"
      let clientLocation := { indexedLocation with range := range 0 99 1 99 }
      let overlay ← client.openDocument sourceUri "test-language" mixedText
      try
        let snap ← snapshotLocation client "test-language" clientLocation tokensOnly
        assertCheck (snap.uri == clientLocation.uri && snap.range == range 0 26 1 6 &&
          snap.text == "\r😀tail")
          "clamping a server location changed the exact source slice or clamped range"
        for bad in #[range 0 4 0 26, range 0 0 3 0, range 0 100 0 99] do
          assertCheck (← failsWith (snapshotLocation client "test-language" { clientLocation with range := bad } tokensOnly)
            (fun error => error matches .protocol _)) "invalid server range reached the token request"
      finally overlay.close
    for failureMode in #["server-error", "disconnect", "protocol", "deadline"] do
      Client.withSession { workspaceConfig sourceUri [("tokenMode", toJson failureMode)] with
          timeoutMs := 1000 } fun client => do
        let result ← (snapshotSymbol client "test-language" "measure" container tokensOnly).toBaseIO
        let detail := match result with | .ok _ => "success" | .error error => toString error
        assertCheck (match failureMode, result with
          | "server-error", .ok (_, snap) =>
            snap.text == "MyType measure();" && (snap.tokens matches .failed _)
          | "disconnect", .error (.documentCleanup _ _ .disconnected (some .disconnected)) => true
          | "protocol", .error (.protocol _) => true
          | "deadline", .error (.deadline _) => true
          | _, _ => false) s!"symbol snapshot lost the {failureMode} token error: {detail}"
    IO.println "Virtual overlays, semantic token negotiation, and typed failures passed"

private def analysisBudgetChecks (client : Client) (profile : ContextProfile) (code reference : Request) :
    EIO ClientError Unit := do
  let text := String.intercalate " " (List.replicate 40 "sample")
  let many := { code with text, origins := #[⟨"authored", 0, 0⟩] }
  let second := { many with key := "second" }
  let budgets : Array (AnalysisOptions × Nat) := #[({ maxQueriesPerCodeBlock := 0 }, 0),
    ({ maxQueriesPerCodeBlock := 2 }, 2), ({}, 32), ({ maxQueriesPerCodeBlock := 40 }, 40)]
  for (options, budget) in budgets do
    let before ← client.request "test/analysis-state" .null
    let previous ← IO.ofExcept <| before.getObjValAs? (Array Json) "requests"
    let result ← analyzeWithClient client profile #[many, second, reference] options
    let columns := (Array.range budget).map (· * 7)
    for request in #[many, second] do
      let snapshot ← IO.ofExcept <| result.find request
      check (match snapshot.tokens with | .ok spans => spans.size == 40 | _ => false)
        "query budget changed the semantic coloring"
      check (snapshot.queries.map (·.range) == columns.map (fun start => range 0 start 0 (start + 6)))
        s!"query budget {budget} did not select the first eligible tokens in each block"
    let ref ← IO.ofExcept <| result.find reference
    check (ref.queries.size == 1) "code query budget suppressed an explicit reference"
    let after ← client.request "test/analysis-state" .null
    let requests ← IO.ofExcept <| after.getObjValAs? (Array Json) "requests"
    let positions : Array Lsp.Position := columns.map (fun column => ⟨0, column⟩) ++
      columns.map (fun column => ⟨1, column⟩) ++ #[⟨2, 6⟩]
    let expected := positions.flatMap fun position =>
      #[(toJson "textDocument/hover", toJson position), (toJson "textDocument/definition", toJson position)]
    let calls := (requests.extract previous.size requests.size).map fun request =>
      (request.getObjValD "method", request.getObjValD "position")
    check (calls == #[(toJson "textDocument/semanticTokens/full", .null)] ++ expected)
      s!"query budget {budget} sent unexpected feature requests"

private def analysisTokenTypeChecks (client : Client) (profile : ContextProfile) (code reference : Request) :
    EIO ClientError Unit := do
  let code := { code with text := "Item arg operation", origins := #[⟨"authored", 0, 0⟩] }
  let spans : Array SemanticSpan := #[
    { range := range 0 0 0 4, tokenType := "struct", modifiers := #[] },
    { range := range 0 5 0 8, tokenType := "typeParameter", modifiers := #[] },
    { range := range 0 9 0 18, tokenType := "operator", modifiers := #[] }]
  let profile := { profile with collectDiagnostics := fun _ _ => pure {
    coverage := "fixture tokens", diagnostics := #[], tokens? := some (.ok spans) } }
  let cases : Array (AnalysisOptions × Array Lsp.Range) := #[
    ({}, #[range 0 0 0 4, range 0 5 0 8]),
    ({ queryTokenTypes := #["operator"] }, #[range 0 9 0 18]),
    ({ queryTokenTypes := #[] }, #[])]
  for (options, ranges) in cases do
    let bundle ← analyzeWithClient client profile #[code, reference] options
    let body ← IO.ofExcept <| bundle.find code
    let ref ← IO.ofExcept <| bundle.find reference
    check (body.queries.map (·.range) == ranges) "analysis selected the wrong token types to query"
    check (match body.tokens with | .ok actual => toJson actual == toJson spans | _ => false)
      "query token types changed semantic coloring"
    check (ref.queries.size == 1) "query token types suppressed an explicit reference"

private def checkAnalysisOverlay (overlay : Document) (text : String) : EIO ClientError Unit := do
  check ((← overlay.text) == text) "analysis closed or changed the caller overlay"
  let params := Json.mkObj [("textDocument", Json.mkObj [("uri", toJson overlay.uri)])]
  check ((← overlay.request "test/document-text" params) == toJson text)
    "analysis closed or changed the caller overlay on the server"

private def createSymlink (target link : System.FilePath) : IO Unit := do
  let result ← IO.Process.output { cmd := "ln", args := #["-s", target.toString, link.toString] }
  check (result.exitCode == 0) s!"cannot create fixture symlink: {result.stderr}"

private def analysisAliasChecks (client : Client) (profile : ContextProfile) (code reference : Request) :
    EIO ClientError Unit := do
  let root := client.config.root
  createSymlink (root / "src/lib.rs") (root / "linked.rs")
  createSymlink (root / "src") (root / "linked-src")
  let pathPairs : Array (System.FilePath × System.FilePath) := #[
    ("src/lib.rs", "src/./lib.rs"), ("src/lib.rs", "src/../src/lib.rs"), ("src/lib.rs", "linked.rs"),
    ("src/virtual.rs", "linked-src/virtual.rs")]
  let overlayText := "def sample := 1\n\ncheck sample;\n"
  for (canonical, alias) in pathPairs do
    for (callerPath, profilePath) in #[(canonical, alias), (alias, canonical)] do
      let uri := System.Uri.pathToUri (root / callerPath)
      let profileUri := System.Uri.pathToUri (root / profilePath)
      check (uri != profileUri) "fixture paths did not produce distinct wire URIs"
      let overlay ← client.openDocument uri profile.languageId overlayText
      try
        let aliased := { profile with overlay := AnalysisOverlay.static profilePath, collectDiagnostics := fun document cancel? => do
          check (document.uri == overlay.uri && document.version == overlay.version)
            "analysis did not borrow the original document handle"
          profile.collectDiagnostics document cancel? }
        let before ← client.request "test/analysis-state" .null
        check (← failsWith (analyzeWithClient client aliased #[code])
          (fun error => error matches .invalidInput "cannot replace a borrowed document overlay"))
          "analysis accepted different text through an alias"
        check (← failsWith (analyzeWithClient client { aliased with languageId := "other" }
          #[code, reference])
          (fun error => error matches .invalidInput "cannot change a borrowed document language"))
          "analysis accepted a different language through an alias"
        check (← failsWith (client.openDocument profileUri profile.languageId overlayText)
          (fun error => error matches .invalidInput _)) "opening an alias duplicated the original overlay"
        check ((← client.request "test/analysis-state" .null) == before)
          "alias validation sent document traffic"
        let bundle ← analyzeWithClient client aliased #[code, reference]
        let snapshot ← IO.ofExcept <| bundle.find reference
        let canonicalUri := System.Uri.pathToUri (root / canonical)
        check (snapshot.queries[0]?.any (fun query => match query.definitions with
          | .ok targets => targets[0]?.any (·.uri == canonicalUri) && query.localTargets == #[code.key]
          | _ => false)) "analysis lost the canonical definition or its local link through an alias"
        let after ← client.request "test/analysis-state" .null
        let previous ← IO.ofExcept <| before.getObjValAs? (Array Json) "requests"
        let requests ← IO.ofExcept <| after.getObjValAs? (Array Json) "requests"
        let features := requests.extract previous.size requests.size
        check (features.size == 5 && features.all (fun request => request.getObjValD "uri" == toJson uri))
          "feature requests did not preserve the caller's wire URI"
        check (after.getObjValD "openUris" == toJson #[uri] &&
          after.getObjValD "documentEvents" == before.getObjValD "documentEvents")
          "analysis changed the server overlay lifecycle through an alias"
        checkAnalysisOverlay overlay overlayText
      finally
        overlay.close

private def documentIdentityChecks (client : Client) (uri alias : String) : EIO ClientError Unit := do
  let path := (uri.drop "file://".length).copy
  let distinctUris := #[s!"file://rosetta.invalid{path}", s!"{uri}?view=preview", s!"{uri}#fragment",
    s!"untitled:{path}"]
  client.withDocument uri "test" "local overlay" fun localDocument => do
    let documents ← distinctUris.mapM fun distinct => client.openDocument distinct "test" distinct
    let state ← client.request "test/analysis-state" .null
    check (state.getObjValD "openUris" == toJson (#[uri] ++ distinctUris))
      "distinct document URIs did not open independently"
    for document in documents do
      checkAnalysisOverlay document document.uri
      document.close
    checkAnalysisOverlay localDocument "local overlay"
  let start ← IO.Promise.new (α := Unit)
  let openWhenReady (path : String) : EIO ClientError OwnedDocument := do
    IO.wait start.result!
    client.openDocument path "test" "competing overlay"
  let first ← EIO.asTask (openWhenReady uri) .dedicated
  let second ← EIO.asTask (openWhenReady alias) .dedicated
  start.resolve ()
  let winner ← match ← IO.wait first, ← IO.wait second with
    | .ok document, .error (.invalidInput _) | .error (.invalidInput _), .ok document => pure document
    | _, _ => throw <| ClientError.invalidInput "competing alias opens did not admit exactly one document"
  let state ← client.request "test/analysis-state" .null
  check (state.getObjValD "openUris" == toJson #[winner.uri])
    "competing alias opens sent multiple documents to the server"
  checkAnalysisOverlay winner "competing overlay"
  winner.close

private def diagnosticRoutingChecks (client : Client) : EIO ClientError Unit := do
  let root := client.config.root / "diagnostic-routing"
  IO.FS.createDir root
  let other := root / "other"
  IO.FS.writeFile other "replacement"
  let replaceTarget := fun path => IO.FS.removeFile path *> createSymlink other path
  let publish := fun uri (version? : Option Int) (message : String) =>
    discard <| client.request "test/publish-diagnostics" (Json.mkObj [
      ("uri", toJson uri), ("version", toJson version?),
      ("diagnostics", toJson #[({ range := range 0 0 0 1, message } : Lsp.Diagnostic)])])
  let checkSnapshot := fun (document : Document) version? message => do
    let snapshot ← document.diagnostics
    check (snapshot.any fun evidence =>
      evidence.version? == version? && evidence.diagnostics.map (·.message) == #[message])
      s!"expected {message} for {document.uri}, got {toJson snapshot}"
  let file := root / "plain+file"
  let alias := root / "alias"
  let encoded := System.Uri.pathToUri file
  let literal := encoded.replace "%2B" "+"
  IO.FS.writeFile file "original"
  createSymlink file alias
  client.withDocument (System.Uri.pathToUri alias) "test" "first" fun first => do
    replaceTarget file
    client.withDocument encoded "test" "second" fun second => do
      check (encoded != literal && first.version != second.version) "expected distinct URI spellings and versions"
      publish literal (some second.version) "lexical version"
      checkSnapshot second (some second.version) "lexical version"
      publish literal (some first.version) "canonical version"
      checkSnapshot first (some first.version) "canonical version"
      checkSnapshot second (some second.version) "lexical version"
      publish encoded (some first.version) "stale exact URI"
      checkSnapshot first (some first.version) "canonical version"
      checkSnapshot second (some second.version) "lexical version"

  let file := root / "shared+path"
  let upper := System.Uri.pathToUri file
  let lower := upper.replace "%2B" "%2b"
  let literal := upper.replace "%2B" "+"
  check (upper != lower && upper != literal && lower != literal) "expected three spellings of the same path"
  IO.FS.writeFile file "original"
  client.withDocument upper "test" "first" fun first => do
    replaceTarget file
    client.withDocument literal "test" "second" fun second => do
      publish upper none "first exact URI"
      publish literal none "second exact URI"
      publish lower none "ambiguous URI"
      checkSnapshot first none "first exact URI"
      checkSnapshot second none "second exact URI"
    publish lower none "unique URI"
    checkSnapshot first none "unique URI"

private def danglingDocumentChecks (config : ClientConfig) : EIO ClientError Unit := do
  let root := config.root
  let target := root / "src/dangling-target.rs"
  let link := root / "dangling.rs"
  let directory := root / "src/missing-directory"
  let directoryLink := root / "dangling-directory"
  createSymlink target link
  createSymlink directory directoryLink
  Client.withSession { config with initializationOptions := Json.mkObj [("mode", "scope")] } fun client => do
    let traffic := client.request "test/workspace-traffic" .null
    let unresolved (uri : String) : EIO ClientError Unit := do
      let rejected := fun error : ClientError => match error with
        | .invalidInput message => message.startsWith "cannot resolve symbolic link in local document path"
        | _ => false
      check (← failsWith (client.openDocument uri "test" "different text") rejected)
        "a dangling symlink admitted a caller overlay"
      check (← failsWith (client.withDocument uri "test" "different text" fun _ => pure ()) rejected)
        "a dangling symlink admitted a scoped overlay"
      check ((← client.document? uri).isNone) "an unresolved alias found a document"
    let checkDiagnostics (document : Document) : EIO ClientError Unit := do
      let some snapshot ← document.diagnostics | throw <| ClientError.protocol "missing virtual file diagnostics"
      check (snapshot.version? == some document.version &&
        snapshot.diagnostics.map (·.message) == #["current canonical warning"])
        "the virtual file lost the current versioned diagnostics"
    let overlayText := "virtual overlay"
    for (path, alias) in #[(target, link), (directory / "child.rs", directoryLink / "child.rs")] do
      let uri := System.Uri.pathToUri path
      let aliasUri := System.Uri.pathToUri alias
      let before ← traffic
      unresolved aliasUri
      check ((← traffic) == before) "an unresolved alias sent didOpen before its virtual target"
      let owner ← client.openDocument uri "test" overlayText
      try
        let opened ← traffic
        unresolved aliasUri
        check ((← traffic) == opened) "an unresolved alias sent another didOpen for the open virtual target"
        checkAnalysisOverlay owner overlayText
        checkDiagnostics owner
      finally
        owner.close
    -- A wire URI admitted while its link resolved remains usable after the target disappears.
    IO.FS.writeFile target "on disk"
    let uri := System.Uri.pathToUri target
    let aliasUri := System.Uri.pathToUri link
    let impossibleChild := System.Uri.pathToUri (target / "child.rs")
    check (← failsWith (client.openDocument impossibleChild "test" overlayText)
      (fun error => error matches .io (.inappropriateType ..)))
      "a filesystem error was treated as a missing virtual suffix"
    check ((← client.document? impossibleChild).isNone) "an invalid path found a document"
    let owner ← client.openDocument aliasUri "test" overlayText
    try
      let opened ← traffic
      IO.FS.removeFile target
      for requestedUri in #[uri, aliasUri] do
        client.withDocument requestedUri "test" overlayText fun borrowed =>
          check (borrowed.uri == owner.uri && borrowed.version == owner.version)
            "the admitted symbolic link lost its existing overlay after target removal"
        check (← failsWith (client.withDocument requestedUri "test" "different text" fun _ => pure ())
          (fun error => error matches .invalidInput "cannot replace a borrowed document overlay"))
          "the admitted symbolic link accepted conflicting text after target removal"
      check ((← traffic) == opened) "borrowing an admitted link sent another didOpen after target removal"
      checkDiagnostics owner
    finally
      owner.close

private def preCancelledSemanticTokensChecks (profile : ContextProfile) (uri : String) :
    EIO ClientError Unit :=
  Client.withSession profile.client fun client => do
    let document ← client.openDocument uri profile.languageId "test"
    check (← failsWith document.semanticTokens (fun error => error matches .unsupported _))
      "fixture unexpectedly advertised semantic tokens"
    let cancel ← Std.CancellationToken.new
    cancel.cancel
    let isCancelled := fun error => error matches ClientError.cancelled "textDocument/semanticTokens"
    check (← failsWith (document.semanticTokens (cancel? := some cancel)) isCancelled)
      "pre-cancelled semantic tokens checked capability support"
    document.close
    check (← failsWith (document.semanticTokens (cancel? := some cancel)) isCancelled)
      "pre-cancelled semantic tokens checked a stale document"
    check (← failsWith document.semanticTokens (fun error => error matches .staleDocument ..))
      "fixture document remained open after close"
    let state ← client.request "test/analysis-state" .null
    check (state.getObjValD "requests" == .arr #[] &&
      (← client.request "test/cancellations" .null) == .arr #[])
      "pre-cancelled semantic tokens sent request or cancellation traffic"

private def lastAnalysisRequestId (state : Json) (method : String) : EIO ClientError Json := do
  let requests ← IO.ofExcept <| state.getObjValAs? (Array Json) "requests"
  let some request := requests.back? | throw <| ClientError.protocol s!"missing analysis request {method}"
  check (request.getObjValD "method" == toJson method) s!"unexpected analysis request before {method}"
  IO.ofExcept <| request.getObjVal? "id"

private def analysisInterruptionChecks (profile : ContextProfile) (code : Request) (ownerUri : String) :
    EIO ClientError Unit := do
  for (tokenMode, method) in #[("hold-tokens", "textDocument/semanticTokens/full"),
      ("hold-hover", "textDocument/hover"), ("hold-definition", "textDocument/definition")] do
    let held := { profile with
      client := { profile.client with
        initializationOptions := Json.mkObj [("mode", "analysis"), ("tokenMode", toJson tokenMode)] } }
    Client.withSession held.client fun client => do
      let overlayText := code.text ++ "\n"
      let overlay ← client.openDocument ownerUri profile.languageId overlayText
      let cancel ← Std.CancellationToken.new
      let task ← EIO.asTask (analyzeWithClient client held #[code] { cancel? := some cancel }) .dedicated
      awaitNotification client "test/analysis-held"
      let before ← client.request "test/analysis-state" .null
      let cancelledId ← lastAnalysisRequestId before method
      let profileUri := System.Uri.pathToUri (client.config.root / (← profile.overlay).document)
      client.withDocument profileUri profile.languageId overlayText fun document =>
        check (document.uri == ownerUri && document.version == overlay.version)
          "overlapping scopes did not borrow the same alias handle"
      check ((← client.request "test/analysis-state" .null) == before)
        "overlapping scopes changed the active server overlay"
      cancel.cancel
      check (match ← IO.wait task with | .error (.cancelled actual) => actual == method | _ => false)
        s!"analysis did not propagate cancellation to {method}"
      let after ← client.request "test/analysis-state" .null
      check (after.getObjValD "requests" == before.getObjValD "requests")
        "analysis sent more feature requests after cancellation"
      check ((← client.request "test/cancellations" .null) == .arr #[cancelledId])
        s!"server did not receive cancellation for the active {method} request"
      checkAnalysisOverlay overlay overlayText
      overlay.close
      let started ← IO.monoMsNow
      check (← failsWith (analyzeWithClient client held #[code] { requestTimeoutMs? := some 500 })
        (fun error => match error with | .deadline actual => actual == method | _ => false))
        s!"analysis deadline did not reach {method}"
      check ((← IO.monoMsNow) - started < 3000) s!"{method} used the session timeout instead of the override"
      let expired ← client.request "test/analysis-state" .null
      let expiredId ← lastAnalysisRequestId expired method
      check (expired.getObjValD "openUris" == toJson (#[] : Array String)) "analysis deadline leaked its document"
      check (expiredId != cancelledId && (← client.request "test/cancellations" .null) == .arr #[cancelledId, expiredId])
        s!"server did not receive cancellation after the {method} deadline"
  let delayed := { profile with
    client := { profile.client with
      initializationOptions := Json.mkObj [("mode", "analysis"), ("tokenMode", "delay-features")] } }
  let bundle ← analyze #[delayed] #[code] { requestTimeoutMs? := some 650 }
  check (bundle.requests[0]?.any (·.queries.size == 1)) "analysis applied the per-request deadlines to the entire run"

private def analysisDiagnosticInterruptionCheck (profile : ContextProfile) (code : Request) :
    EIO ClientError Unit := do
  let method := "textDocument/diagnostic"
  let options := profile.client.initializationOptions.mergeObj (Json.mkObj [("holdFirstDiagnostic", toJson true)])
  let profile := { profile with
    client := { profile.client with initializationOptions := options }
    collectDiagnostics := fun document cancel? => do
      let params := Json.mkObj [("textDocument", Json.mkObj [("uri", toJson document.uri)])]
      let result ← document.request method params (cancel? := cancel?)
      let diagnostics ← IO.ofExcept <| result.getObjValAs? (Array Lsp.Diagnostic) "items"
      return { coverage := "pull", diagnostics } }
  Client.withSession profile.client fun client => do
    let cancel ← Std.CancellationToken.new
    let task ← EIO.asTask (analyzeWithClient client profile #[code] { cancel? := some cancel }) .dedicated
    awaitNotification client "test/analysis-held"
    let before ← client.request "test/analysis-state" .null
    let cancelledId ← lastAnalysisRequestId before method
    cancel.cancel
    check (match ← IO.wait task with | .error (.cancelled actual) => actual == method | _ => false)
      "analysis did not propagate cancellation to the diagnostic request"
    let after ← client.request "test/analysis-state" .null
    check (after.getObjValD "requests" == before.getObjValD "requests" &&
      after.getObjValD "openUris" == .arr #[]) "cancelled diagnostics admitted feature work or leaked its document"
    check ((← client.request "test/cancellations" .null) == .arr #[cancelledId])
      "server did not receive cancellation for the diagnostic request"
    let retried ← analyzeWithClient client profile #[code]
    check (retried.contexts[0]?.any (·.diagnosticCoverage == "pull") &&
      retried.requests[0]?.any (·.queries.size == 1)) "the reused session did not complete analysis"
    let state ← client.request "test/analysis-state" .null
    check (state.getObjValD "pid" == before.getObjValD "pid" &&
      state.getObjValD "openUris" == .arr #[]) "retry restarted the session or leaked its document"

private def suppliedTokensChecks (client : Client) (profile : ContextProfile) (code reference : Request) :
    EIO ClientError Unit := do
  let withTokens := fun tokens? => { profile with
    collectDiagnostics := fun _ _ => pure { coverage := "profile tokens", diagnostics := #[], tokens? } }
  let tokenRequests := fun state : Json =>
    ((state.getObjValAs? (Array Json) "requests").toOption.getD #[]).filter
      (fun request => request.getObjValD "method" == toJson "textDocument/semanticTokens/full")
  let count := fun state => (tokenRequests state).size
  let token := fun range => ({ range, tokenType := "keyword", modifiers := #[] } : SemanticSpan)
  let spans := #[token (range 0 0 0 3), token (range 2 0 2 5), token (range 2 6 2 12)]
  let before := count (← client.request "test/analysis-state" .null)
  let bundle ← analyzeWithClient client (withTokens (some (.ok spans))) #[code, reference]
  let body ← IO.ofExcept (bundle.find code)
  let ref ← IO.ofExcept (bundle.find reference)
  check (match body.tokens, ref.tokens with
    | .ok #[body], .ok #[ref] =>
      body.range == range 0 0 0 3 && ref.range == range 0 0 0 6 &&
        body.tokenType == "keyword" && ref.tokenType == "keyword"
    | _, _ => false) "profile tokens were not projected or included generated text"
  let invalid := withTokens (some (.ok #[token (range 2 0 2 5), token (range 2 1 2 2)]))
  check (← failsWith (analyzeWithClient client invalid #[code, reference])
    (fun error => error matches .protocol "overlapping or unordered semantic tokens"))
    "analysis did not validate supplied spans before excluding generated text"
  let unsupported ← analyzeWithClient client (withTokens (some .unsupported)) #[code, reference]
  check (unsupported.requests.all (fun request => request.tokens matches .unsupported))
    "analysis ignored an explicit unsupported outcome"
  check (count (← client.request "test/analysis-state" .null) == before)
    "supplied token outcomes issued a standard semantic-token request"
  discard <| analyzeWithClient client (withTokens none) #[code, reference]
  check (count (← client.request "test/analysis-state" .null) == before + 1)
    "absent token outcome did not use the standard semantic-token request"

private def analysisChecks (server : String) : EIO ClientError Unit := do
  let server ← IO.FS.realPath server
  IO.FS.withTempDir fun temporary => do
    let root ← IO.FS.realPath temporary
    IO.FS.createDirAll (root / "src")
    let file := root / "src/lib.rs"
    IO.FS.writeFile file "on disk"
    let uri := (System.Uri.pathToUri file : String)
    let code : Request := {
      key := "body", context := "demo", kind := .code, text := "def sample := 1\n"
      origins := #[⟨"authored", 10, 2⟩, ⟨"authored", 11, 0⟩] }
    let reference : Request := {
      key := "ref", context := "demo", kind := .reference, text := "sample"
      origins := #[⟨"authored", 20, 5⟩] }
    let profile : ContextProfile := {
      key := "demo", languageId := "test"
      client := {
        command := "python3", args := #[server.toString], root
        initializationOptions := Json.mkObj [("mode", "analysis")] }
      overlay := AnalysisOverlay.static "src/lib.rs"
      referenceEnvelope := fun _ => ("check ", ";")
      provenance := Json.mkObj [("revision", "fixture")]
      collectDiagnostics := fun document _ => do
        check (document.uri == uri) "relative document was not resolved against the client root"
        return { coverage := "fixture", completion := toJson true, diagnostics := #[
          { range := range 0 4 0 10, message := "source warning" },
          { range := range 2 0 2 5, message := "generated warning" },
          { range := range 0 10 2 8, message := "mixed warning" },
          { range := range 2 8 2 12, message := "reference warning" }] } }
    let shifted := { code with origins := code.origins.map fun origin => { origin with line := origin.line + 1 } }
    check (← failsWith (analyze #[profile] #[code, shifted])
      (fun error => error matches .invalidInput "conflicting request identity: body"))
      "live analysis deduplicated conflicting authored locations"
    let bundle ← analyze #[profile] #[code, reference, code]
    check (bundle.requests.size == 2 && bundle.contexts.size == 1) "analysis did not deduplicate requests"
    let body ← IO.ofExcept <| bundle.find code
    let ref ← IO.ofExcept <| bundle.find reference
    check (match body.tokens with | .ok spans => spans.size == 2 | _ => false)
      "successful semantic token projection was lost"
    check (body.queries.size == 1 &&
      body.diagnostics.map (fun diagnostic => (diagnostic.message, diagnostic.range)) ==
        #[("source warning", range 0 4 0 10), ("mixed warning", range 0 10 1 0)])
      "source query or diagnostic projection failed"
    check (ref.diagnostics.map (fun diagnostic => (diagnostic.message, diagnostic.range)) ==
      #[("mixed warning", range 0 0 0 2), ("reference warning", range 0 2 0 6)])
      "diagnostics did not keep the reference range and order"
    check (match ref.tokens with | .ok spans => spans.map (·.range) == #[range 0 0 0 6] | _ => false)
      "semantic coloring included the generated reference prefix"
    check (ref.queries[0]?.any fun query => match query.hover with
      | .ok (some hover) => hover.text == "mock hover sample"
      | _ => false) "reference hover was lost"
    check (ref.queries[0]?.any (·.localTargets == #["body"])) "reference did not link to the authored definition"
    check (bundle.contexts[0]?.any (fun observation =>
      observation.generatedDiagnostics.map (·.message) == #["generated warning", "mixed warning"] &&
      observation.provenance == profile.provenance && observation.completion == toJson true))
      "generated diagnostic or context evidence was lost"
    let replay ← IO.ofExcept <| bundle.toJsonString >>= Bundle.parseJson
    check (toJson replay == toJson bundle) "successful analysis did not survive JSON replay"
    let withoutDiagnostics := { profile with
      collectDiagnostics := fun _ _ => pure { coverage := "none", diagnostics := #[] } }
    Client.withSession profile.client fun client => do
      let before ← client.request "test/analysis-state" .null
      let again ← analyzeWithClient client profile #[code, reference]
      check (toJson again == toJson bundle) "session analysis changed the snapshot"
      let absolute := { profile with overlay := AnalysisOverlay.static file, client := { profile.client with root := root / "src" / ".." } }
      let canonical ← analyzeWithClient client absolute #[code, reference]
      check (toJson canonical == toJson bundle) "canonical root or absolute document changed the snapshot"
      let rootLink := root / "root-link"
      createSymlink root rootLink
      let linked := { profile with client := { profile.client with root := rootLink } }
      let fromLinkedRoot ← analyzeWithClient client linked #[code, reference]
      check (toJson fromLinkedRoot == toJson bundle) "symlinked profile root changed the snapshot"
      let state ← client.request "test/analysis-state" .null
      check (state.getObjValD "pid" == before.getObjValD "pid" &&
        state.getObjValD "openUris" == toJson (#[] : Array String)) "analysis restarted the session or leaked its document"
      let overlayText := "def sample := 1\n\ncheck sample;\n"
      let overlay ← client.openDocument uri "test" overlayText
      discard <| analyzeWithClient client profile #[code, reference]
      checkAnalysisOverlay overlay overlayText
      let failing := { profile with collectDiagnostics := fun document _ => do
        check (document.version == overlay.version) "analysis changed the caller overlay version"
        throw <| ClientError.invalidInput "fixture diagnostics failed" }
      check (← failsWith (analyzeWithClient client failing #[code, reference])
        (fun error => error matches .invalidInput "fixture diagnostics failed"))
        "analysis lost the caller's diagnostic error"
      checkAnalysisOverlay overlay overlayText
      check (← failsWith (analyzeWithClient client { profile with languageId := "other" } #[code, reference])
        (fun error => error matches .invalidInput "cannot change a borrowed document language"))
        "analysis accepted a caller overlay with a different language"
      check (← failsWith (analyzeWithClient client profile #[code])
        (fun error => error matches .invalidInput "cannot replace a borrowed document overlay"))
        "analysis accepted a caller overlay with different text"
      checkAnalysisOverlay overlay overlayText
      overlay.close
      let beforeMismatch ← client.request "test/analysis-state" .null
      check (← failsWith (analyzeWithClient client { profile with client := { profile.client with timeoutMs := 1 } } #[code])
        (fun error => error matches .invalidInput _)) "analysis accepted a mismatched session configuration"
      let missingRoot := { profile with client := { profile.client with root := root / "missing" } }
      check (← failsWith (analyzeWithClient client missingRoot #[code])
        (fun error => error matches .invalidInput _)) "missing profile root did not produce invalid input"
      -- Replacing the original workspace path with a symlink to another directory must not match.
      IO.FS.withTempDir fun swapTmp => do
        let wsA := swapTmp / "ws-a"
        let wsMoved := swapTmp / "ws-a-moved"
        let wsB := swapTmp / "ws-b"
        IO.FS.createDirAll wsA
        IO.FS.createDirAll wsB
        let cfgA : ClientConfig := { profile.client with root := wsA }
        Client.withSession cfgA fun clientA => do
          IO.FS.rename wsA wsMoved
          let ln ← IO.Process.output { cmd := "ln", args := #["-s", wsB.toString, wsA.toString] }
          check (ln.exitCode == 0) "could not replace workspace A with symlink to B"
          let profileA := { profile with client := cfgA }
          let profileB := { profile with client := { cfgA with root := wsB } }
          for swapped in #[profileA, profileB] do
            check (← failsWith (analyzeWithClient clientA swapped #[code])
              (fun error => error matches .invalidInput "analysis profile does not match the initialized client configuration"))
              "analyzeWithClient accepted a different workspace after the original root path was re-symlinked"
      check (← failsWith (analyzeWithClient client profile #[{ code with context := "other" }])
        (fun error => error matches .invalidInput _)) "session analysis accepted a different context"
      check ((← client.request "test/analysis-state" .null) == beforeMismatch)
        "analysis sent document traffic before validating the session or context"
      suppliedTokensChecks client profile code reference
      analysisTokenTypeChecks client profile code reference
      analysisAliasChecks client withoutDiagnostics code reference
      documentIdentityChecks client uri (System.Uri.pathToUri (root / "src/./lib.rs"))
      diagnosticRoutingChecks client
      danglingDocumentChecks client.config
      analysisBudgetChecks client withoutDiagnostics code reference
      let cancel ← Std.CancellationToken.new
      let cancelling := { withoutDiagnostics with collectDiagnostics := fun _ cancel? => do
        if let some token := cancel? then token.cancel
        return { coverage := "cancel", diagnostics := #[] } }
      let previous ← client.request "test/analysis-state" .null
      check (← failsWith (analyzeWithClient client cancelling #[code] { cancel? := some cancel })
        (fun error => error matches .cancelled "analysis")) "analysis ignored cancellation after the profile callback"
      let current ← client.request "test/analysis-state" .null
      check (current.getObjValD "requests" == previous.getObjValD "requests" &&
        current.getObjValD "openUris" == toJson (#[] : Array String))
        "cancelled callback admitted feature work or leaked its document"
      check ((← client.request "test/cancellations" .null) == .arr #[])
        "cancelling between feature requests sent a cancellation to the server"
    let noTokens := { profile with
      client := { profile.client with
        initializationOptions := Json.mkObj [("mode", "analysis"), ("tokenMode", "none")] } }
    let uncolored ← analyze #[noTokens] #[code, reference]
    check (uncolored.requests[0]?.any (fun snapshot => snapshot.queries.isEmpty &&
        (snapshot.tokens matches .unsupported)) &&
      uncolored.requests[1]?.any (·.queries[0]?.any (·.localTargets == #["body"])))
      "unsupported coloring suppressed an explicit reference"
    preCancelledSemanticTokensChecks noTokens uri
    let unavailable := { profile with client := { profile.client with command := "/missing-server" } }
    let cancel ← Std.CancellationToken.new
    cancel.cancel
    check (← failsWith (analyze #[unavailable] #[code] { cancel? := some cancel })
      (fun error => error matches .cancelled "analysis")) "pre-cancelled analysis started a server"
    let invalidOffset := { unavailable with referenceQueryOffset := fun _ => 1 }
    check (← failsWith (analyze #[invalidOffset] #[{ reference with text := "😀sample" }])
      (fun error => error matches .invalidInput _)) "analysis started a server for a split UTF-8 offset"
    let later := { profile with key := "later" }
    let laterReference := { reference with context := later.key }
    check (← failsWith (analyze #[unavailable] #[code, laterReference])
      (fun error => error matches .invalidInput "expected one profile for context later"))
      "analysis started a server before checking later context membership"
    check (← failsWith (analyze #[unavailable, later, later] #[code, laterReference])
      (fun error => error matches .invalidInput "expected one profile for context later"))
      "analysis started a server before checking later context uniqueness"
    check (← failsWith (analyze #[unavailable, later] #[code, { laterReference with origins := #[] }])
      (fun error => error matches .invalidInput "invalid authored line map: ref"))
      "analysis started a server before checking later authored origins"
    let later := { later with referenceQueryOffset := fun _ => 1 }
    check (← failsWith (analyze #[unavailable, later] #[code, { laterReference with text := "😀sample" }])
      (fun error => error matches .invalidInput "reference query offset is inside a UTF-8 character"))
      "analysis started a server before checking later reference offsets"
    -- A CRLF may span the boundary between generated and authored text.
    for (wrapper, input, offset) in #[("", "x\r\ny", 2), ("\r", "\ny", 0)] do
      let profile := { later with referenceEnvelope := fun _ => (wrapper, ""), referenceQueryOffset := fun _ => offset }
      let reference := { laterReference with text := input, origins := #[⟨"doc", 0, 0⟩, ⟨"doc", 1, 0⟩] }
      check (← failsWith (analyze #[unavailable, profile] #[code, reference])
        (fun error => error matches .invalidInput _))
        "analysis started a server for a query position inside a CRLF"
    analysisInterruptionChecks withoutDiagnostics code (System.Uri.pathToUri (root / "src/./lib.rs"))
    analysisDiagnosticInterruptionCheck profile code
    check ((← IO.FS.readFile file) == "on disk") "analysis changed the project file"
  IO.println "Analysis projection, replay, root paths, budgets, cancellation and session reuse passed"

private def isabelleDecorationChecks (server : String) : EIO ClientError Unit := do
  let server ← IO.FS.realPath server
  IO.FS.withTempDir fun temporary => do
    let root := temporary / "root+dir"
    IO.FS.createDir root
    let profile ← Rosetta.ProverProfiles.isabelleProfile "isabelle" {
      executable := "isabelle", root, readinessTimeoutMs := 1000 }
    let profile := { profile with client := { profile.client with
      command := "python3", args := #[server.toString]
      initializationOptions := Json.mkObj [("mode", "isabelle")] } }
    Client.withSession profile.client fun client => do
      let code : Request := {
        context := profile.key, key := "body", text := "typedecl ready"
        origins := #[⟨"authored-isabelle", 0, 0⟩], kind := .code }
      let run := fun (request : Request) =>
        analyzeWithClient client profile #[request] { maxQueriesPerCodeBlock := 0 }
      let bundle ← run code
      let snapshot ← IO.ofExcept (bundle.find code)
      check (match snapshot.tokens with
        | .ok #[span] => span.tokenType == "keyword" && span.range == range 0 0 0 8
        | _ => false) "Isabelle readiness lost decoration deltas or kept a replaced class"
      check (snapshot.diagnostics.map (·.message) == #["plus diagnostic"] &&
        snapshot.diagnostics.all (·.range == range 0 0 0 8))
        "unversioned diagnostic lost the plus URI or accepted an unrelated resource"
      for name in #["no_marker", "running"] do
        check (← failsWith (run { code with text := "typedecl " ++ name })
          (fun error => error matches .deadline "PIDE/decoration"))
          s!"Isabelle readiness accepted an incomplete overlay in the {name} case"
      let before ← client.request "test/isabelle-opens" .null
      check (before == toJson (3 : Nat)) "expected three Isabelle didOpen notifications"
      check (← failsWith (run { code with text := "typedecl rejected\r" })
        (fun error => match error with
          | .invalidInput message => message.contains "bare CR"
          | _ => false)) "bare CR did not report invalid Isabelle source"
      check ((← client.request "test/isabelle-opens" .null) == before)
        "bare CR sent an Isabelle didOpen notification"
  IO.println "Isabelle decoration readiness, plus URI diagnostics and bare CR rejection passed"

private def isabelleSessionRunnerChecks : EIO ClientError Unit :=
  open Rosetta.ProverProfiles in do
  IO.FS.withTempDir fun dir => do
    let fakeExe := dir / "never-launched-isabelle"
    -- 1. Context validation
    check (({ context := "  " } : IsabelleSessionConfig).validateContexts matches .error _)
      "empty fact context accepted"
    check (({ context := "isabelle", termContext? := some " " } : IsabelleSessionConfig).validateContexts matches .error _)
      "empty term context accepted"
    check (({ context := "isabelle", termContext? := some "isabelle" } : IsabelleSessionConfig).validateContexts matches .error _)
      "duplicate fact/term context accepted"
    check (({ context := " isabelle ", termContext? := some " isabelle-terms " } : IsabelleSessionConfig).validateContexts matches
        .ok ("isabelle", some "isabelle-terms"))
      "valid trimmed contexts rejected"
    check (({ context := "isabelle", termContext? := none } : IsabelleSessionConfig).validateContexts matches
        .ok ("isabelle", none))
      "fact-only context rejected"
    -- 2. Executable and root validation
    check (← failsWith (({ executable? := some "  ", root? := some dir } : IsabelleSessionConfig).resolveExecutable)
      (fun error => error matches .invalidInput _))
      "empty executable accepted"
    let spacedExe := System.FilePath.mk "/tmp/isabelle "
    check ((← ({ executable? := some spacedExe, root? := some dir } : IsabelleSessionConfig).resolveExecutable) == spacedExe)
      "resolveExecutable trimmed a non-blank executable path"
    check (← failsWith (({ executable? := some fakeExe, root? := some dir, logic := "  " } : IsabelleSessionConfig).toProverConfig)
      (fun error => error matches .invalidInput _))
      "empty logic accepted"
    check (← failsWith (({ executable? := some fakeExe, root? := some (dir / "missing") } : IsabelleSessionConfig).toProverConfig)
      (fun error => error matches .invalidInput _))
      "missing root accepted"
    let notDir := dir / "plain.txt"
    IO.FS.writeFile notDir "file"
    check (← failsWith (({ executable? := some fakeExe, root? := some notDir } : IsabelleSessionConfig).toProverConfig)
      (fun error => error matches .invalidInput _))
      "file-as-root accepted"
    let profiles ← ({ executable? := some fakeExe, root? := some dir } : IsabelleSessionConfig).toProfiles
    check (match profiles.toList with
        | [p0, p1] => p0.key == "isabelle" && p1.key == "isabelle-terms" && p0.client == p1.client
        | _ => false)
      "toProfiles did not produce two profiles sharing one ClientConfig"
    let singleProfile ← ({ executable? := some fakeExe, root? := some dir, termContext? := none } : IsabelleSessionConfig).toProfiles
    check (match singleProfile.toList with
        | [p0] => p0.key == "isabelle"
        | _ => false)
      "fact-only toProfiles did not produce one profile"
    -- 3. Pre-flight checks before launching any server
    let cfg : IsabelleSessionConfig := { executable? := some fakeExe, root? := some dir }
    let cancelled ← Std.CancellationToken.new
    cancelled.cancel
    check (← failsWith (analyzeIsabelleRequests #[] cfg { cancel? := some cancelled })
      (fun error => error matches .cancelled "analysis"))
      "pre-cancelled analyzeIsabelleRequests took empty fast path"
    let emptyBundle ← analyzeIsabelleRequests #[] cfg
    check (emptyBundle.requests.isEmpty && emptyBundle.contexts.isEmpty)
      "empty analyzeIsabelleRequests did not return empty bundle"
    let req (ctx key : String) (kind : RequestKind) (text : String) : Request := {
      context := ctx, key, kind, text, origins := #[⟨"authored-isabelle", 0, 0⟩] }
    check (← failsWith (analyzeIsabelleRequests #[req "rust" "r1" .code "fn f() {}"] cfg)
      (fun error => match error with
        | .invalidInput msg => msg.contains "unexpected Rosetta context 'rust'"
        | _ => false))
      "unexpected context was not rejected before startup"
    check (← failsWith (analyzeIsabelleRequests #[
        req "isabelle" "dup" .code "typedecl a",
        req "isabelle-terms" "dup" .reference "True"] cfg)
      (fun error => match error with
        | .invalidInput msg => msg.contains "conflicting request identity: dup"
        | _ => false))
      "cross-context key collision was not rejected before startup"
    check (← failsWith (analyzeIsabelleRequests #[req "isabelle" "empty-ref" .reference ""] cfg)
      (fun error => match error with
        | .invalidInput msg => msg.contains "reference query offset is outside its text"
        | _ => false))
      "empty reference query offset was not rejected before startup"
    check (← failsWith (analyzeIsabelleRequests #[req "isabelle" "cr" .code "typedecl a\r"] cfg)
      (fun error => match error with
        | .invalidInput msg => msg.contains "bare CR"
        | _ => false))
      "bare CR Isabelle source was not rejected before startup"
    -- 4. Single-session execution across both fact and term contexts (1 process launch)
    let launchesFile := dir / "launches.txt"
    let stubExe := dir / "stub-isabelle"
    IO.FS.writeFile stubExe <|
      "#!/usr/bin/env python3\n" ++
      "import json, os, re, sys\n" ++
      "assert sys.argv[1:2] == ['vscode_server'], f'unexpected argv: {sys.argv}'\n" ++
      "with open(os.environ['ROSETTA_LAUNCHES'], 'a') as f: f.write('1\\n')\n" ++
      "DECORATION_CLASSES = [\n" ++
      "    'text_main', 'text_keyword1', 'text_keyword2', 'text_keyword3', 'text_quasi_keyword',\n" ++
      "    'text_improper', 'text_operator', 'text_tfree', 'text_tvar', 'text_free', 'text_skolem',\n" ++
      "    'text_bound', 'text_var', 'text_inner_numeral', 'text_inner_quoted', 'text_inner_cartouche',\n" ++
      "    'text_comment1', 'text_comment2', 'text_comment3', 'text_dynamic', 'text_class_parameter',\n" ++
      "    'text_antiquote', 'text_raw_text', 'text_plain_text']\n" ++
      "IDLE_CLASSES = [\n" ++
      "    'background_unprocessed1', 'background_running1', 'background_canceled',\n" ++
      "    'text_overview_unprocessed', 'text_overview_running']\n" ++
      "def read_msg():\n" ++
      "    headers = {}\n" ++
      "    while True:\n" ++
      "        line = sys.stdin.buffer.readline()\n" ++
      "        if not line: return None\n" ++
      "        if line in (b'\\r\\n', b'\\n'): break\n" ++
      "        k, v = line.decode().split(':', 1)\n" ++
      "        headers[k.strip().lower()] = v.strip()\n" ++
      "    return json.loads(sys.stdin.buffer.read(int(headers['content-length'])).decode())\n" ++
      "def send(msg):\n" ++
      "    data = json.dumps({'jsonrpc': '2.0', **msg}).encode()\n" ++
      "    sys.stdout.buffer.write(f'Content-Length: {len(data)}\\r\\n\\r\\n'.encode() + data)\n" ++
      "    sys.stdout.buffer.flush()\n" ++
      "while True:\n" ++
      "    msg = read_msg()\n" ++
      "    if msg is None: break\n" ++
      "    m = msg.get('method')\n" ++
      "    if m == 'initialize':\n" ++
      "        send({'id': msg['id'], 'result': {'capabilities': {'textDocumentSync': 1, 'hoverProvider': True}}})\n" ++
      "    elif m == 'textDocument/didOpen':\n" ++
      "        doc = msg['params']['textDocument']\n" ++
      "        lines = doc['text'].splitlines()\n" ++
      "        marker = re.fullmatch(r'term \"([a-z0-9_]+) :: prop\"', lines[-2]) if len(lines) >= 2 else None\n" ++
      "        kw_spans = [{'range': [1, 0, 1, 5]}] if len(lines) > 1 and lines[1].startswith('lemma') else []\n" ++
      "        if marker is not None:\n" ++
      "            span = [len(lines) - 2, marker.start(1), len(lines) - 2, marker.end(1)]\n" ++
      "            entries = [{'type': c, 'content': ([{'range': span}] if c == 'text_free' else (kw_spans if c == 'text_keyword1' else []))} for c in DECORATION_CLASSES]\n" ++
      "        else:\n" ++
      "            entries = [{'type': c, 'content': (kw_spans if c == 'text_keyword1' else [])} for c in DECORATION_CLASSES]\n" ++
      "        entries += [{'type': c, 'content': []} for c in IDLE_CLASSES]\n" ++
      "        send({'method': 'PIDE/decoration', 'params': {'uri': doc['uri'], 'entries': entries}})\n" ++
      "    elif m == 'textDocument/hover':\n" ++
      "        send({'id': msg['id'], 'result': {'contents': {'kind': 'plaintext', 'value': 'ok'}}})\n" ++
      "    elif m == 'shutdown':\n" ++
      "        send({'id': msg['id'], 'result': None})\n" ++
      "    elif m == 'exit':\n" ++
      "        break\n"
    let chmod ← IO.Process.output { cmd := "chmod", args := #["+x", stubExe.toString] }
    check (chmod.exitCode == 0) "could not mark stub Isabelle executable"
    let stubCfg : IsabelleSessionConfig := {
      executable? := some stubExe, root? := some dir, readinessTimeoutMs := 2000
      env := #[("ROSETTA_LAUNCHES", some launchesFile.toString)] }
    -- Mismatched ClientConfigs in analyzeSharedSession fail before starting any server.
    let incompatibleProfiles ← ({ executable? := some fakeExe, root? := some dir } : IsabelleSessionConfig).toProfiles
    let [pA, pB] := incompatibleProfiles.toList
      | throw (.invalidInput "expected two profiles")
    let pB' := { pB with client := { pB.client with timeoutMs := pB.client.timeoutMs + 1 } }
    check (← failsWith (analyzeSharedSession #[pA, pB'] #[
        req "isabelle" "fact-code" .code "typedecl ready",
        req "isabelle-terms" "term-ref" .reference "True"])
      (fun error => match error with
        | .invalidInput msg => msg.contains "incompatible client configurations"
        | _ => false))
      "analyzeSharedSession did not reject incompatible client configurations before launch"
    let sampleThy := dir / "Sample.thy"
    IO.FS.writeFile sampleThy
      "theory Sample imports Main begin\nlemma add_0: True by simp\nterm \"sample_complete :: prop\"\nend\n"
    let crlfThy := dir / "Crlf.thy"
    IO.FS.writeFile crlfThy "theory Crlf imports Main begin\r\nlemma ok: True by simp\r\nend\r\n"
    let bareCrThy := dir / "BareCR.thy"
    IO.FS.writeFile bareCrThy "theory BareCR imports Main begin\rlemma bad: True by simp\nend\n"
    let thyExcerpt : SourceExcerptRequest := {
      key := "ex-sample-thy", context := "isabelle"
      target := .file "Sample.thy" (some (range 1 0 1 25)) }
    let crlfExcerpt : SourceExcerptRequest := {
      key := "ex-crlf-thy", context := "isabelle"
      target := .file "Crlf.thy" (some (range 1 0 1 22)) }
    let factCode := req "isabelle" "fact-code" .code "typedecl ready"
    let bundle ← analyzeIsabelleRequests #[
      factCode,
      factCode,
      req "isabelle" "fact-ref" .reference "HOL.refl",
      req "isabelle-terms" "term-ref" .reference "True"] stubCfg { maxQueriesPerCodeBlock := 0 }
      (excerpts := #[thyExcerpt, crlfExcerpt])
    check (bundle.contexts.map (·.key) == #["isabelle", "isabelle-terms"] &&
        bundle.requests.map (·.key) == #["fact-code", "fact-ref", "term-ref"])
      "single-session Isabelle runner did not deduplicate and merge both contexts in order"
    let thySnap ← EIO.ofExcept <| (bundle.findExcerpt thyExcerpt).mapError ClientError.invalidInput
    check (thySnap.snapshot.text == "lemma add_0: True by simp" &&
        (thySnap.snapshot.tokens matches .unsupported))
      s!"Isabelle source theory excerpt without trailer did not report unsupported tokens: {(toJson thySnap).compress}"
    let crlfSnap ← EIO.ofExcept <| (bundle.findExcerpt crlfExcerpt).mapError ClientError.invalidInput
    check (crlfSnap.snapshot.text == "lemma ok: True by simp" &&
        (crlfSnap.snapshot.tokens matches .unsupported))
      s!"Isabelle CRLF source theory excerpt mismatch: {(toJson crlfSnap).compress}"
    let launchCount := (← IO.FS.readFile launchesFile).splitOn "\n" |>.filter (!·.isEmpty) |>.length
    check (launchCount == 1) s!"expected 1 Isabelle server launch for both contexts, got {launchCount}"
    -- Existing-theory capture must reject bare CR (including on borrowed overlays) and never
    -- inherit stale version-1 decorations across edits to the same URI.
    let stubProfiles ← stubCfg.toProfiles
    let some factProfile := stubProfiles[0]? | throw (.invalidInput "missing Isabelle fact profile")
    Client.withSession factProfile.client fun client => do
      let bareCrExcerpt : SourceExcerptRequest := {
        key := "ex-bare-cr", context := "isabelle"
        target := .file "BareCR.thy" (some (range 0 0 0 10)) }
      check (← failsWith (analyzeWithClient client factProfile #[] { maxQueriesPerCodeBlock := 0 } #[bareCrExcerpt])
        (fun err => match err with | .invalidInput msg => msg.contains "bare CR" | _ => false))
        "Isabelle existing-theory excerpt did not reject bare CR on disk"
      let sampleUri := (System.Uri.pathToUri (← IO.FS.realPath sampleThy) : String)
      let ownedRef ← IO.mkRef (← client.openDocument sampleUri "isabelle"
        "theory Sample imports Main begin\nlemma add_0: True by simp\nterm \"sample_complete :: prop\"\nend\n")
      try
        let v1Ev ← factProfile.collectDiagnostics (← ownedRef.get).toDocument none
        check (v1Ev.completion.getObjValD "complete" == toJson false &&
            (v1Ev.tokens? matches some .unsupported))
          "Isabelle existing-theory collectDiagnostics mistook matching trailer text for a fresh scratch overlay"
        -- Edit to a comment while keeping the matching trailer text, without the peer sending new decorations:
        -- v2 must still take the incomplete/.unsupported path and never inherit v1's keyword token.
        ownedRef.set (← (← ownedRef.get).change
          "theory Sample imports Main begin\n(* comment, not a lemma *)\nterm \"sample_complete :: prop\"\nend\n")
        let commentExcerpt : SourceExcerptRequest := {
          key := "ex-sample-v2", context := "isabelle"
          target := .file "Sample.thy" (some (range 1 0 1 26)) }
        let v2Bundle ← analyzeWithClient client factProfile #[] { maxQueriesPerCodeBlock := 0 } #[commentExcerpt]
        let v2Snap ← EIO.ofExcept <| (v2Bundle.findExcerpt commentExcerpt).mapError ClientError.invalidInput
        check (v2Snap.snapshot.text == "(* comment, not a lemma *)" &&
            (v2Snap.snapshot.tokens matches .unsupported))
          s!"edited Isabelle theory inherited stale tokens from v1: {(toJson v2Snap).compress}"
        -- Borrowed overlay with bare CR must also be rejected.
        ownedRef.set (← (← ownedRef.get).change "theory Sample imports Main begin\rlemma bad: True by simp\nend\n")
        check (← failsWith (analyzeWithClient client factProfile #[] { maxQueriesPerCodeBlock := 0 } #[thyExcerpt])
          (fun err => match err with | .invalidInput msg => msg.contains "bare CR" | _ => false))
          "Isabelle borrowed overlay with bare CR was not rejected"
      finally
        (← ownedRef.get).close
      -- Close-before-collection + reopen of an allocated scratch URI must NOT consume v1's marker/tokens.
      let ov ← factProfile.overlay
      let ovUri := (System.Uri.pathToUri ov.document : String)
      let firstOpen ← client.openDocument ovUri "isabelle"
        (ov.preamble ++ "lemma add_0: True by simp\n" ++ ov.postamble)
      check (← firstOpen.toDocument.isInitialVersion) "first open should report isInitialVersion = true"
      -- Wait for the peer's PIDE/decoration notification to land before closing without collecting.
      let waitDeadline := (← IO.monoMsNow) + 2000
      repeat
        let (notifs, _) ← client.notifications
        if notifs.any (fun n => n.getObjValD "method" == toJson "PIDE/decoration" &&
            (n.getObjValD "params").getObjValD "uri" == toJson ovUri) then break
        check ((← IO.monoMsNow) < waitDeadline) "stub did not publish v1 scratch decorations"
        IO.sleep 10
      firstOpen.close
      -- Even if a symlink is created at the scratch path (changing its canonical filesystem target)
      -- and the URI is reopened via an equivalent local URI spelling, isInitialVersion must be false.
      let symTarget := dir / "sym-target.thy"
      IO.FS.writeFile symTarget "theory SymTarget imports Main begin\nend\n"
      let lnScratch ← IO.Process.output { cmd := "ln", args := #["-s", symTarget.toString, ov.document.toString] }
      check (lnScratch.exitCode == 0) "failed to create symlink at scratch path"
      let shortOvUri := "file:" ++ (ovUri.drop "file://".length).toString
      let reopened ← client.openDocument shortOvUri "isabelle"
        (ov.preamble ++ "(* comment, not a lemma *)\n" ++ ov.postamble)
      try
        check (!(← reopened.toDocument.isInitialVersion))
          "reopened URI after symlink swap should report isInitialVersion = false"
        let ovCollector := ov.collectDiagnostics?.getD factProfile.collectDiagnostics
        let reopenedEv ← ovCollector reopened.toDocument none
        check (reopenedEv.completion.getObjValD "complete" == toJson false &&
            (reopenedEv.tokens? matches some .unsupported))
          s!"reopened scratch URI consumed previous document's marker/tokens: {reopenedEv.completion.compress}"
      finally
        reopened.close
  IO.println "IsabelleSessionConfig and single-session analyzeIsabelleRequests passed"

private def leanProfileChecks : EIO ClientError Unit :=
  open Rosetta.ProverProfiles in do
  IO.FS.withTempDir fun temporary => do
    let dir ← IO.FS.realPath temporary
    let req (key : String) (kind : RequestKind) (text : String) : Request := {
      key, context := "lean", kind, text
      origins := (text.splitOn "\n").toArray.mapIdx fun line _ => ⟨"authored:///lean-test", line, 0⟩ }
    -- 1. Client config & profile validation without launching any server.
    let baseClient : ClientConfig := {
      command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
    let configured ← leanClientConfig { baseClient with
      initializationOptions := Json.mkObj [("hasWidgets", toJson true), ("custom", toJson 7)]
      retainedNotificationMethods := #["$/lean/fileProgress"] }
    check (configured.initializationOptions.getObjValD "hasWidgets" == toJson false &&
        configured.initializationOptions.getObjValD "custom" == toJson 7)
      "leanClientConfig did not force hasWidgets=false while preserving other options"
    check (configured.retainedNotificationMethods == #["$/lean/fileProgress"])
      "leanClientConfig duplicated $/lean/fileProgress in retainedNotificationMethods"
    check (← failsWith (leanClientConfig { baseClient with initializationOptions := toJson "bad" })
      (fun error => error matches .invalidInput _))
      "leanClientConfig accepted non-object initializationOptions"
    for badPreamble in #["open Nat\r", "open Nat\r\r\n"] do
      check (← failsWith (leanProfile "lean" { client := baseClient, preamble := badPreamble })
        (fun error => match error with
          | .invalidInput msg => msg.contains "bare CR"
          | _ => false))
        "leanProfile accepted bare CR in preamble"
    for badDoc in #[System.FilePath.mk "", System.FilePath.mk "bad\x00.lean"] do
      check (← failsWith (leanProfile "lean" { client := baseClient, document? := some badDoc })
        (fun error => error matches .invalidInput _))
        "leanProfile accepted empty or NUL document path"
    let unlaunched ← leanProfile "lean" {
      client := { baseClient with command := (dir / "missing-lean-exe").toString } }
    for badSrc in #["def x := 1\r", "def x := 1\r\r\n"] do
      check (← failsWith (analyze #[unlaunched] #[req "cr" .code badSrc])
        (fun error => match error with
          | .invalidInput msg => msg.contains "bare CR"
          | _ => false))
        "leanProfile did not reject bare CR source before server startup"

    -- 2. Live end-to-end tests against the toolchain's `lean --server`.
    let profile ← leanProfile "lean" {
      client := baseClient, readinessTimeoutMs := 60000, preamble := "open Nat" }
    check (profile.referenceQueryOffset "Nat.add" == 4 &&
        profile.referenceQueryOffset "myBox.val" == 6 &&
        profile.referenceQueryOffset "True∨My.name" == 0)
      "leanReferenceOffset did not restrict final-segment targeting to Lean identifiers"
    Client.withSession profile.client fun client => do
      let defs := req "defs" .code <|
        "structure Box where\n  val : Nat\n-- 😀 Ω\ndef step (n : Nat) : Nat := succ n\ndef myBox : Box := ⟨step 1⟩\n"
      let proof := req "proof" .code "theorem example_step : myBox.val = 2 := rfl\n"
      let refStep := req "ref-step" .reference "step"
      let refAdd := req "ref-add" .reference "Nat.add"
      let refField := req "ref-field" .reference "myBox.val"
      let bundle ← analyzeWithClient client profile #[defs, proof, refStep, refAdd, refField]
      let allDiags := (bundle.requests.flatMap (·.diagnostics)) ++ (bundle.contexts.flatMap (·.generatedDiagnostics))
      check (!allDiags.any (·.severity? == some .error))
        s!"valid Lean overlay emitted error diagnostics: {(toJson allDiags).compress}"
      let some ctxObs := bundle.contexts[0]?
        | throw (.protocol "missing Lean context observation")
      check (ctxObs.completion.getObjValD "admittedDocumentVersion" == toJson (1 : Int) &&
          ctxObs.completion.getObjValD "diagnosticsObserved" == toJson true &&
          ctxObs.completion.getObjValD "fatalError" == toJson false)
        s!"unexpected Lean completion metadata: {ctxObs.completion.compress}"
      let defsSnap ← EIO.ofExcept <| (bundle.find defs).mapError ClientError.invalidInput
      check (match defsSnap.tokens with | .ok spans => !spans.isEmpty | _ => false)
        "Lean semantic tokens were empty on valid code block"
      let stepSnap ← EIO.ofExcept <| (bundle.find refStep).mapError ClientError.invalidInput
      check (stepSnap.queries[0]?.any fun q =>
          (match q.hover with | .ok (some h) => h.text.contains "step" | _ => false) &&
          q.localTargets == #["defs"])
        s!"Lean reference 'step' lost hover or local target: {(toJson stepSnap).compress}"
      let addSnap ← EIO.ofExcept <| (bundle.find refAdd).mapError ClientError.invalidInput
      check (addSnap.queries[0]?.any fun q =>
          match q.hover with | .ok (some h) => h.text.contains "Nat.add" | _ => false)
        s!"Lean qualified reference 'Nat.add' lost hover: {(toJson addSnap).compress}"
      let fieldSnap ← EIO.ofExcept <| (bundle.find refField).mapError ClientError.invalidInput
      check (fieldSnap.queries[0]?.any fun q =>
          (match q.hover with | .ok (some h) => h.text.contains "Box.val" | _ => false) &&
          q.localTargets == #["defs"])
        s!"Lean dot-notation reference 'myBox.val' did not query final segment: {(toJson fieldSnap).compress}"
      check ((← dir.readDir).isEmpty) "virtual Lean scratch overlay wrote files into root directory"

      -- 3. Explicit document? path + mapped error diagnostics (including fullRange?) after preamble & prior block.
      let explicitProfile ← leanProfile "lean" {
        client := baseClient, readinessTimeoutMs := 60000
        document? := some "VirtualMember.lean", preamble := "open Nat" }
      let brokenCode := req "broken" .code "-- prior line inside broken block\ndef broken : Nat := \"oops\"\n"
      let brokenRef := req "missing-ref" .reference "missing_ident_xyz"
      let errBundle ← analyzeWithClient client explicitProfile #[defs, brokenCode, brokenRef]
        { maxQueriesPerCodeBlock := 0 }
      let errJson ← EIO.ofExcept <| errBundle.toJsonString.mapError ClientError.protocol
      let reparsed ← EIO.ofExcept <| (Bundle.parseJson errJson).mapError ClientError.protocol
      let defsErrSnap ← EIO.ofExcept <| (reparsed.find defs).mapError ClientError.invalidInput
      let brokenSnap ← EIO.ofExcept <| (reparsed.find brokenCode).mapError ClientError.invalidInput
      let missingSnap ← EIO.ofExcept <| (reparsed.find brokenRef).mapError ClientError.invalidInput
      check (defsErrSnap.diagnostics.isEmpty &&
          brokenSnap.diagnostics.any (fun d =>
            d.severity? == some .error && d.message.contains "Type mismatch" &&
            d.range.start.line == 1 && d.fullRange.start.line == 1 &&
            d.fullRange?.any (fun fr => fr.start.line == 1 && fr.end.line == 1)) &&
          missingSnap.diagnostics.any (fun d =>
            d.severity? == some .error && d.message.contains "missing_ident_xyz" &&
            d.range.start.line == 0 && d.fullRange.start.line == 0))
        s!"Lean error diagnostics or fullRange were not projected to request coordinates: {errJson}"
      let badFullRangeBundle : Bundle := {
        reparsed with
        requests := reparsed.requests.map fun s =>
          if s.key == brokenCode.key then
            { s with diagnostics := s.diagnostics.map fun d => { d with fullRange? := some ⟨⟨99, 0⟩, ⟨99, 1⟩⟩ } }
          else s }
      check (badFullRangeBundle.validate matches .error _) "Bundle.validate accepted an out-of-request diagnostic fullRange"
      check (!(← (dir / "VirtualMember.lean").pathExists)) "explicit Lean overlay created file on disk"

      -- 4. Fatal import error returns diagnostics + fatalError=true instead of hanging or crashing.
      let plainProfile ← leanProfile "lean" { client := baseClient, readinessTimeoutMs := 60000 }
      let fatalReq := req "fatal" .code "import NonExistentRosettaTestMod\ndef x := 1\n"
      let fatalBundle ← analyzeWithClient client plainProfile #[fatalReq] { maxQueriesPerCodeBlock := 0 }
      let fatalSnap ← EIO.ofExcept <| (fatalBundle.find fatalReq).mapError ClientError.invalidInput
      let some fatalObs := fatalBundle.contexts[0]?
        | throw (.protocol "missing fatal Lean observation")
      check (fatalSnap.diagnostics.any (fun d => d.severity? == some .error && d.message.contains "NonExistentRosettaTestMod") &&
          fatalObs.completion.getObjValD "fatalError" == toJson true)
        s!"fatal Lean import did not report error diagnostic and fatalError=true: {(toJson fatalBundle).compress}"

      -- 5. Empty overlay returns zero diagnostics with diagnosticsObserved=true.
      let emptyBundle ← analyzeWithClient client plainProfile #[req "empty" .code ""] { maxQueriesPerCodeBlock := 0 }
      let some emptyObs := emptyBundle.contexts[0]?
        | throw (.protocol "missing empty Lean observation")
      check ((emptyBundle.requests.flatMap (·.diagnostics)).isEmpty &&
          emptyObs.completion.getObjValD "diagnosticsObserved" == toJson true)
        "empty Lean overlay retained diagnostics or omitted observation"

      -- 6. Cancellation of textDocument/waitForDiagnostics releases overlay and preserves session.
      let slowText := "def ack : Nat → Nat → Nat\n  | 0, n => n + 1\n  | m + 1, 0 => ack m 1\n  | m + 1, n + 1 => ack m (ack (m + 1) n)\n#eval ack 3 12\n"
      let slowProfile ← leanProfile "lean" {
        client := baseClient, readinessTimeoutMs := 60000, document? := some "Slow.lean" }
      let entered ← IO.Promise.new
      let observedSlow := { slowProfile with collectDiagnostics := fun doc cancel? => do
        entered.resolve ()
        slowProfile.collectDiagnostics doc cancel? }
      let cancel ← Std.CancellationToken.new
      let slowTask ← EIO.asTask (analyzeWithClient client observedSlow #[req "slow" .code slowText]
        { cancel? := some cancel, maxQueriesPerCodeBlock := 0 }) .dedicated
      let _ ← IO.wait entered.result?
      IO.sleep 100
      cancel.cancel
      let cancelOutcome ← IO.wait slowTask
      check (cancelOutcome matches .error (.cancelled "textDocument/waitForDiagnostics"))
        s!"expected cancelled textDocument/waitForDiagnostics, got: {repr (cancelOutcome.map fun _ => ())}"
      let slowUri := System.Uri.pathToUri (dir / "Slow.lean")
      check ((← client.document? slowUri).isNone) "cancelled Lean overlay leaked"
      let recovered ← analyzeWithClient client plainProfile #[req "ok" .code "def ok : Nat := 1\n", req "ok-ref" .reference "ok"]
      let okRefSnap ← EIO.ofExcept <| (recovered.find (req "ok-ref" .reference "ok")).mapError ClientError.invalidInput
      check (okRefSnap.queries[0]?.any (fun q => q.localTargets == #["ok"]))
        "Lean session did not recover cleanly after waitForDiagnostics cancellation"

      -- 7. DocumentSession borrows `Client` and keeps one persistent `OwnedDocument` warm via `didChange`.
      let persistentProfile ← leanProfile "lean" {
        client := baseClient, readinessTimeoutMs := 60000
        document? := some "Persistent.lean", preamble := "open Nat" }
      let persistentUri := System.Uri.pathToUri (dir / "Persistent.lean")
      client.withDocumentSession fun session => do
        let (b1, active1?) ← session.analyze persistentProfile #[defs] { maxQueriesPerCodeBlock := 0 }
        let some active1 := active1? | throw (.protocol "DocumentSession.analyze did not return ActiveAnalysis")
        let some doc1 ← client.document? persistentUri
          | throw (.protocol "DocumentSession.analyze did not open persistent overlay")
        check (active1.document.uri == doc1.uri && active1.document.version == doc1.version)
          "ActiveAnalysis document handle did not match admitted overlay"
        check (b1.contexts[0]?.any (fun c => c.completion.getObjValD "admittedDocumentVersion" == toJson doc1.version))
          "first DocumentSession.analyze version mismatch"
        -- On-demand ActiveAnalysis.hover queries top-level constants even when maxQueriesPerCodeBlock := 0.
        let hoverNat? ← active1.hover defs.key ⟨3, 14⟩ 60000
        let hoverSucc? ← active1.hover defs.key ⟨3, 29⟩ 60000
        check (hoverNat?.any (fun h => h.text.contains "Nat") &&
            hoverSucc?.any (fun h => h.text.contains "succ"))
          "ActiveAnalysis.hover did not return hover for top-level constants Nat / succ"
        check ((← active1.hover "missing" ⟨0, 0⟩ 60000).isNone)
          "ActiveAnalysis.hover returned hover for unknown request key"
        -- Unchanged text reuses the exact same admitted version (0 didChange), keeping `active1` valid.
        let (b1Again, active1Again?) ← session.analyze persistentProfile #[defs] { maxQueriesPerCodeBlock := 0 }
        check (active1Again?.any (fun a => a.document.version == doc1.version) &&
            b1Again.contexts[0]?.any (fun c => c.completion.getObjValD "admittedDocumentVersion" == toJson doc1.version))
          "unchanged DocumentSession.analyze did not reuse admitted document version"
        let hoverStillValid? ← active1.hover defs.key ⟨3, 14⟩ 60000
        check (hoverStillValid?.any (fun h => h.text.contains "Nat"))
          "unchanged-text DocumentSession.analyze invalidated ActiveAnalysis unexpectedly"
        -- Appending a block updates in place via didChange (same URI, strictly newer version).
        let (b2, active2?) ← session.analyze persistentProfile #[defs, proof, refStep]
        let some active2 := active2? | throw (.protocol "second DocumentSession.analyze did not return ActiveAnalysis")
        let b2Step ← EIO.ofExcept <| (b2.find refStep).mapError ClientError.invalidInput
        check (active2.document.uri == doc1.uri && active2.document.version > doc1.version &&
            b2Step.queries[0]?.any (fun q => q.localTargets == #["defs"]))
          "DocumentSession.analyze did not update persistent overlay via didChange"
        -- Prior ActiveAnalysis handle is rejected with staleDocument once the overlay advances.
        check (← failsWith (active1.hover defs.key ⟨3, 14⟩ 60000)
          (fun error => error matches .staleDocument _ _ _))
          "superseded ActiveAnalysis.hover did not reject stale document version"
        -- Focused query with default includeDefinitions := true preserves LSP definitions while filtering
        -- bundle-localTargets to snapshots present in the returned bundle (passes Bundle.validate).
        let (bFocusDef, _) ← session.analyze persistentProfile #[defs, proof, refStep]
          {} (focusKey? := some refStep.key)
        check (bFocusDef.requests.size == 1 && bFocusDef.requests[0]?.any (fun s =>
            s.key == refStep.key &&
            s.queries[0]?.any (fun q =>
              (match q.hover with | .ok (some h) => h.text.contains "step" | _ => false) &&
              (match q.definitions with | .ok targets => !targets.isEmpty | _ => false) &&
              q.localTargets.isEmpty)))
          "focused DocumentSession.analyze with default definitions did not preserve definitions / filter localTargets"
        -- Focused query + includeDefinitions := false returns only the focused snapshot and skips definition RPCs.
        let (bFocus, _) ← session.analyze persistentProfile #[defs, proof, refStep]
          { includeDefinitions := false } (focusKey? := some refStep.key)
        check (bFocus.requests.size == 1 && bFocus.requests[0]?.any (fun s =>
            s.key == refStep.key &&
            s.queries[0]?.any (fun q =>
              (match q.hover with | .ok (some h) => h.text.contains "step" | _ => false) &&
              (match q.definitions with | .unsupported => true | _ => false) &&
              q.localTargets.isEmpty)))
          "focused DocumentSession.analyze with includeDefinitions := false did not restrict snapshot/definitions"
        check (← failsWith (session.analyze persistentProfile #[defs] {} (focusKey? := some "missing"))
          (fun error => match error with
            | .invalidInput msg => msg.contains "focus key 'missing'"
            | _ => false))
          "DocumentSession.analyze accepted an unknown focusKey?"
        -- Client.matchesConfig compares canonicalized root paths and rejects differing configs.
        check (← client.matchesConfig profile.client) "Client.matchesConfig rejected matching config"
        check (!(← client.matchesConfig { profile.client with timeoutMs := profile.client.timeoutMs + 1 }))
          "Client.matchesConfig accepted mismatched timeoutMs"
        -- Explicit `release` closes the overlay without closing the borrowed client and invalidates `active2`.
        session.release
        check ((← client.document? persistentUri).isNone)
          "DocumentSession.release did not close the overlay"
        check (← failsWith (active2.hover defs.key ⟨3, 14⟩ 60000)
          (fun error => error matches .staleDocument _ _ _))
          "released DocumentSession did not invalidate ActiveAnalysis"
        -- Reopening the same URI on the same borrowed client works, and superseding during
        -- collectDiagnostics (with direct tokens, no later document RPC) fails with `staleDocument`.
        let supersedingProfile : ContextProfile := {
          persistentProfile with
          collectDiagnostics := fun _ _ => do
            session.release
            return {
              coverage := "direct-tokens-superseded"
              diagnostics := #[]
              tokens? := some (.ok #[]) } }
        check (← failsWith (session.analyze supersedingProfile #[defs] { maxQueriesPerCodeBlock := 0 })
          (fun error => error matches .staleDocument _ _ _))
          "DocumentSession.analyze returned a bundle for a superseded document version"
      check ((← client.document? persistentUri).isNone)
        "Client.withDocumentSession leaked persistent overlay on scope exit"
      -- 8. Workspace & external library source excerpts via live lean --server.
      let helperPath := dir / "Helper.lean"
      let helperText := "def helperVal : Nat := 42\ndef helperNext : Nat := helperVal + 1\n"
      IO.FS.writeFile helperPath helperText
      let exFile : SourceExcerptRequest := {
        key := "ex-helper", context := "lean"
        target := .file "Helper.lean" (some (range 0 0 0 25)) }
      let exDef : SourceExcerptRequest := {
        key := "ex-nat-add", context := "lean"
        target := .definition "Nat.add" 2 }
      let exBundle ← analyzeWithClient client profile #[] { maxQueriesPerCodeBlock := 2 } #[exFile, exDef]
      check (exBundle.requests.isEmpty && exBundle.excerpts.size == 2 && exBundle.contexts.size == 1)
        "excerpt-only analyzeWithClient produced unexpected bundle counts"
      let exJson ← EIO.ofExcept <| exBundle.toJsonString.mapError ClientError.invalidInput
      let exParsed ← EIO.ofExcept <| (Bundle.parseJson exJson).mapError ClientError.invalidInput
      let helperSnap ← EIO.ofExcept <| (exParsed.findExcerpt exFile).mapError ClientError.invalidInput
      check (helperSnap.snapshot.text == "def helperVal : Nat := 42" &&
          helperSnap.snapshot.languageId == "lean4" &&
          (match helperSnap.snapshot.tokens with | .ok spans => !spans.isEmpty | _ => false) &&
          helperSnap.snapshot.diagnostics.isEmpty)
        s!"Lean .file source excerpt mismatch: {(toJson helperSnap).compress}"
      let natAddSnap ← EIO.ofExcept <| (exParsed.findExcerpt exDef).mapError ClientError.invalidInput
      check (natAddSnap.snapshot.text.contains "add" &&
          natAddSnap.snapshot.languageId == "lean4" &&
          natAddSnap.snapshot.range.end.line ≥ natAddSnap.snapshot.range.start.line &&
          (match natAddSnap.snapshot.tokens with | .ok spans => !spans.isEmpty | _ => false))
        s!"Lean .definition Nat.add excerpt mismatch: {(toJson natAddSnap).compress}"
      -- A definition resolving to the analysis overlay itself is rejected.
      let selfProfile ← leanProfile "lean" {
        client := baseClient, readinessTimeoutMs := 60000
        preamble := "def rosetta_probe_self : Nat := 0" }
      let exSelf : SourceExcerptRequest := {
        key := "ex-self", context := "lean"
        target := .definition "rosetta_probe_self" 0 }
      check (← failsWith (analyzeWithClient client selfProfile #[] {} #[exSelf])
        (fun error => match error with
          | .invalidInput msg => msg.contains "analysis overlay"
          | _ => false))
        "captureExcerpt allowed a definition resolving to the analysis overlay"
    check (!(← (do
      let c ← Client.start profile.client
      check (← c.isAlive) "started client must be alive"
      discard <| c.close
      c.isAlive))) "closed client still reported isAlive = true"
  IO.println "Lean 4 profile (validation, live lean --server, errors, fatal import, cancellation) passed"

private def sourceExcerptChecks (server : String) : EIO ClientError Unit := do
  -- 1. Pure SourceTarget.validate checks.
  for valid in #[
      SourceTarget.symbol "foo" none,
      SourceTarget.symbol "foo" (some "Mod"),
      SourceTarget.file "src/lib.rs" none,
      SourceTarget.file "Foo.lean" (some (range 0 0 0 3)),
      SourceTarget.fileLines "src/lib.rs" 1 1,
      SourceTarget.fileLines "Foo.lean" 2 5,
      SourceTarget.definition "Nat.add" 2] do
    check valid.validate.isOk s!"SourceTarget.validate rejected valid target: {(toJson valid).compress}"
  for invalid in #[
      SourceTarget.symbol "" none,
      SourceTarget.symbol "   " none,
      SourceTarget.symbol "a\x00b" none,
      SourceTarget.symbol "a" (some ""),
      SourceTarget.symbol "a" (some "b\x00c"),
      SourceTarget.file "" none,
      SourceTarget.file "/etc/passwd" none,
      SourceTarget.file "a/../b.rs" none,
      SourceTarget.file "./a.rs" none,
      SourceTarget.file "a//b.rs" none,
      SourceTarget.file "a\\b.rs" none,
      SourceTarget.file "C:foo.rs" none,
      SourceTarget.file "a\x00b.rs" none,
      SourceTarget.file "a.rs" (some (range 2 0 1 0)),
      SourceTarget.fileLines "" 1 1,
      SourceTarget.fileLines "../a.rs" 1 1,
      SourceTarget.fileLines "a.rs" 0 1,
      SourceTarget.fileLines "a.rs" 3 2,
      SourceTarget.definition "" 0,
      SourceTarget.definition "  " 0,
      SourceTarget.definition "a\nb" 0,
      SourceTarget.definition "a\rb" 0,
      SourceTarget.definition "a\x00b" 0] do
    check (!invalid.validate.isOk) s!"SourceTarget.validate accepted invalid target: {(toJson invalid).compress}"
  -- 2. Rev-3 JSON without "excerpts" key still parses with empty excerpts.
  let legacyJson := "{\"formatRevision\":3,\"requests\":[],\"contexts\":[]}"
  let legacyBundle ← EIO.ofExcept <| (Bundle.parseJson legacyJson).mapError ClientError.invalidInput
  check legacyBundle.excerpts.isEmpty "rev-3 JSON without excerpts did not default to empty"
  -- 3. Bundle.validate / findExcerpt rejection paths.
  let validSnap : SourceSnapshot := {
    uri := "file:///ws/a.txt", range := range 0 0 0 5, text := "hello", languageId := "mock"
    tokens := .ok #[], diagnostics := #[], queries := #[] }
  let exReq : SourceExcerptRequest := { key := "ex1", context := "demo", target := .file "a.txt" none }
  let exSnap : SourceExcerptSnapshot := { key := "ex1", context := "demo", target := .file "a.txt" none, snapshot := validSnap }
  let ctx : ContextObservation := {
    key := "demo", languageId := "mock", diagnosticCoverage := "test", completion := .null, generatedDiagnostics := #[] }
  let goodBundle : Bundle := { requests := #[], contexts := #[ctx], excerpts := #[exSnap] }
  check goodBundle.validate.isOk "valid excerpt bundle failed validation"
  check (goodBundle.findExcerpt exReq).isOk "findExcerpt missed valid excerpt"
  check (!(goodBundle.findExcerpt { exReq with key := "missing" }).isOk) "findExcerpt accepted missing key"
  check (!(goodBundle.findExcerpt { exReq with target := .file "b.txt" none }).isOk) "findExcerpt accepted changed target"
  check (!({ goodBundle with excerpts := #[exSnap, exSnap] }).validate.isOk) "Bundle.validate accepted duplicate excerpt key"
  check (!({ goodBundle with contexts := #[] }).validate.isOk) "Bundle.validate accepted excerpt with missing context"
  check (!({ goodBundle with excerpts := #[{ exSnap with target := .file "../bad" none }] }).validate.isOk)
    "Bundle.validate accepted invalid excerpt target"
  check (!({ goodBundle with excerpts := #[{ exSnap with snapshot := { validSnap with text := "wrong length" } }] }).validate.isOk)
    "Bundle.validate accepted mismatched excerpt snapshot range"
  -- .file range mismatches must be rejected by both Bundle.validate and Bundle.findExcerpt.
  let wrongRangeReq : SourceExcerptRequest := {
    key := "ex-wrong-range", context := "demo", target := .file "a.txt" (some (range 19 0 19 5)) }
  let wrongRangeSnap : SourceExcerptSnapshot := {
    key := wrongRangeReq.key, context := "demo", target := wrongRangeReq.target, snapshot := validSnap }
  let wrongRangeBundle : Bundle := { requests := #[], contexts := #[ctx], excerpts := #[wrongRangeSnap] }
  check (!wrongRangeBundle.validate.isOk)
    "Bundle.validate accepted a .file excerpt whose snapshot range differed from its target range"
  check (!(wrongRangeBundle.findExcerpt wrongRangeReq).isOk)
    "Bundle.findExcerpt accepted a .file excerpt whose snapshot range differed from its target range"
  let shiftedWholeSnap : SourceSnapshot := {
    validSnap with range := range 1 0 1 5 }
  let badWholeReq : SourceExcerptRequest := { key := "ex-whole", context := "demo", target := .file "a.txt" none }
  let badWholeBundle : Bundle := {
    requests := #[], contexts := #[ctx]
    excerpts := #[{ key := badWholeReq.key, context := "demo", target := badWholeReq.target, snapshot := shiftedWholeSnap }] }
  check (!badWholeBundle.validate.isOk && !(badWholeBundle.findExcerpt badWholeReq).isOk)
    "whole-file .file excerpt starting past (0,0) was not rejected"
  -- .fileLines start/end line mismatches must be rejected by both Bundle.validate and Bundle.findExcerpt.
  let okLinesReq : SourceExcerptRequest := { key := "ex-lines", context := "demo", target := .fileLines "a.txt" 1 1 }
  let okLinesBundle : Bundle := {
    requests := #[], contexts := #[ctx]
    excerpts := #[{ key := okLinesReq.key, context := "demo", target := okLinesReq.target, snapshot := validSnap }] }
  check (okLinesBundle.validate.isOk && (okLinesBundle.findExcerpt okLinesReq).isOk)
    "valid .fileLines excerpt failed validation or lookup"
  let badLinesEndReq : SourceExcerptRequest := { key := "ex-lines-end", context := "demo", target := .fileLines "a.txt" 1 2 }
  let badLinesEndBundle : Bundle := {
    requests := #[], contexts := #[ctx]
    excerpts := #[{ key := badLinesEndReq.key, context := "demo", target := badLinesEndReq.target, snapshot := validSnap }] }
  check (!badLinesEndBundle.validate.isOk && !(badLinesEndBundle.findExcerpt badLinesEndReq).isOk)
    ".fileLines excerpt with mismatched end line was not rejected"
  let badLinesColSnap : SourceSnapshot := { validSnap with range := range 0 1 0 6 }
  let badLinesColBundle : Bundle := {
    requests := #[], contexts := #[ctx]
    excerpts := #[{ key := okLinesReq.key, context := "demo", target := okLinesReq.target, snapshot := badLinesColSnap }] }
  check (!badLinesColBundle.validate.isOk && !(badLinesColBundle.findExcerpt okLinesReq).isOk)
    ".fileLines excerpt starting at column > 0 was not rejected"
  let trailingNlSnap : SourceSnapshot := { validSnap with range := range 0 0 1 0, text := "hello\n" }
  let trailingNlBundle : Bundle := {
    requests := #[], contexts := #[ctx]
    excerpts := #[{ key := okLinesReq.key, context := "demo", target := okLinesReq.target, snapshot := trailingNlSnap }] }
  check (!trailingNlBundle.validate.isOk && !(trailingNlBundle.findExcerpt okLinesReq).isOk)
    ".fileLines 1..1 excerpt spanning onto line 2 via trailing newline was not rejected"
  -- 4. Mock server end-to-end: .file and .fileLines capture, dedup, conflict, symlink escape, directory, missing file.
  let server ← IO.FS.realPath server
  IO.FS.withTempDir fun dir => do
    let root := dir / "ws"
    let outside := dir / "outside"
    IO.FS.createDirAll (root / "sub")
    IO.FS.createDirAll outside
    IO.FS.writeFile (root / "sample.txt") "alpha beta\ngamma\n"
    IO.FS.writeFile (root / "no_nl.rs") "fn ok() {}"
    IO.FS.writeFile (root / "with_nl.rs") "fn ok() {}\n"
    IO.FS.writeFile (root / "multi_no_nl.rs") "line1\nline2\nline3 😀"
    IO.FS.writeFile (root / "crlf.rs") "a\r\nb\r\n"
    IO.FS.writeFile (root / "empty.rs") ""
    IO.FS.writeFile (outside / "secret.txt") "secret\n"
    let ln ← IO.Process.output { cmd := "ln", args := #["-s", (outside / "secret.txt").toString, (root / "escape.txt").toString] }
    check (ln.exitCode == 0) "failed to create escape symlink"
    let profile : ContextProfile := {
      key := "demo", languageId := "mock"
      client := { command := "python3", args := #[server.toString], root }
      overlay := AnalysisOverlay.static "overlay.txt"
      collectDiagnostics := fun _ _ => pure { coverage := "mock", diagnostics := #[] } }
    let fullReq : SourceExcerptRequest := { key := "full", context := "demo", target := .file "sample.txt" none }
    let sliceReq : SourceExcerptRequest := { key := "slice", context := "demo", target := .file "sample.txt" (some (range 0 0 0 5)) }
    -- Duplicate identical excerpts deduplicate cleanly; analyzeSharedSession captures excerpts too.
    let bundle ← analyzeSharedSession #[profile] #[] { maxQueriesPerCodeBlock := 0 } #[fullReq, fullReq, sliceReq]
    check (bundle.excerpts.size == 2 && bundle.requests.isEmpty && bundle.contexts.size == 1)
      "analyzeSharedSession did not deduplicate or capture excerpts"
    let fullFound ← EIO.ofExcept <| (bundle.findExcerpt fullReq).mapError ClientError.invalidInput
    let sliceFound ← EIO.ofExcept <| (bundle.findExcerpt sliceReq).mapError ClientError.invalidInput
    check (fullFound.snapshot.text == "alpha beta\ngamma\n" && sliceFound.snapshot.text == "alpha")
      "mock .file excerpt captured unexpected text"
    -- Conflicting excerpt identity and invalid .definition query offsets fail before launching server.
    let unlaunched : ContextProfile := { profile with client := { profile.client with command := (dir / "missing-exe").toString } }
    check (← failsWith (analyze #[unlaunched] #[] {} #[fullReq, { fullReq with target := sliceReq.target }])
      (fun err => match err with | .invalidInput msg => msg.contains "conflicting source excerpt identity" | _ => false))
      "conflicting excerpt identity was not rejected before server startup"
    let badOffsetProfile : ContextProfile := { unlaunched with referenceQueryOffset := fun _ => 1 }
    check (← failsWith (analyzeSharedSession #[badOffsetProfile] #[] {}
        #[{ key := "bad-def-offset", context := "demo", target := .definition "😀x" 0 }])
      (fun err => match err with | .invalidInput msg => msg.contains "UTF-8 character" | _ => false))
      "invalid .definition referenceQueryOffset was not rejected before server startup"
    -- Symlink escape, directory target, missing file, and wrong-context analyzeWithClient are rejected.
    Client.withSession profile.client fun client => do
      check (← failsWith (analyzeWithClient client profile #[] {} #[{ key := "esc", context := "demo", target := .file "escape.txt" none }])
        (fun err => match err with | .invalidInput msg => msg.contains "escapes workspace root" | _ => false))
        "symlink escape excerpt was not rejected"
      check (← failsWith (analyzeWithClient client profile #[] {} #[{ key := "dir", context := "demo", target := .file "sub" none }])
        (fun err => match err with | .invalidInput msg => msg.contains "not a regular file" | _ => false))
        "directory excerpt was not rejected"
      -- Even with an open caller overlay at the directory URI, .file must still reject non-regular targets.
      let subUri := (System.Uri.pathToUri (← IO.FS.realPath (root / "sub")) : String)
      let dirOverlay ← client.openDocument subUri "mock" "fake overlay"
      try
        check (← failsWith (analyzeWithClient client profile #[] {} #[{ key := "dir-ov", context := "demo", target := .file "sub" none }])
          (fun err => match err with | .invalidInput msg => msg.contains "not a regular file" | _ => false))
          "open directory overlay bypassed .file regular-file check"
      finally
        dirOverlay.close
      check (← failsWith (analyzeWithClient client profile #[] {} #[{ key := "miss", context := "demo", target := .file "nope.txt" none }])
        (fun err => match err with | .invalidInput msg => msg.contains "file not found" | _ => false))
        "missing file excerpt was not rejected"
      -- .fileLines: EOF without trailing newline, with trailing newline, astral UTF-16, CRLF, and out-of-range rejections.
      let flNoNl : SourceExcerptRequest := { key := "fl-no-nl", context := "demo", target := .fileLines "no_nl.rs" 1 1 }
      let flWithNl : SourceExcerptRequest := { key := "fl-with-nl", context := "demo", target := .fileLines "with_nl.rs" 1 1 }
      let flMulti : SourceExcerptRequest := { key := "fl-multi", context := "demo", target := .fileLines "multi_no_nl.rs" 2 3 }
      let flCrlf : SourceExcerptRequest := { key := "fl-crlf", context := "demo", target := .fileLines "crlf.rs" 1 2 }
      let flBundle ← analyzeWithClient client profile #[] { maxQueriesPerCodeBlock := 0 }
        #[flNoNl, flWithNl, flMulti, flCrlf]
      let flJson ← EIO.ofExcept <| flBundle.toJsonString.mapError ClientError.protocol
      let flParsed ← EIO.ofExcept <| (Bundle.parseJson flJson).mapError ClientError.protocol
      let gotNoNl ← EIO.ofExcept <| (flParsed.findExcerpt flNoNl).mapError ClientError.invalidInput
      let gotWithNl ← EIO.ofExcept <| (flParsed.findExcerpt flWithNl).mapError ClientError.invalidInput
      let gotMulti ← EIO.ofExcept <| (flParsed.findExcerpt flMulti).mapError ClientError.invalidInput
      let gotCrlf ← EIO.ofExcept <| (flParsed.findExcerpt flCrlf).mapError ClientError.invalidInput
      check (gotNoNl.snapshot.text == "fn ok() {}" && gotNoNl.snapshot.range == range 0 0 0 10)
        s!".fileLines without trailing newline mismatch: {repr (gotNoNl.snapshot.text, gotNoNl.snapshot.range)}"
      check (gotWithNl.snapshot.text == "fn ok() {}" && gotWithNl.snapshot.range == range 0 0 0 10)
        s!".fileLines with trailing newline mismatch: {repr (gotWithNl.snapshot.text, gotWithNl.snapshot.range)}"
      check (gotMulti.snapshot.text == "line2\nline3 😀" && gotMulti.snapshot.range == range 1 0 2 8)
        s!".fileLines multi-line without trailing newline mismatch: {repr (gotMulti.snapshot.text, gotMulti.snapshot.range)}"
      check (gotCrlf.snapshot.text == "a\r\nb" && gotCrlf.snapshot.range == range 0 0 1 1)
        s!".fileLines CRLF mismatch: {repr (gotCrlf.snapshot.text, gotCrlf.snapshot.range)}"
      for (label, target) in #[
          ("no-nl oob", SourceTarget.fileLines "no_nl.rs" 1 2),
          ("with-nl oob", SourceTarget.fileLines "with_nl.rs" 1 2),
          ("multi oob", SourceTarget.fileLines "multi_no_nl.rs" 1 4),
          ("crlf oob", SourceTarget.fileLines "crlf.rs" 1 3),
          ("empty file", SourceTarget.fileLines "empty.rs" 1 1)] do
        check (← failsWith (analyzeWithClient client profile #[] {} #[{ key := label, context := "demo", target }])
          (fun err => match err with | .invalidInput msg => msg.contains "exceeds file length" | _ => false))
          s!".fileLines accepted out-of-range target ({label})"
      check (← failsWith (analyzeWithClient client profile #[] {} #[{ key := "fl-esc", context := "demo", target := .fileLines "escape.txt" 1 1 }])
        (fun err => match err with | .invalidInput msg => msg.contains "escapes workspace root" | _ => false))
        ".fileLines symlink escape was not rejected"
      check (← failsWith (analyzeWithClient client profile #[] {} #[{ fullReq with context := "other" }])
        (fun err => match err with | .invalidInput msg => msg.contains "must match the session profile context" | _ => false))
        "analyzeWithClient accepted excerpt for another context"
    -- 5. Regression tests for .definition probe symlink alias, out-of-bounds server line, EOF clamping, and FIFO guard.
    let probeReal := root / "probe.txt"
    let probeAlias := root / "probe-alias.txt"
    let threeLine := root / "three.txt"
    let fifoPath := root / "pipe.fifo"
    IO.FS.writeFile probeReal "disk probe content\n"
    IO.FS.writeFile threeLine "line zero\nline one\nline two"
    let lnProbe ← IO.Process.output { cmd := "ln", args := #["-s", probeReal.toString, probeAlias.toString] }
    check (lnProbe.exitCode == 0) "failed to create probe symlink alias"
    let mkFifo ← IO.Process.output { cmd := "mkfifo", args := #[fifoPath.toString] }
    check (mkFifo.exitCode == 0) "failed to create test FIFO"
    let probeAliasUri := (System.Uri.pathToUri probeAlias : String)
    let threeUri := (System.Uri.pathToUri (← IO.FS.realPath threeLine) : String)
    let fifoUri := (System.Uri.pathToUri fifoPath : String)
    let mkLoc (uri : String) (sLine sCol eLine eCol : Nat) : Json :=
      Json.mkObj [
        ("uri", toJson uri),
        ("range", toJson (range sLine sCol eLine eCol))]
    let defTargets := Json.mkObj [
      ("probe_alias", toJson #[mkLoc probeAliasUri 0 0 0 4]),
      ("oob_line", toJson #[mkLoc threeUri 100 0 100 4]),
      ("near_eof", toJson #[mkLoc threeUri 1 0 1 8]),
      ("line_zero", toJson #[mkLoc threeUri 0 0 0 9]),
      ("fifo_def", toJson #[mkLoc fifoUri 0 0 0 1])]
    let defProfile : ContextProfile := {
      key := "defctx", languageId := "mock"
      client := {
        command := "python3", args := #[server.toString], root
        initializationOptions := Json.mkObj [("mode", "analysis"), ("definitionTargets", defTargets)] }
      overlay := AnalysisOverlay.static "probe.txt"
      collectDiagnostics := fun _ _ => pure { coverage := "mock", diagnostics := #[] } }
    Client.withSession defProfile.client fun client => do
      -- Symlink alias pointing to the active probe file must be rejected as a self-hit.
      check (← failsWith (analyzeWithClient client defProfile #[] { maxQueriesPerCodeBlock := 0 }
          #[{ key := "d-alias", context := "defctx", target := .definition "probe_alias" 0 }])
        (fun err => match err with | .invalidInput msg => msg.contains "analysis overlay" | _ => false))
        "symlink alias of probe overlay bypassed self-hit check"
      -- Server returning line 100 of a 3-line file must fail with ClientError.protocol, not save the last line.
      check (← failsWith (analyzeWithClient client defProfile #[] { maxQueriesPerCodeBlock := 0 }
          #[{ key := "d-oob", context := "defctx", target := .definition "oob_line" 0 }])
        (fun err => err matches .protocol _))
        "out-of-bounds server definition line was silently clamped instead of rejected"
      -- Multiple .definition excerpts capture full lines and clamp extraLines at EOF while preserving order.
      let batchEx1 : SourceExcerptRequest := { key := "d-eof", context := "defctx", target := .definition "near_eof" 10 }
      let batchEx2 : SourceExcerptRequest := { key := "d-z", context := "defctx", target := .definition "line_zero" 0 }
      let okDef ← analyzeWithClient client defProfile #[] { maxQueriesPerCodeBlock := 0 }
        #[batchEx1, batchEx2]
      check (okDef.excerpts.map (·.key) == #[batchEx1.key, batchEx2.key])
        s!"excerpt capture did not preserve original excerpt order: {repr (okDef.excerpts.map (·.key))}"
      let eofSnap ← EIO.ofExcept <| (okDef.findExcerpt batchEx1).mapError ClientError.invalidInput
      let zeroSnap ← EIO.ofExcept <| (okDef.findExcerpt batchEx2).mapError ClientError.invalidInput
      check (eofSnap.snapshot.text == "line one\nline two" && eofSnap.snapshot.range == range 1 0 2 8 &&
          zeroSnap.snapshot.text == "line zero" && zeroSnap.snapshot.range == range 0 0 0 9)
        s!"standalone .definition excerpts mismatch: {(toJson okDef).compress}"
      -- Non-regular FIFO target must fail immediately without blocking in readSource.
      check (← failsWith (analyzeWithClient client defProfile #[] { maxQueriesPerCodeBlock := 0 }
          #[{ key := "d-fifo", context := "defctx", target := .definition "fifo_def" 0 }])
        (fun err => match err with | .invalidInput msg => msg.contains "not a regular file" | _ => false))
        "FIFO definition target was not rejected before reading"
      check (← failsWith (snapshotLocation client "mock" { uri := fifoUri, range := range 0 0 0 1 } { maxQueriesPerCodeBlock := 0 })
        (fun err => match err with | .invalidInput msg => msg.contains "not a regular file" | _ => false))
        "snapshotLocation did not reject FIFO target before reading"
  IO.println "Source excerpt validation and capture checks passed"

public def main (args : List String) : IO Unit := do
  match args with
  | ["mock", server] =>
    pureChecks
    bundleChecks
    sourceSnapshotChecks
    (profileChecks *> directProfileChecks server *> clangdProfileChecks server *> localDefinitionChecks server *> mockChecks server *> scopeChecks server *>
      analysisFailureChecks server *> analysisChecks server *> isabelleDecorationChecks server *>
      isabelleSessionRunnerChecks *> sourceExcerptChecks server *> leanProfileChecks *> snapshotRangeChecks server *> workspaceChecks server).toIO (IO.userError ∘ toString)
  | ["probe", language, command, root] => (probe language command root).toIO (IO.userError ∘ toString)
  | _ => throw <| IO.userError "usage: rosetta-spike mock SERVER.py | probe LANGUAGE COMMAND ROOT"
