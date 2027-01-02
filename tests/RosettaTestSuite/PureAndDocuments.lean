/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta
import RosettaTestSupport

open Lean Rosetta
open RosettaTestSupport (check range)

namespace RosettaTestSuite.PureAndDocuments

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

private def contentHashChecks : IO Unit := do
  let isLowerHex (s : String) : Bool :=
    s.length == 16 && s.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')
  for sample in #[
      "",
      "def x := 1\n",
      "def x := 1\r\n",
      "α\r\n😀\n",
      "line1\rline2",
      "example : (include_str \"value.txt\") = \"A\" := rfl"] do
    let digest := Rosetta.contentHash sample
    check (isLowerHex digest) s!"contentHash is not 16 lowercase hex chars: {repr digest}"
    check (digest == (hash sample.crlfToLf).toBitVec.toHex)
      s!"contentHash diverged from legacy sourceContentHash formula for {repr sample}"
  check (Rosetta.contentHash "example : (include_str \"value.txt\") = \"A\" := rfl" == "86093bf71b42514d")
    "contentHash golden vector mismatch"
  check (Rosetta.contentHash "a\r\nb\r\n" == Rosetta.contentHash "a\nb\n")
    "contentHash did not normalize CRLF to LF"
  check (Rosetta.contentHash "a\rb" != Rosetta.contentHash "a\nb")
    "contentHash unexpectedly normalized bare CR"
  check (Rosetta.contentHash "def x := 1" != Rosetta.contentHash "def x := 2")
    "contentHash did not change when text changed"
  let reqSnap : RequestSnapshot := {
    key := "k", context := "c", kind := .code, text := "a\r\nb"
    languageId := "lean4", tokens := .unsupported, diagnostics := #[], queries := #[] }
  let srcSnap : SourceSnapshot := {
    uri := "file:///tmp/a.lean", range := range 0 0 1 1, text := "a\nb"
    languageId := "lean4", tokens := .unsupported, diagnostics := #[], queries := #[] }
  check (reqSnap.contentHash == Rosetta.contentHash "a\nb" &&
      srcSnap.contentHash == reqSnap.contentHash)
    "RequestSnapshot.contentHash / SourceSnapshot.contentHash mismatch"

public def run : IO Unit := do
  pureChecks
  bundleChecks
  sourceSnapshotChecks
  contentHashChecks

end RosettaTestSuite.PureAndDocuments
