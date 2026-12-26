/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta
import RosettaTestSupport

open Lean Rosetta
open RosettaTestSupport (check range failsWith)

namespace RosettaTestSuite.SourceExcerpts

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
      -- 6. DocumentSession.captureExcerpt: non-colliding capture preserves warm overlay;
      -- colliding file, symlink-alias, and .definition captures release overlay cleanly.
      client.withDocumentSession fun session => do
        let codeReq : Request := {
          key := "warm-code", context := "defctx", kind := .code, text := "synthetic overlay text\n"
          origins := #[⟨"a.lean", 0, 0⟩, ⟨"a.lean", 1, 0⟩] }
        let (_, active?) ← session.analyze defProfile #[codeReq] { maxQueriesPerCodeBlock := 0 }
        let some active := active? | throw <| ClientError.protocol "missing ActiveAnalysis"
        let some openUri ← session.overlayUri?
          | throw <| ClientError.protocol "expected warm overlay URI after DocumentSession.analyze"
        -- Non-colliding .fileLines preserves the warm overlay and keeps ActiveAnalysis readable.
        let nonColliding : SourceExcerptRequest := {
          key := "ds-three", context := "defctx", target := .fileLines "three.txt" 1 2 }
        let nonCollSnap ← session.captureExcerpt defProfile nonColliding { maxQueriesPerCodeBlock := 0 }
        check (nonCollSnap.snapshot.text == "line zero\nline one")
          s!"DocumentSession.captureExcerpt non-colliding text mismatch: {repr nonCollSnap.snapshot.text}"
        check ((← session.overlayUri?) == some openUri)
          "non-colliding DocumentSession.captureExcerpt unexpectedly released warm overlay"
        discard <| active.document.text
        -- Colliding .file targeting the overlay file itself releases the overlay and reads disk text.
        let collFile : SourceExcerptRequest := {
          key := "ds-probe", context := "defctx", target := .file "probe.txt" none }
        let collSnap ← session.captureExcerpt defProfile collFile { maxQueriesPerCodeBlock := 0 }
        check (collSnap.snapshot.text == "disk probe content\n")
          s!"colliding DocumentSession.captureExcerpt returned overlay text instead of disk: {repr collSnap.snapshot.text}"
        check ((← session.overlayUri?).isNone)
          "colliding DocumentSession.captureExcerpt did not clear overlayUri?"
        -- Re-open warm overlay, then test colliding symlink alias and colliding .definition probe.
        discard <| session.analyze defProfile #[codeReq] { maxQueriesPerCodeBlock := 0 }
        check ((← session.overlayUri?).isSome) "expected warm overlay to reopen"
        let aliasSnap ← session.captureExcerpt defProfile
          { key := "ds-alias", context := "defctx", target := .fileLines "probe-alias.txt" 1 1 }
          { maxQueriesPerCodeBlock := 0 }
        check (aliasSnap.snapshot.text == "disk probe content" && (← session.overlayUri?).isNone)
          s!"symlink-colliding DocumentSession.captureExcerpt failed: {repr aliasSnap.snapshot.text}"
        discard <| session.analyze defProfile #[codeReq] { maxQueriesPerCodeBlock := 0 }
        let defSnap ← session.captureExcerpt defProfile
          { key := "ds-def", context := "defctx", target := .definition "line_zero" 0 }
          { maxQueriesPerCodeBlock := 0 }
        check (defSnap.snapshot.text == "line zero" && (← session.overlayUri?).isNone)
          s!"definition-colliding DocumentSession.captureExcerpt failed: {repr defSnap.snapshot.text}"
        -- Context mismatch rejected before touching server.
        check (← failsWith (session.captureExcerpt defProfile { nonColliding with context := "other" })
            (fun err => match err with | .invalidInput msg => msg.contains "must match the session profile context" | _ => false))
          "DocumentSession.captureExcerpt accepted mismatched context"
        -- Cancellation triggered inside profile.overlay during .definition must NOT destroy warm overlay.
        let (_, activeCancel?) ← session.analyze defProfile #[codeReq] { maxQueriesPerCodeBlock := 0 }
        let some activeCancel := activeCancel? | throw <| ClientError.protocol "missing ActiveAnalysis for cancel test"
        let some openBeforeCancel ← session.overlayUri?
          | throw <| ClientError.protocol "expected warm overlay before cancel test"
        let cancelTk ← Std.CancellationToken.new
        let cancelProf : ContextProfile := { defProfile with
          overlay := do
            cancelTk.cancel
            defProfile.overlay }
        check (← failsWith (session.captureExcerpt cancelProf
              { key := "ds-cancel-def", context := "defctx", target := .definition "line_zero" 0 }
              { maxQueriesPerCodeBlock := 0, cancel? := some cancelTk })
            (fun err => err matches .cancelled _))
          "expected cancelled .definition excerpt to fail with .cancelled"
        check ((← session.overlayUri?) == some openBeforeCancel)
          "cancelled .definition excerpt unexpectedly destroyed warm overlay"
        discard <| activeCancel.document.text
    -- 7. Colliding .symbol excerpt must re-resolve symbol after releasing synthetic warm overlay.
    let symFile := root / "sym_target.txt"
    IO.FS.writeFile symFile "WRONG\nNeedle\n"
    let symUri := (System.Uri.pathToUri (← IO.FS.realPath symFile) : String)
    let symProfile : ContextProfile := {
      key := "symctx", languageId := "mock"
      client := {
        command := "python3", args := #[server.toString], root
        initializationOptions := Json.mkObj [("mode", "analysis"), ("overlayAwareSymbol", symUri)] }
      overlay := AnalysisOverlay.static "sym_target.txt"
      collectDiagnostics := fun _ _ => pure { coverage := "mock", diagnostics := #[] } }
    Client.withSession symProfile.client fun client =>
      client.withDocumentSession fun session => do
        -- Synthetic overlay puts "Needle" on line 0, whereas disk has "WRONG" on line 0 and "Needle" on line 1.
        let synthReq : Request := {
          key := "synth-needle", context := "symctx", kind := .code, text := "Needle\nWRONG\n"
          origins := #[⟨"a.lean", 0, 0⟩, ⟨"a.lean", 1, 0⟩, ⟨"a.lean", 2, 0⟩] }
        discard <| session.analyze symProfile #[synthReq] { maxQueriesPerCodeBlock := 0 }
        -- Confirm the mock actually serves line 0 from the open synthetic overlay before release.
        let initialSym ← client.lookupSymbol "Needle" none 5000
        check (initialSym.range == range 0 0 0 6)
          s!"expected pre-release workspace/symbol to see synthetic overlay line 0, got: {repr initialSym.range}"
        let captured ← session.captureExcerpt symProfile
          { key := "sym-needle", context := "symctx", target := .symbol "Needle" none }
          { maxQueriesPerCodeBlock := 0 }
        check (captured.snapshot.text == "Needle" && captured.snapshot.range == range 1 0 1 6 &&
            (← session.overlayUri?).isNone)
          s!"colliding .symbol excerpt used synthetic overlay range on disk text: {repr (captured.snapshot.text, captured.snapshot.range)}"
  IO.println "Source excerpt validation and capture checks passed"

public def run (server : String) : EIO ClientError Unit := do
  sourceExcerptChecks server

end RosettaTestSuite.SourceExcerpts
