/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import TestSupport

open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace VersoRosettaTestSuite.EditorProjection

-- Editor projection primitive: PendingRequest.toRequest + projectSnapshotToEditor.
run_cmd do
  let env ← Lean.getEnv
  let opts ← Lean.getOptions
  let elabWithInfo (input : String) (fileName : String := "<input>") :=
    TestSupport.elabWithInfo env opts input fileName
  let collectHovers := TestSupport.collectHovers
  let customHoversAt (infoState : Lean.Elab.InfoState) (pos : String.Pos.Raw) : Array (Lean.Syntax × String) :=
    let all := infoState.trees.foldl (init := #[]) fun acc t => collectHovers infoState t acc
    all.filter fun (stx, _) =>
      match stx.getPos? true, stx.getTailPos? true with
      | some start, some stop => start ≤ pos && pos < stop
      | _, _ => false
  -- Custom Verso code block expander exercising pendingCodeRequest -> toRequest -> projectSnapshotToEditor.
  let editorFixture := String.intercalate "\n" [
    "open Lean Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual VersoRosetta Rosetta",
    "",
    "@[code_block]",
    "def projectedCode : CodeBlockExpanderOf CodeConfig",
    "  | config, contents => do",
    "    let pending ← pendingCodeRequest config contents",
    "    let req ← IO.ofExcept <| pending.toRequest (fun _ => .ok \"authored:///<editor>\")",
    "    let snap : RequestSnapshot := {",
    "      key := req.key, context := req.context, kind := req.kind, text := req.text",
    "      languageId := \"mock\", tokens := .ok #[",
    "        { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := \"keyword\", modifiers := #[\"declaration\", \"unknownMod\"] },",
    "        { range := ⟨⟨1, 0⟩, ⟨1, 2⟩⟩, tokenType := \"unknownCustomType\", modifiers := #[] },",
    "        { range := ⟨⟨1, 2⟩, ⟨1, 6⟩⟩, tokenType := \"function\", modifiers := #[\"definition\", \"readonly\"] }]",
    "      diagnostics := #[",
    "        { range := ⟨⟨1, 2⟩, ⟨1, 6⟩⟩, severity? := some .error",
    "          message := \"boom in /home/alice/secret/Book.thy:7:2\"",
    "          relatedInformation? := some #[{",
    "            location := { uri := \"file:///home/alice/secret/Helper.thy\", range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩ }",
    "            message := \"from /home/alice/secret/Helper.thy\" }] },",
    "        { range := ⟨⟨0, 1⟩, ⟨1, 3⟩⟩, severity? := some .warning, message := \"multiline warn\" },",
    "        { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, fullRange? := some ⟨⟨0, 0⟩, ⟨1, 6⟩⟩,",
    "          severity? := some .error, message := \"fullrange err\" },",
    "        { range := ⟨⟨0, 5⟩, ⟨1, 0⟩⟩, severity? := some .warning, message := \"newline diag\" },",
    "        { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, severity? := some .hint, message := \"hint msg\" }]",
    "      queries := #[",
    "        { range := ⟨⟨1, 2⟩, ⟨1, 6⟩⟩",
    "          hover := .ok (some ⟨\"markdown\", \"see `/home/alice/secret/Lib.thy`, [click](https://evil.example), and /home[/alice](https://docs.example)/Book.lean:12\"⟩)",
    "          definitions := .ok #[], localTargets := #[] },",
    "        { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩",
    "          hover := .ok (some ⟨\"plaintext\", \"val alpha\\n```fence```\\n\"⟩)",
    "          definitions := .ok #[], localTargets := #[] }] }",
    "    projectSnapshotToEditor req snap (← getRef)",
    "    ``(Block.other (Block.lspCode $(quote pending)) #[])",
    "",
    "#docs (Genre.Manual) projectedDoc \"Editor projection\" :=",
    ":::::::",
    "  ```projectedCode \"body\" (context := \"demo\")",
    "  alpha",
    "    βeta",
    "  ```",
    ":::::::",
    "",
    "-- 😀 emoji line + stale-snapshot + invalid-origins fallback check",
    "run_cmd do",
    "  let fileMap ← Lean.getFileMap",
    "  let srcIndex := EditorSourceIndex.ofString fileMap.source",
    "  let emojiReq : Request := {",
    "    key := \"emoji\", context := \"demo\", kind := .reference, text := \"emoji\"",
    "    origins := #[⟨\"authored:///<editor>\", 42, 6⟩] }",
    "  let emojiSnap : RequestSnapshot := {",
    "    key := \"emoji\", context := \"demo\", kind := .reference, text := \"emoji\"",
    "    languageId := \"mock\", tokens := .ok #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := \"variable\", modifiers := #[\"readonly\"] }]",
    "    diagnostics := #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, severity? := some .warning, message := \"emoji warn\" }]",
    "    queries := #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, hover := .ok (some ⟨\"plaintext\", \"emoji : T\"⟩), definitions := .ok #[], localTargets := #[] }] }",
    "  projectSnapshotToEditor emojiReq emojiSnap (← Lean.getRef) (some srcIndex)",
    "  -- Stale snapshot (mismatched text for same key/context) must emit neither diagnostics, hovers, nor semantic tokens.",
    "  let staleSnap : RequestSnapshot := {",
    "    emojiSnap with",
    "    text := \"prior\"",
    "    tokens := .ok #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := \"macro\", modifiers := #[] }]",
    "    diagnostics := #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, severity? := some .error, message := \"STALE MUST NOT APPEAR\" }]",
    "    queries := #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, hover := .ok (some ⟨\"plaintext\", \"STALE HOVER\"⟩), definitions := .ok #[], localTargets := #[] }] }",
    "  projectSnapshotToEditor emojiReq staleSnap (← Lean.getRef) (some srcIndex)",
    "  let badOriginsReq : Request := { emojiReq with origins := #[] }",
    "  let fallbackSnap : RequestSnapshot := {",
    "    emojiSnap with diagnostics := #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, severity? := some .warning, message := \"fallback warn\" }] }",
    "  projectSnapshotToEditor badOriginsReq fallbackSnap (← Lean.getRef) (some srcIndex)",
    ""]
  let (msgs, infoState, editorEnv) ← elabWithInfo editorFixture
  let msgList ← msgs.toList.mapM fun m => do
    return (m.severity, m.pos, m.endPos, ← m.data.toString)
  let hasMsg (sev : Lean.MessageSeverity) (line col endLine endCol : Nat) (needle : String) : Bool :=
    msgList.any fun (s, p, ep?, txt) =>
      s == sev && p == ⟨line, col⟩ && ep? == some ⟨endLine, endCol⟩ && txt.contains needle
  -- Line 37 (0-based) = 1-based line 38: "  alpha" (cols 2..7).
  -- Line 38 (0-based) = 1-based line 39: "    βeta" (cols 4..8).
  unless hasMsg .error 39 4 39 8 "[rosetta:demo] boom in Book.thy:7:2" &&
      hasMsg .error 39 4 39 8 "Note: from Helper.thy" do
    Lean.throwError m!"missing or misplaced sanitized error diagnostic; got: {repr msgList}"
  unless hasMsg .warning 38 3 39 5 "[rosetta:demo] multiline warn" do
    Lean.throwError m!"missing or misplaced multiline warning; got: {repr msgList}"
  unless hasMsg .error 38 2 39 8 "[rosetta:demo] fullrange err" do
    Lean.throwError m!"Editor projection did not prefer fullRange? for multiline error; got: {repr msgList}"
  unless hasMsg .warning 38 7 39 2 "[rosetta:demo] newline diag" do
    Lean.throwError m!"missing or misplaced newline-only diagnostic; got: {repr msgList}"
  unless hasMsg .information 38 2 38 7 "[rosetta:demo] hint msg" do
    Lean.throwError m!"missing or misplaced hint diagnostic; got: {repr msgList}"
  -- Line 42 (0-based) = 1-based line 43: "-- 😀 emoji line ..."
  -- "-- 😀 " is 6 UTF-16 code units (5 Unicode chars), so "emoji" is Unicode cols 5..10.
  unless hasMsg .warning 43 5 43 10 "[rosetta:demo] emoji warn" do
    Lean.throwError m!"missing or misplaced emoji-line warning; got: {repr msgList}"
  unless msgList.any (fun (s, _, _, txt) => s == .warning && txt.contains "[rosetta:demo] fallback warn") do
    Lean.throwError m!"missing invalid-origins fallback warning; got: {repr msgList}"
  unless msgList.all (fun (_, _, _, txt) => !txt.contains "/home/alice/" && !txt.contains "STALE MUST NOT APPEAR") do
    Lean.throwError m!"unsanitized host path or stale diagnostic leaked into editor message: {repr msgList}"
  let fileIndex := Rosetta.SourceIndex.ofString editorFixture
  let some (betaStart, betaStop) := fileIndex.byteRange? ⟨⟨38, 4⟩, ⟨38, 8⟩⟩
    | Lean.throwError "could not locate βeta byte range"
  let betaHovers := customHoversAt infoState ⟨betaStart⟩
  unless betaHovers.any (fun (stx, md) =>
      stx.getPos? true == some ⟨betaStart⟩ && stx.getTailPos? true == some ⟨betaStop⟩ &&
      md.contains "Lib.thy" && md.contains "Book.lean:12" &&
      !md.contains "/home/alice/" && !md.contains "/home" &&
      !md.contains "evil.example" && !md.contains "docs.example") do
    Lean.throwError m!"missing or unsanitized βeta CustomHover: {repr (betaHovers.map (·.2))}"
  let some (alphaStart, alphaStop) := fileIndex.byteRange? ⟨⟨37, 2⟩, ⟨37, 7⟩⟩
    | Lean.throwError "could not locate alpha byte range"
  let alphaHovers := customHoversAt infoState ⟨alphaStart⟩
  unless alphaHovers.any (fun (stx, md) =>
      stx.getPos? true == some ⟨alphaStart⟩ && stx.getTailPos? true == some ⟨alphaStop⟩ &&
      md.startsWith "````text\n" && md.contains "val alpha") do
    Lean.throwError m!"missing or improperly fenced alpha plaintext CustomHover: {repr (alphaHovers.map (·.2))}"
  let some (emojiStart, emojiStop) := fileIndex.byteRange? ⟨⟨42, 6⟩, ⟨42, 11⟩⟩
    | Lean.throwError "could not locate emoji byte range"
  let emojiHovers := customHoversAt infoState ⟨emojiStart⟩
  unless emojiHovers.any (fun (stx, md) =>
      stx.getPos? true == some ⟨emojiStart⟩ && stx.getTailPos? true == some ⟨emojiStop⟩ &&
      md.contains "emoji : T") && emojiHovers.all (fun (_, md) => !md.contains "STALE HOVER") do
    Lean.throwError m!"missing or stale emoji-line CustomHover: {repr (emojiHovers.map (·.2))}"
  -- Projected semantic tokens: exact byte ranges, modifier filtering, unknown type skip,
  -- no stale tokens, and Verso.Doc.addSemanticTokens merge splitting markupCodeBlock cleanly.
  let editorToks := VersoRosetta.Internal.editorSemanticTokens editorEnv
  let declMod : Lean.Lsp.SemanticTokenModifiers := {.declaration}
  let defReadonlyMod : Lean.Lsp.SemanticTokenModifiers := ({.definition} : Lean.Lsp.SemanticTokenModifiers) ∪ {.readonly}
  let readonlyMod : Lean.Lsp.SemanticTokenModifiers := {.readonly}
  let hasEditorTok (startByte stopByte : Nat) (ty : Lean.Lsp.SemanticTokenType)
      (mods : Lean.Lsp.SemanticTokenModifiers) : Bool :=
    editorToks.any fun t =>
      t.range.start == ⟨startByte⟩ && t.range.stop == ⟨stopByte⟩ &&
      t.type == ty && t.modifiers.toBits == mods.toBits
  unless editorToks.size == 3 &&
      hasEditorTok alphaStart alphaStop .keyword declMod &&
      hasEditorTok betaStart betaStop .function defReadonlyMod &&
      hasEditorTok emojiStart emojiStop .variable readonlyMod &&
      editorToks.all (fun t => t.type != .macro) do
    Lean.throwError m!"unexpected projected editor semantic tokens (size {editorToks.size})"
  let editorFileMap := Lean.FileMap.ofString editorFixture
  let codeBlockTy := Lean.Lsp.SemanticTokenType.markupCodeBlock.toNat
  -- Seed a response with Verso markupCodeBlock covering lines 37 ("  alpha", len 7) and 38 ("    βeta", len 8).
  let baseResp : Lean.Lsp.SemanticTokens := {
    data := #[37, 0, 7, codeBlockTy, 0, 1, 0, 8, codeBlockTy, 0] }
  let mergedFull := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap none editorEnv baseResp
  let decodeSemToks (data : Array Nat) : Array (Nat × Nat × Nat × Nat × Nat) := Id.run do
    let mut line := 0
    let mut col := 0
    let mut out := #[]
    for idx in [:data.size / 5] do
      let o := idx * 5
      let dl := data[o]!
      line := line + dl
      col := if dl == 0 then col + data[o + 1]! else data[o + 1]!
      out := out.push (line, col, data[o + 2]!, data[o + 3]!, data[o + 4]!)
    return out
  let fullDecoded := decodeSemToks mergedFull.data
  unless fullDecoded == #[
      (37, 0, 2, codeBlockTy, 0),
      (37, 2, 5, Lean.Lsp.SemanticTokenType.keyword.toNat, declMod.toBits),
      (38, 0, 4, codeBlockTy, 0),
      (38, 4, 4, Lean.Lsp.SemanticTokenType.function.toNat, defReadonlyMod.toBits),
      (42, 6, 5, Lean.Lsp.SemanticTokenType.variable.toNat, readonlyMod.toBits)] do
    Lean.throwError m!"unexpected merged full semantic tokens: {repr fullDecoded}"
  -- Range merge covering only line 38 must include βeta and exclude alpha (line 37) and emoji (line 42).
  let mergedRange := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨38, 0⟩, ⟨39, 0⟩⟩) editorEnv { data := #[38, 0, 8, codeBlockTy, 0] }
  let rangeDecoded := decodeSemToks mergedRange.data
  unless rangeDecoded == #[
      (38, 0, 4, codeBlockTy, 0),
      (38, 4, 4, Lean.Lsp.SemanticTokenType.function.toNat, defReadonlyMod.toBits)] do
    Lean.throwError m!"unexpected merged range semantic tokens: {repr rangeDecoded}"
  -- Narrow sub-line range inside `βeta` (cols 5..7) preserves the whole boundary token even when
  -- Lean's native range response is empty; exact prefix range (cols 0..4) does not paint over `βeta`;
  -- oversized/reversed/empty ranges clamp cleanly against line lengths instead of bleeding onto the next line.
  let mergedInner := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨38, 5⟩, ⟨38, 7⟩⟩) editorEnv { data := #[] }
  unless decodeSemToks mergedInner.data == #[
      (38, 4, 4, Lean.Lsp.SemanticTokenType.function.toNat, defReadonlyMod.toBits)] do
    Lean.throwError m!"narrow interior range omitted whole boundary token: {repr (decodeSemToks mergedInner.data)}"
  let mergedPrefix := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨38, 0⟩, ⟨38, 4⟩⟩) editorEnv { data := #[38, 0, 8, codeBlockTy, 0] }
  unless decodeSemToks mergedPrefix.data == #[(38, 0, 4, codeBlockTy, 0)] do
    Lean.throwError m!"narrow prefix range leaked markup over later Rosetta token: {repr (decodeSemToks mergedPrefix.data)}"
  let mergedEmpty := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨38, 5⟩, ⟨38, 5⟩⟩) editorEnv { data := #[38, 0, 8, codeBlockTy, 0] }
  unless mergedEmpty.data.isEmpty do
    Lean.throwError m!"empty range emitted tokens: {repr mergedEmpty.data}"
  -- Line 37 (`  alpha`) has length 7: oversized columns clamp to col 7 (never jumping to line 38).
  for r in (#[⟨⟨37, 7⟩, ⟨37, 10⟩⟩, ⟨⟨38, 0⟩, ⟨37, 10⟩⟩] : Array Lean.Lsp.Range) do
    let mergedClamped := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
      (some r) editorEnv { data := #[38, 0, 8, codeBlockTy, 0] }
    unless mergedClamped.data.isEmpty do
      Lean.throwError m!"oversized/reversed clamped range leaked tokens: {repr (decodeSemToks mergedClamped.data)}"
  let mergedClampedCross := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨37, 10⟩, ⟨38, 5⟩⟩) editorEnv { data := #[37, 0, 7, codeBlockTy, 0, 1, 0, 8, codeBlockTy, 0] }
  unless decodeSemToks mergedClampedCross.data == #[
      (38, 0, 4, codeBlockTy, 0),
      (38, 4, 4, Lean.Lsp.SemanticTokenType.function.toNat, defReadonlyMod.toBits)] do
    Lean.throwError m!"oversized start crossing to line 38 mismatch: {repr (decodeSemToks mergedClampedCross.data)}"
  -- Clamped range on a line with no Rosetta tokens (line 36, before Rosetta line 37) must still filter out later lines.
  let mergedClampedNoRosetta := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨36, 0⟩, ⟨36, 99⟩⟩) editorEnv { data := #[36, 0, 5, codeBlockTy, 0, 1, 0, 7, codeBlockTy, 0] }
  unless decodeSemToks mergedClampedNoRosetta.data == #[(36, 0, 5, codeBlockTy, 0)] do
    Lean.throwError m!"clamped range without Rosetta tokens leaked later lines: {repr (decodeSemToks mergedClampedNoRosetta.data)}"
  -- Authored-to-request-local cursor mapping (`Internal.authoredToRequestPosition?`).
  let invSource := "-- header\n    ```lspCode\n    😀def foo := 1\n    ```\n"
  let invFileMap := Lean.FileMap.ofString invSource
  let invReq : Rosetta.Request := {
    key := "inv", context := "c", kind := .code, text := "😀def foo := 1\n"
    origins := #[⟨"authored:///<inv>", 2, 4⟩, ⟨"authored:///<inv>", 3, 4⟩] }
  let invRef : Rosetta.Request := {
    key := "inv-ref", context := "c", kind := .reference, text := "foo"
    origins := #[⟨"authored:///<inv>", 0, 3⟩] }
  unless VersoRosetta.Internal.authoredToRequestPosition? invFileMap invReq ⟨2, 4⟩ == some ⟨0, 0⟩ &&
      VersoRosetta.Internal.authoredToRequestPosition? invFileMap invReq ⟨2, 6⟩ == some ⟨0, 2⟩ &&
      VersoRosetta.Internal.authoredToRequestPosition? invFileMap invReq ⟨2, 17⟩ == some ⟨0, 13⟩ do
    Lean.throwError "authoredToRequestPosition? failed on valid indented Unicode code line"
  -- Reject leading indentation, opening fence, closing fence (empty trailing line), line end, surrogate interior, OOB.
  for badPos in (#[⟨1, 4⟩, ⟨2, 3⟩, ⟨2, 5⟩, ⟨2, 18⟩, ⟨2, 99⟩, ⟨3, 4⟩, ⟨9, 0⟩] : Array Lean.Lsp.Position) do
    unless (VersoRosetta.Internal.authoredToRequestPosition? invFileMap invReq badPos).isNone do
      Lean.throwError m!"authoredToRequestPosition? accepted invalid position {repr badPos}"
  -- Inline reference rejects delimiter before start and closing backtick at `origin.character + len`.
  unless VersoRosetta.Internal.authoredToRequestPosition? invFileMap invRef ⟨0, 3⟩ == some ⟨0, 0⟩ &&
      VersoRosetta.Internal.authoredToRequestPosition? invFileMap invRef ⟨0, 5⟩ == some ⟨0, 2⟩ &&
      (VersoRosetta.Internal.authoredToRequestPosition? invFileMap invRef ⟨0, 2⟩).isNone &&
      (VersoRosetta.Internal.authoredToRequestPosition? invFileMap invRef ⟨0, 6⟩).isNone do
    Lean.throwError "authoredToRequestPosition? failed inline reference boundary checks"
  -- Surviving bare CR suppresses authored-to-request cursor mapping at or after the CR.
  let crFileMap := Lean.FileMap.ofString "-- before\rcr\n    😀def foo := 1\n"
  let crReq : Rosetta.Request := {
    key := "cr-inv", context := "c", kind := .code, text := "😀def foo := 1\n"
    origins := #[⟨"authored:///<cr>", 1, 4⟩, ⟨"authored:///<cr>", 2, 4⟩] }
  unless (VersoRosetta.Internal.authoredToRequestPosition? crFileMap crReq ⟨1, 6⟩).isNone do
    Lean.throwError "authoredToRequestPosition? accepted position after surviving bare CR"
  -- Surviving bare CR in FileMap.source suppresses affected spans (diagnostics, CustomHover, and semantic tokens).
  for prefixCr in #["-- before\rcr\n", "-- before\r\r\n-- cr\n"] do
    let (crMsgs, crInfo, crEnv) ← elabWithInfo (prefixCr ++ editorFixture)
    unless crMsgs.toList.isEmpty do
      let crTexts ← crMsgs.toList.mapM (·.data.toString)
      Lean.throwError m!"surviving bare CR ({repr prefixCr}) emitted shifted diagnostics: {repr crTexts}"
    let crHovers := crInfo.trees.foldl (init := #[]) fun acc t => collectHovers crInfo t acc
    unless crHovers.all (fun (_, md) => !md.contains "Lib.thy" && !md.contains "val alpha" && !md.contains "emoji : T") do
      Lean.throwError m!"surviving bare CR ({repr prefixCr}) emitted shifted CustomHover leaves"
    unless (VersoRosetta.Internal.editorSemanticTokens crEnv).isEmpty do
      Lean.throwError m!"surviving bare CR ({repr prefixCr}) emitted shifted semantic tokens"
  -- Wide fullRange? crossing a later bare CR falls back to safe narrow range, and semantic tokens
  -- before the bare CR are kept while tokens after the bare CR are suppressed.
  let crWideBuf := "alpha\n\rbeta\n"
  let crWideCtx : Lean.Elab.Command.Context := {
    fileName := "<cr-wide>", fileMap := Lean.FileMap.ofString crWideBuf, snap? := none, cancelTk? := none }
  let crWideReq : Rosetta.Request := {
    key := "wide", context := "demo", kind := .code, text := "alpha\nbeta"
    origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 2, 0⟩] }
  let crWideSnap : Rosetta.RequestSnapshot := {
    key := "wide", context := "demo", kind := .code, text := "alpha\nbeta"
    languageId := "mock", queries := #[]
    tokens := .ok #[
      { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := "keyword", modifiers := #[] },
      { range := ⟨⟨1, 0⟩, ⟨1, 4⟩⟩, tokenType := "variable", modifiers := #[] }]
    diagnostics := #[{
      range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, fullRange? := some ⟨⟨0, 0⟩, ⟨1, 4⟩⟩
      severity? := some .error, message := "narrow safe diag" }] }
  let (_, stCrWide) ← ((Lean.Elab.Command.liftCoreM <|
      VersoRosetta.projectSnapshotToEditor crWideReq crWideSnap Lean.Syntax.missing).run crWideCtx).run
    (Lean.Elab.Command.mkState env {} (← Lean.getOptions))
  let crWideMsgs ← stCrWide.messages.toList.mapM fun m => return (m.pos, m.endPos, ← m.data.toString)
  unless crWideMsgs.any (fun (p, ep?, t) => p == ⟨1, 0⟩ && ep? == some ⟨1, 5⟩ && t.contains "narrow safe diag") do
    Lean.throwError m!"wide fullRange? crossing bare CR hid safe narrow diagnostic range: {repr crWideMsgs}"
  let crWideToks := VersoRosetta.Internal.editorSemanticTokens stCrWide.env
  unless crWideToks.size == 1 && crWideToks[0]?.any (fun t =>
      t.range.start == ⟨0⟩ && t.range.stop == ⟨5⟩ && t.type == .keyword) do
    Lean.throwError m!"bare CR semantic token boundary mismatch (expected only pre-CR keyword, got {crWideToks.size})"


end VersoRosettaTestSuite.EditorProjection
