/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import RosettaProverProfiles
import TestSupport

open Lean Rosetta Verso Verso.Doc Verso.Genre.Manual VersoRosetta
open TestSupport (check)

namespace VersoRosettaTestSuite.LiveE2E

private def runIncrementalDocLiveTests (hoverRoot : System.FilePath)
    (initDoc : Rosetta.OwnedDocument) : IO Unit := do
  let findLine (docText needle : String) : IO Nat := do
    let rec go (i : Nat) : List String → IO Nat
      | [] => throw (IO.userError s!"needle {repr needle} not found in #doc fixture")
      | l :: ls => if l.contains needle then pure i else go (i + 1) ls
    go 0 (docText.splitOn "\n")
  let mkIncDoc (intro b2? : Option String) (trailing : String) : String :=
    String.intercalate "\n" ([
      "import VersoManual",
      "import VersoRosetta",
      "import RosettaProverProfiles",
      "open Verso Verso.Doc Verso.Genre Verso.Genre.Manual VersoRosetta Rosetta",
      "set_option rosetta.live true",
      s!"run_cmd VersoRosetta.registerLiveProfile \"e2e-inc-doc\" (Rosetta.ProverProfiles.leanProfile · \{",
      s!"    client := \{ command := \"lean\", args := #[\"--server\"], root := {repr hoverRoot.toString}, timeoutMs := 60000 }",
      "    document? := some \"_RosettaE2EIncDoc.lean\"",
      "    preamble := \"open Nat\" })",
      "#doc (Manual) \"Incremental Live Doc\" =>",
      "",
      intro.getD "Intro paragraph.",
      "",
      "```lspCode \"b1\" (context := \"e2e-inc-doc\")",
      "def step (n : Nat) : Nat := succ n",
      "```"] ++
      (match b2? with
      | some b2 => [
        "",
        "```lspCode \"b2\" (context := \"e2e-inc-doc\")",
        b2,
        "```"]
      | none => []) ++ [
      "",
      trailing,
      ""])
  let stepDoc (doc : Rosetta.OwnedDocument) (text : String) (label : String) : IO Rosetta.OwnedDocument := do
    let next ← IO.ofExcept <| (← (doc.change text).toBaseIO).mapError toString
    let diag ← IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics next.toDocument 60000 none).toBaseIO).mapError toString
    check diag.diagnostics.isEmpty
      s!"#doc live E2E ({label}) emitted diagnostics: {repr (diag.diagnostics.map (·.message))}"
    return next
  let b2Orig := "theorem checkStep : step 1 = 2 := rfl"
  let b2Edit := "theorem checkStep : step 2 = 3 := rfl"
  -- (1) Initial `#doc`: both blocks serve live hovers.
  let v1Text := mkIncDoc (some "Intro paragraph.") (some b2Orig) "Trailing paragraph."
  let d1 ← stepDoc initDoc v1Text "initial"
  let lB1 ← findLine v1Text "def step"
  let lB2 ← findLine v1Text "theorem checkStep"
  let h1Nat ← IO.ofExcept <| (← (d1.hover ⟨lB1, 14⟩ 60000).toBaseIO).mapError toString
  let h1Rfl ← IO.ofExcept <| (← (d1.hover ⟨lB2, 35⟩ 60000).toBaseIO).mapError toString
  check (h1Nat.any (·.text.contains "Nat") && h1Rfl.any (·.text.contains "rfl"))
    s!"#doc initial hovers failed: nat={repr (h1Nat.map (·.text))}, rfl={repr (h1Rfl.map (·.text))}"
  -- (2) Prose edit above `b1`: LiveChain preserves both blocks & hovers cleanly.
  let v2Text := mkIncDoc (some "Updated intro paragraph.") (some b2Orig) "Trailing paragraph."
  let d2 ← stepDoc d1 v2Text "prose-above"
  let h2Nat ← IO.ofExcept <| (← (d2.hover ⟨lB1, 14⟩ 60000).toBaseIO).mapError toString
  let h2Rfl ← IO.ofExcept <| (← (d2.hover ⟨lB2, 35⟩ 60000).toBaseIO).mapError toString
  check (h2Nat.any (·.text.contains "Nat") && h2Rfl.any (·.text.contains "rfl"))
    s!"#doc prose-above hovers failed: nat={repr (h2Nat.map (·.text))}, rfl={repr (h2Rfl.map (·.text))}"
  -- (3) Code edit on `b2` followed by `Ctrl+Z` undo: LiveChain evicted old `[b1, b2]` on edit,
  -- so undo goes through normal `didChange` and restores hovers immediately.
  let v3Text := mkIncDoc (some "Updated intro paragraph.") (some b2Edit) "Trailing paragraph."
  let d3 ← stepDoc d2 v3Text "edit-b2"
  let h3Rfl ← IO.ofExcept <| (← (d3.hover ⟨lB2, 35⟩ 60000).toBaseIO).mapError toString
  check (h3Rfl.any (·.text.contains "rfl"))
    s!"#doc edited b2 hover failed: {repr (h3Rfl.map (·.text))}"
  let d4 ← stepDoc d3 v2Text "undo-b2"
  let h4Nat ← IO.ofExcept <| (← (d4.hover ⟨lB1, 14⟩ 60000).toBaseIO).mapError toString
  let h4Rfl ← IO.ofExcept <| (← (d4.hover ⟨lB2, 35⟩ 60000).toBaseIO).mapError toString
  check (h4Nat.any (·.text.contains "Nat") && h4Rfl.any (·.text.contains "rfl"))
    s!"#doc Ctrl+Z undo did not keep hovers live: nat={repr (h4Nat.map (·.text))}, rfl={repr (h4Rfl.map (·.text))}"
  -- (4) Prose edit below `b2`: Lean reuses `b1` & `b2` snapshots directly; hovers remain live.
  let v5Text := mkIncDoc (some "Updated intro paragraph.") (some b2Orig) "Updated trailing paragraph."
  let d5 ← stepDoc d4 v5Text "prose-below"
  let h5Nat ← IO.ofExcept <| (← (d5.hover ⟨lB1, 14⟩ 60000).toBaseIO).mapError toString
  let h5Rfl ← IO.ofExcept <| (← (d5.hover ⟨lB2, 35⟩ 60000).toBaseIO).mapError toString
  check (h5Nat.any (·.text.contains "Nat") && h5Rfl.any (·.text.contains "rfl"))
    s!"#doc prose-below hovers failed: nat={repr (h5Nat.map (·.text))}, rfl={repr (h5Rfl.map (·.text))}"
  -- (5) Deleting trailing block `b2` while keeping trailing prose: Lean reuses `b1`'s snapshot
  -- without calling Rosetta; read-only hover degrades safely instead of querying mismatched `[b1, b2]`.
  let v6Text := mkIncDoc (some "Updated intro paragraph.") none "Updated trailing paragraph."
  let d6 ← stepDoc d5 v6Text "delete-b2"
  let h6Nat ← IO.ofExcept <| (← (d6.hover ⟨lB1, 14⟩ 60000).toBaseIO).mapError toString
  check (!(h6Nat.any (·.text.contains "Nat")))
    s!"#doc trailing-block deletion queried mismatched [b1, b2] overlay: {repr (h6Nat.map (·.text))}"
  -- (6) Full `module` `#doc` with `set_option rosetta.live true`, `meta import RosettaProverProfiles`,
  -- custom `public meta` `@[code_block]` + `@[directive]` using `pendingCodeRequest`,
  -- `projectLivePendingRequest`, and `withDeferredLiveProjections`, plus live hover & semantic tokens.
  let modDocText := String.intercalate "\n" [
    "module",
    "public import VersoManual",
    "public import VersoRosetta",
    "meta import RosettaProverProfiles",
    "public section",
    "open Verso Verso.Doc Verso.Doc.Elab Verso.Genre Verso.Genre.Manual VersoRosetta Rosetta",
    "set_option rosetta.live true",
    s!"run_cmd VersoRosetta.registerLiveProfile \"e2e-mod-doc\" (Rosetta.ProverProfiles.leanProfile · \{",
    s!"    client := \{ command := \"lean\", args := #[\"--server\"], root := {repr hoverRoot.toString}, timeoutMs := 60000 }",
    "    document? := some \"_RosettaE2EModDoc.lean\"",
    "    preamble := \"open Nat\" })",
    "@[code_block]",
    "public meta def modCustomBlock : CodeBlockExpanderOf CodeConfig",
    "  | config, contents => do",
    "    let req ← pendingCodeRequest config contents",
    "    projectLivePendingRequest req (← Lean.getRef)",
    "    ``(Block.other (Block.lspCode $(Lean.quote req)) #[])",
    "@[directive]",
    "public meta def modTxWrap : DirectiveExpanderOf Unit",
    "  | (), blocks => do",
    "    let some elaborated ← VersoRosetta.withDeferredLiveProjections do",
    "      return some (← blocks.mapM elabBlock)",
    "      | ``(Block.concat #[])",
    "    ``(Block.concat #[$elaborated,*])",
    "#doc (Manual) \"Module Live Doc\" =>",
    "",
    ":::modTxWrap",
    "```modCustomBlock \"m1\" (context := \"e2e-mod-doc\")",
    "def modStep (n : Nat) : Nat := succ n",
    "```",
    "",
    "```lspCode \"m2\" (context := \"e2e-mod-doc\")",
    "theorem checkModStep : modStep 1 = 2 := rfl",
    "```",
    ":::",
    "",
    "Ref: {lspRef \"mr1\" (context := \"e2e-mod-doc\")}[`modStep`].",
    ""]
  let dMod ← stepDoc d6 modDocText "module-doc"
  let lM1 ← findLine modDocText "def modStep"
  let lM2 ← findLine modDocText "theorem checkModStep"
  let hModNat ← IO.ofExcept <| (← (dMod.hover ⟨lM1, 17⟩ 60000).toBaseIO).mapError toString
  let hModRfl ← IO.ofExcept <| (← (dMod.hover ⟨lM2, 41⟩ 60000).toBaseIO).mapError toString
  check (hModNat.any (·.text.contains "Nat") && hModRfl.any (·.text.contains "rfl"))
    s!"module #doc live hovers failed: nat={repr (hModNat.map (·.text))}, rfl={repr (hModRfl.map (·.text))}"
  let modSemToks ← IO.ofExcept <| (← (dMod.semanticTokens (timeoutMs := 60000)).toBaseIO).mapError toString
  let hasModDefKw := modSemToks.any fun span =>
    span.tokenType == "keyword" && span.range == ⟨⟨lM1, 0⟩, ⟨lM1, 3⟩⟩
  let hasModThmKw := modSemToks.any fun span =>
    span.tokenType == "keyword" && span.range == ⟨⟨lM2, 0⟩, ⟨lM2, 7⟩⟩
  check (hasModDefKw && hasModThmKw)
    s!"module #doc missing live keyword semantic tokens on lines {lM1} (0..3) and {lM2} (0..7): {repr ((modSemToks.filter fun s => s.range.start.line == lM1 || s.range.start.line == lM2).map fun s => (s.tokenType, s.range.start.line, s.range.start.character, s.range.end.character))}"


def run : IO Unit := do
  -- End-to-end live Lean LSP semanticTokens/full, semanticTokens/range (including Rosetta before
  -- native ```lean with mid-line ends, oversized UTF-16 columns, surrogate-interior bounds,
  -- later-command projection onto an earlier line, native-only ranges), and didChange shift check.
  IO.FS.withTempDir fun semTmp => do
    let semRoot ← IO.FS.realPath semTmp
    let versoRoot ← IO.FS.realPath "."
    let mkManual (extraPrefix bodyLine : String) : String := String.intercalate "\n" [
      "import VersoManual",
      "import VersoRosetta",
      "import RosettaProverProfiles",
      "open Verso Verso.Doc Verso.Genre Verso.Genre.Manual Verso.Genre.Manual.InlineLean VersoRosetta Rosetta",
      "set_option rosetta.live true",
      s!"run_cmd VersoRosetta.registerLiveProfile \"e2e-semtok\" (Rosetta.ProverProfiles.leanProfile · \{",
      s!"    client := \{ command := \"lean\", args := #[\"--server\"], root := {repr semRoot.toString}, timeoutMs := 60000 }",
      "    document? := some \"_RosettaE2ESemTok.lean\"",
      "    preamble := \"open Nat\" })",
      "-- 😀 emoji marker",
      "#docs (Genre.Manual) e2eDoc \"Live Semantic Tokens E2E\" :=",
      ":::::::",
      extraPrefix ++ "```lspCode \"defs\" (context := \"e2e-semtok\")",
      "def step (n : Nat) : Nat := succ n",
      bodyLine,
      "```",
      "",
      "```lean",
      "theorem nativeLean (k : Nat) : k = k := rfl",
      "```",
      ":::::::",
      "run_cmd do",
      "  let req : Request := { key := \"late-emoji\", context := \"e2e-semtok\", kind := .reference, text := \"😀\", origins := #[⟨\"authored:///<e2e>\", 9, 3⟩] }",
      "  let snap : RequestSnapshot := { key := req.key, context := req.context, kind := req.kind, text := req.text, languageId := \"mock\", tokens := .ok #[{ range := ⟨⟨0, 0⟩, ⟨0, 2⟩⟩, tokenType := \"macro\", modifiers := #[] }], diagnostics := #[], queries := #[] }",
      "  projectSnapshotToEditor req snap (← Lean.getRef)",
      ""]
    let v1 := mkManual "" "theorem ok : True := by sorry"
    let v2 := mkManual "Intro line.\n\n" "theorem ok : True := by trivial"
    let client ← IO.ofExcept <| (← (Rosetta.Client.start {
      command := "lake", args := #["env", "lean", "--server"], root := versoRoot.toString
      timeoutMs := 60000, closeTimeoutMs := 5000 }).toBaseIO).mapError toString
    try
      let docUri := System.Uri.pathToUri (versoRoot / "examples/LiveLeanManual.lean")
      let doc ← IO.ofExcept <| (← (client.openDocument docUri "lean4" v1).toBaseIO).mapError toString
      -- Cold-start request before diagnostics finish must succeed (partial or full) without error,
      -- and the refreshed full request after elaboration completes must contain all live tokens.
      discard <| IO.ofExcept <| (← (doc.semanticTokens (timeoutMs := 60000)).toBaseIO).mapError toString
      let diagEv ← IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics doc.toDocument 60000 none).toBaseIO).mapError toString
      let full1 ← IO.ofExcept <| (← (doc.semanticTokens (timeoutMs := 60000)).toBaseIO).mapError toString
      let hasSpan (spans : Array Rosetta.SemanticSpan) (line c0 c1 : Nat) (ty : String) : Bool :=
        spans.any fun s => s.range == ⟨⟨line, c0⟩, ⟨line, c1⟩⟩ && s.tokenType == ty
      let fmtSpans (spans : Array Rosetta.SemanticSpan) : String :=
        String.intercalate ", " <| (spans.filter (·.range.start.line ≥ 9)).toList.map fun s =>
          s!"({s.range.start.line}:{s.range.start.character}-{s.range.end.character} {s.tokenType})"
      let fmtDiags (ds : Array Lsp.Diagnostic) : String :=
        String.intercalate "; " <| ds.toList.map fun d => s!"L{d.range.start.line}: {d.message}"
      -- Line 9: `-- 😀 emoji marker` (token projected by later `run_cmd` at UTF-16 cols 3..5)
      -- Line 13: live ```lspCode `def step (n : Nat) : Nat := succ n`
      -- Line 14: live ```lspCode `theorem ok : True := by sorry`
      -- Line 18: native ```lean `theorem nativeLean (k : Nat) : k = k := rfl`
      check (hasSpan full1 18 0 7 "keyword" && hasSpan full1 18 20 21 "variable")
        s!"native ```lean semantic tokens disturbed by VersoRosetta handler; diags=[{fmtDiags diagEv.diagnostics}]"
      check (hasSpan full1 9 3 5 "macro" && hasSpan full1 13 0 3 "keyword" &&
          hasSpan full1 13 10 11 "variable" && hasSpan full1 13 33 34 "variable" &&
          hasSpan full1 14 0 7 "keyword" && hasSpan full1 14 21 23 "keyword" &&
          hasSpan full1 14 24 29 "leanSorryLike")
        s!"missing live Rosetta semantic tokens in textDocument/semanticTokens/full; spans=[{fmtSpans full1}]; diags=[{fmtDiags diagEv.diagnostics}]"
      let v1Lines := (v1.splitOn "\n").toArray
      let clampPos (p : Lsp.Position) : Lsp.Position :=
        let lineCount := max 1 v1Lines.size
        if p.line ≥ lineCount then
          let last := lineCount - 1
          let s := v1Lines[last]?.getD ""
          let len := s.foldl (init := 0) fun acc c => acc + if c.toNat ≥ 0x10000 then 2 else 1
          ⟨last, len⟩
        else
          let s := v1Lines[p.line]?.getD ""
          let len := s.foldl (init := 0) fun acc c => acc + if c.toNat ≥ 0x10000 then 2 else 1
          ⟨p.line, min p.character len⟩
      let expectedSlice (r : Lsp.Range) : Array Rosetta.SemanticSpan :=
        let sPos := clampPos r.start
        let ePos := clampPos r.end
        if compare sPos ePos != .lt then #[]
        else full1.filter fun s =>
          compare s.range.start ePos == .lt && compare sPos s.range.end == .lt
      -- Verify sub-line, multi-line, mid-line-end-into-native-lean, oversized-column,
      -- reversed, surrogate-interior, later-command, and native-only ranges all match
      -- the exact intersecting slice of `semanticTokens/full`.
      for r in (#[
          ⟨⟨13, 0⟩, ⟨15, 0⟩⟩,
          ⟨⟨13, 1⟩, ⟨13, 2⟩⟩,
          ⟨⟨13, 0⟩, ⟨13, 3⟩⟩,
          ⟨⟨13, 3⟩, ⟨13, 10⟩⟩,
          ⟨⟨13, 4⟩, ⟨13, 8⟩⟩,
          ⟨⟨13, 2⟩, ⟨13, 11⟩⟩,
          ⟨⟨13, 10⟩, ⟨13, 11⟩⟩,
          ⟨⟨13, 2⟩, ⟨14, 10⟩⟩,
          ⟨⟨13, 0⟩, ⟨13, 0⟩⟩,
          -- Rosetta block before native ```lean ending mid-line inside native Lean (col 10):
          ⟨⟨13, 0⟩, ⟨18, 10⟩⟩,
          ⟨⟨13, 2⟩, ⟨18, 10⟩⟩,
          -- Native-only ranges (full-line and narrow mid-line on fence line 12 and native ```lean line 18):
          ⟨⟨18, 0⟩, ⟨19, 0⟩⟩,
          ⟨⟨12, 4⟩, ⟨12, 5⟩⟩,
          ⟨⟨18, 0⟩, ⟨18, 10⟩⟩,
          -- Oversized UTF-16 columns on fence line 12 (before line 13 `def`), including
          -- clamped ranges on lines with no Rosetta tokens (`(12,0)..(12,99)`, `(11,99)..(12,5)`, `(12,99)..(13,0)`):
          ⟨⟨12, 0⟩, ⟨12, 99⟩⟩,
          ⟨⟨11, 99⟩, ⟨12, 5⟩⟩,
          ⟨⟨12, 99⟩, ⟨13, 0⟩⟩,
          ⟨⟨12, 99⟩, ⟨12, 105⟩⟩,
          ⟨⟨13, 0⟩, ⟨12, 99⟩⟩,
          ⟨⟨12, 99⟩, ⟨13, 1⟩⟩,
          -- Later-command projection onto earlier line 9 + surrogate-interior range on `😀` [3, 5):
          ⟨⟨9, 0⟩, ⟨10, 0⟩⟩,
          ⟨⟨9, 4⟩, ⟨9, 5⟩⟩] : Array Lsp.Range) do
        let got ← IO.ofExcept <| (← (doc.semanticTokens (range? := some r) (timeoutMs := 60000)).toBaseIO).mapError toString
        let want := expectedSlice r
        let same := got.size == want.size && (got.zip want).all fun (a, b) =>
          a.range == b.range && a.tokenType == b.tokenType && a.modifiers == b.modifiers
        check same
          s!"range ({r.start.line},{r.start.character})..({r.end.line},{r.end.character}) diverged from full slice:\n  got:  [{fmtSpans got}]\n  want: [{fmtSpans want}]"
      let doc2 ← IO.ofExcept <| (← (doc.change v2).toBaseIO).mapError toString
      let diagEv2 ← IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics doc2.toDocument 60000 none).toBaseIO).mapError toString
      let full2 ← IO.ofExcept <| (← (doc2.semanticTokens (timeoutMs := 60000)).toBaseIO).mapError toString
      -- Shifted +2 lines (15 and 16), and `sorry` replaced by `trivial` (no leanSorryLike).
      check (hasSpan full2 15 0 3 "keyword" && hasSpan full2 15 10 11 "variable" &&
          hasSpan full2 16 0 7 "keyword" && !full2.any (·.tokenType == "leanSorryLike") &&
          !hasSpan full2 13 0 3 "keyword")
        s!"live semantic tokens did not shift/update cleanly after didChange; spans=[{fmtSpans full2}]; diags=[{fmtDiags diagEv2.diagnostics}]"
    finally
      let report ← client.close
      check report.complete s!"live semantic tokens LSP server close incomplete: {repr report.errors}"
  -- End-to-end live Lean LSP on-demand `textDocument/hover` regressions:
  -- (1) Lean top-level constants (`Nat`, `succ`, `step`, `rfl`) in earlier and later ```lspCode blocks
  --     with default `maxQueriesPerCodeBlock := 0`,
  -- (2) tokenless Rocq-style prover (no `semanticTokensProvider`, 0 eager hover RPCs, sanitized Markdown),
  -- (3) native ```lean hover + explicit `CustomHover` preservation and fence/indentation rejection,
  -- (4) undo-through-prefix-cache (`A -> A+B -> undo B`) falls back instead of querying mismatched `A+B`,
  -- (5) cancellation (`$/cancelRequest`) aborts slow foreign hover promptly and propagates on the wire.
  IO.FS.withTempDir fun hoverTmp => do
    let hoverRoot ← IO.FS.realPath hoverTmp
    let versoRoot ← IO.FS.realPath "."
    let mockLsp ← TestSupport.mockLspPath
    let proxyScript ← TestSupport.leanCancelFilterPath
    let tokenlessLog := hoverRoot / "tokenless_hovers.log"
    let slowStarted := hoverRoot / "slow_started"
    let slowCancelled := hoverRoot / "slow_cancelled"
    let mkHoverDoc (block1Line : String) (includeBlock2 : Bool) : String := String.intercalate "\n" ([
      "import VersoManual",
      "import VersoRosetta",
      "import RosettaProverProfiles",
      "open Verso Verso.Doc Verso.Genre Verso.Genre.Manual Verso.Genre.Manual.InlineLean VersoRosetta Rosetta",
      "set_option rosetta.live true",
      s!"run_cmd VersoRosetta.registerLiveProfile \"e2e-hover-lean\" (Rosetta.ProverProfiles.leanProfile · \{",
      s!"    client := \{ command := \"lean\", args := #[\"--server\"], root := {repr hoverRoot.toString}, timeoutMs := 60000 }",
      "    document? := some \"_RosettaE2EHover.lean\"",
      "    preamble := \"open Nat\" })",
      "run_cmd VersoRosetta.registerLiveProfile \"e2e-hover-tokenless\" (fun k => pure {",
      "    key := k, languageId := \"rocq\",",
      s!"    client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"tokenless\"], root := {repr hoverRoot.toString}, env := #[(\"ROSETTA_TOKENLESS_LOG\", some {repr tokenlessLog.toString})], timeoutMs := 15000 },",
      "    overlay := Rosetta.AnalysisOverlay.static \"Tokenless.v\",",
      "    collectDiagnostics := fun doc cancel? => do",
      "      discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 cancel?",
      "      return { coverage := \"tokenless\", diagnostics := #[] } })",
      "run_cmd VersoRosetta.registerLiveProfile \"e2e-hover-slow\" (fun k => pure {",
      "    key := k, languageId := \"mock-slow\",",
      s!"    client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"slow_hover\"], root := {repr hoverRoot.toString}, env := #[(\"ROSETTA_SLOW_STARTED\", some {repr slowStarted.toString}), (\"ROSETTA_SLOW_CANCELLED\", some {repr slowCancelled.toString})], timeoutMs := 15000 },",
      "    overlay := Rosetta.AnalysisOverlay.static \"Slow.mock\",",
      "    collectDiagnostics := fun doc cancel? => do",
      "      discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 cancel?",
      "      return { coverage := \"slow\", diagnostics := #[] } }) { requestTimeoutMs? := some 15000 }",
      "#docs (Genre.Manual) e2eHoverDoc \"Live Hover E2E\" :=",
      ":::::::",
      "```lspCode \"b1\" (context := \"e2e-hover-lean\")",
      block1Line,
      "```"] ++
      (if includeBlock2 then [
        "",
        "```lspCode \"b2\" (context := \"e2e-hover-lean\")",
        "theorem checkStep : step 1 = 2 := rfl",
        "```",
        "",
        "Ref: {lspRef (context := \"e2e-hover-lean\")}`step`."]
      else []) ++ [
      "",
      "```lspCode \"rocq1\" (context := \"e2e-hover-tokenless\")",
      "Lemma demo : True.",
      "```",
      "",
      "```lspCode \"slow1\" (context := \"e2e-hover-slow\")",
      "slow_sym",
      "```",
      "",
      "```lean",
      "theorem nativeLean (k : Nat) : k = k := rfl",
      "```",
      ":::::::"] ++
      (if includeBlock2 then [
        "run_cmd do",
        "  -- abcde",
        "  let fm ← Lean.getFileMap",
        "  let pos := fm.positions[48]!.byteIdx + 5",
        "  let req : Rosetta.Request := { key := \"lazy-hole-req\", context := \"e2e-hover-tokenless\", kind := .code, text := \"abcde\", origins := #[⟨\"authored:///<e2e>\", 48, 5⟩] }",
        "  Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing",
        "  let stx := Lean.Syntax.atom (.synthetic ⟨pos⟩ ⟨pos + 5⟩ true) \"\"",
        "  let tree := Lean.Elab.InfoTree.node (.ofCustomInfo ⟨stx, .mk <| Verso.Hover.CustomHover.mk \"explicit-lazy-hover\"⟩) {}",
        "  let hole : Lean.MVarId := ⟨`rosettaLazyHoverHole⟩",
        "  Lean.Elab.pushInfoTree (.hole hole)",
        "  Lean.Elab.modifyInfoState fun s => { s with lazyAssignment := s.lazyAssignment.insert hole (Task.pure tree) }",
        "def overlapNativeNat : Nat := 0",
        "run_cmd do",
        "  let req : Rosetta.Request := { key := \"overlap-native\", context := \"e2e-hover-tokenless\", kind := .code, text := \"Nat\", origins := #[⟨\"authored:///<e2e>\", 58, 23⟩] }",
        "  Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing"]
      else []) ++ [
      ""])
    let hv1 := mkHoverDoc "def step (n : Nat) : Nat := succ n" true
    let hvUndo := mkHoverDoc "def step (n : Nat) : Nat := succ n" false
    let hvEdited := mkHoverDoc "def step (n : Nat) : Nat := succ (succ n)" false
    -- Proxy `lake env lean --server` so we can selectively drop client `$/cancelRequest`
    -- frames during the edit-cancellation test and prove pure `didChange` (`cancelledByEdit`)
    -- cancels the in-flight foreign hover RPC.
    let dropCancelFlag := hoverRoot / "drop_cancel_flag"
    let hClient ← IO.ofExcept <| (← (Rosetta.Client.start {
      command := "python3", args := #[proxyScript.toString], root := versoRoot.toString
      env := #[("ROSETTA_DROP_CANCEL_FLAG", some dropCancelFlag.toString)], timeoutMs := 60000
      closeTimeoutMs := 5000 }).toBaseIO).mapError toString
    try
      let hUri := System.Uri.pathToUri (versoRoot / "examples/LiveLeanManual.lean")
      let hDoc ← IO.ofExcept <| (← (hClient.openDocument hUri "lean4" hv1).toBaseIO).mapError toString
      let hDiag ← IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics hDoc.toDocument 60000 none).toBaseIO).mapError toString
      let fmtHDiags (ds : Array Lsp.Diagnostic) : String :=
        String.intercalate "; " <| ds.toList.map fun d => s!"L{d.range.start.line}: {d.message}"
      check (hDiag.diagnostics.isEmpty) s!"live hover E2E fixture had diagnostics: [{fmtHDiags hDiag.diagnostics}]"
      -- Verify ZERO speculative hover RPCs were sent during elaboration to the tokenless mock.
      check (!(← tokenlessLog.pathExists))
        "default live mode sent speculative hover RPCs during elaboration to tokenless prover"
      -- Line 26: `def step (n : Nat) : Nat := succ n` (earlier block b1 after b2 + lspRef elaborated)
      -- Line 30: `theorem checkStep : step 1 = 2 := rfl` (block b2)
      -- Line 33: `Ref: {lspRef (context := "e2e-hover-lean")}`step`.` (eager CustomHover at col 44..48)
      -- Line 36: `Lemma demo : True.` (tokenless Rocq-style prover)
      -- Line 40: `slow_sym` (slow hover cancellation test)
      -- Line 44: `theorem nativeLean (k : Nat) : k = k := rfl` (native ```lean)
      let hoverNat ← IO.ofExcept <| (← (hDoc.hover ⟨26, 14⟩ 60000).toBaseIO).mapError toString
      let hoverSucc ← IO.ofExcept <| (← (hDoc.hover ⟨26, 29⟩ 60000).toBaseIO).mapError toString
      let hoverStep ← IO.ofExcept <| (← (hDoc.hover ⟨30, 21⟩ 60000).toBaseIO).mapError toString
      let hoverRfl ← IO.ofExcept <| (← (hDoc.hover ⟨30, 35⟩ 60000).toBaseIO).mapError toString
      check (hoverNat.any (fun h => h.text.contains "Nat") &&
          hoverSucc.any (fun h => h.text.contains "succ") &&
          hoverStep.any (fun h => h.text.contains "step") &&
          hoverRfl.any (fun h => h.text.contains "rfl"))
        s!"live Lean top-level hovers failed: nat={repr (hoverNat.map (·.text))}, succ={repr (hoverSucc.map (·.text))}, step={repr (hoverStep.map (·.text))}, rfl={repr (hoverRfl.map (·.text))}"
      -- Closing fence (line 27) must not trigger a foreign hover; native ```lean (line 44) & lspRef CustomHover (line 33) preserved.
      let hoverFence ← IO.ofExcept <| (← (hDoc.hover ⟨27, 0⟩ 60000).toBaseIO).mapError toString
      let hoverNative ← IO.ofExcept <| (← (hDoc.hover ⟨44, 25⟩ 60000).toBaseIO).mapError toString
      let hoverRef ← IO.ofExcept <| (← (hDoc.hover ⟨33, 45⟩ 60000).toBaseIO).mapError toString
      check (!(hoverFence.any (fun h => h.text.contains "Nat" || h.text.contains "step")) &&
          hoverNative.any (fun h => h.text.contains "Nat") &&
          hoverRef.any (fun h => h.text.contains "step"))
        s!"fence/native/CustomHover check failed: fence={repr (hoverFence.map (·.text))}, native={repr (hoverNative.map (·.text))}, ref={repr (hoverRef.map (·.text))}"
      -- Tokenless prover (no semantic tokens) serves live sanitized Markdown hover on demand,
      -- while an explicit `CustomHover` stored inside a lazy `InfoTree.hole` assignment (line 48, cols 5..10)
      -- takes precedence over the foreign hover at the exact same span.
      let hoverRocq ← IO.ofExcept <| (← (hDoc.hover ⟨36, 6⟩ 60000).toBaseIO).mapError toString
      check (hoverRocq.any (fun h =>
          h.format == "markdown" && h.text.contains "rocq-term" &&
          !h.text.contains "<script>" && !h.text.contains "javascript:"))
        s!"tokenless sanitized hover failed: {repr (hoverRocq.map fun h => (h.format, h.text))}"
      let hoverLazy ← IO.ofExcept <| (← (hDoc.hover ⟨48, 6⟩ 60000).toBaseIO).mapError toString
      check (hoverLazy.any (fun h => h.text.contains "explicit-lazy-hover" && !h.text.contains "rocq-term"))
        s!"lazy InfoTree.hole CustomHover was overwritten by foreign hover: {repr (hoverLazy.map (·.text))}"
      -- Native Lean semantic hover (`Nat : Type` on line 58, cols 23..26) must NOT be overwritten
      -- even when a direct `projectLiveRequest` overlaps the exact same span.
      let hoverOverlapNative ← IO.ofExcept <| (← (hDoc.hover ⟨58, 24⟩ 60000).toBaseIO).mapError toString
      check (hoverOverlapNative.any (fun h => h.text.contains "Nat" && !h.text.contains "rocq-term"))
        s!"native Lean semantic hover was overwritten by overlapping foreign request: {repr (hoverOverlapNative.map (·.text))}"
      -- Cancellation of in-flight live hover propagates `$/cancelRequest` to the foreign server promptly.
      let cancelTk ← Std.CancellationToken.new
      let slowTask ← IO.asTask (prio := .dedicated) do
        let t0 ← IO.monoMsNow
        let res ← (hDoc.hover ⟨40, 2⟩ 15000 (some cancelTk)).toBaseIO
        let elapsed := (← IO.monoMsNow) - t0
        return (res, elapsed)
      check (← TestSupport.waitForPath slowStarted 5000) "slow foreign hover RPC never reached mock server"
      cancelTk.cancel
      let (slowRes, slowElapsed) ← IO.ofExcept (← IO.wait slowTask)
      check (slowElapsed < 5000 && (match slowRes with | .error (.cancelled _) => true | _ => false))
        s!"cancelled live hover did not abort promptly: elapsed={slowElapsed}ms"
      check (← TestSupport.waitForPath slowCancelled 3000) "cancelled live hover did not forward $/cancelRequest to foreign prover"
      -- In-flight `didChange` edit cancellation (with client `$/cancelRequest` dropped by the proxy so
      -- Lean receives only `didChange`) must trigger `cancelledByEdit` and forward `$/cancelRequest` to
      -- the foreign prover promptly while advancing the document to `hvUndo`.
      IO.FS.removeFile slowStarted
      IO.FS.removeFile slowCancelled
      IO.FS.writeFile dropCancelFlag "1"
      let hDocUndo ← try
          let editHoverTask ← IO.asTask (prio := .dedicated) do
            let t0 ← IO.monoMsNow
            let res ← (hDoc.hover ⟨40, 2⟩ 15000 none).toBaseIO
            let elapsed := (← IO.monoMsNow) - t0
            return (res, elapsed)
          check (← TestSupport.waitForPath slowStarted 5000) "second slow foreign hover RPC never reached mock server"
          let hDocUndo ← IO.ofExcept <| (← (hDoc.change hvUndo).toBaseIO).mapError toString
          let (_, editElapsed) ← IO.ofExcept (← IO.wait editHoverTask)
          check (editElapsed < 5000)
            s!"in-flight hover did not abort promptly on didChange: elapsed={editElapsed}ms"
          check (← TestSupport.waitForPath slowCancelled 3000)
            "didChange edit cancellation did not forward $/cancelRequest to foreign prover"
          pure hDocUndo
        finally
          if ← dropCancelFlag.pathExists then IO.FS.removeFile dropCancelFlag
      -- Undo through prefix cache (`[b1, b2, lspRef]` -> remove `b2` + `lspRef`, so `b1` hits cache
      -- while warm prover still holds `[b1, b2, lspRef]`): live hover on `b1` must fall back instead of querying mismatched `[b1, b2, lspRef]`.
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics hDocUndo.toDocument 60000 none).toBaseIO).mapError toString
      let hoverAfterUndo ← IO.ofExcept <| (← (hDocUndo.hover ⟨26, 14⟩ 60000).toBaseIO).mapError toString
      check (!(hoverAfterUndo.any (fun h => h.text.contains "Nat")))
        s!"undo through prefix cache returned hover from mismatched active overlay: {repr (hoverAfterUndo.map (·.text))}"
      -- Editing `b1` misses cache (evicting the prior branch) and publishes a fresh active overlay;
      -- pressing `Ctrl+Z` back to `hvUndo` now also misses cache, runs normal `didChange`, and keeps hovers live.
      let hDocEdited ← IO.ofExcept <| (← (hDocUndo.change hvEdited).toBaseIO).mapError toString
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics hDocEdited.toDocument 60000 none).toBaseIO).mapError toString
      let hoverAfterEdit ← IO.ofExcept <| (← (hDocEdited.hover ⟨26, 14⟩ 60000).toBaseIO).mapError toString
      check (hoverAfterEdit.any (fun h => h.text.contains "Nat"))
        s!"live hover did not recover after cache-miss edit: {repr (hoverAfterEdit.map (·.text))}"
      let hDocCtrlZ ← IO.ofExcept <| (← (hDocEdited.change hvUndo).toBaseIO).mapError toString
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics hDocCtrlZ.toDocument 60000 none).toBaseIO).mapError toString
      let hoverAfterCtrlZ ← IO.ofExcept <| (← (hDocCtrlZ.hover ⟨26, 14⟩ 60000).toBaseIO).mapError toString
      let hoverAfterCtrlZSucc ← IO.ofExcept <| (← (hDocCtrlZ.hover ⟨26, 29⟩ 60000).toBaseIO).mapError toString
      check (hoverAfterCtrlZ.any (fun h => h.text.contains "Nat") &&
          hoverAfterCtrlZSucc.any (fun h => h.text.contains "succ"))
        s!"Ctrl+Z undo of edited block did not re-sync live hover: nat={repr (hoverAfterCtrlZ.map (·.text))}, succ={repr (hoverAfterCtrlZSucc.map (·.text))}"
      -- Alternating focus-only passes (A, B, A, B) over the same prefix keep live hover
      -- valid across all passes via a fresh `AnalysisId` matching the published `ActiveOverlay`.
      let mkFocusDoc (trailingFocusKey : String) : String := String.intercalate "\n" [
        "import VersoManual",
        "import VersoRosetta",
        "import RosettaProverProfiles",
        "open Verso Verso.Doc Verso.Genre Verso.Genre.Manual VersoRosetta Rosetta",
        "set_option rosetta.live true",
        s!"run_cmd VersoRosetta.registerLiveProfile \"e2e-focus-ab\" (Rosetta.ProverProfiles.leanProfile · \{",
        s!"    client := \{ command := \"lean\", args := #[\"--server\"], root := {repr hoverRoot.toString}, timeoutMs := 60000 }",
        "    document? := some \"_RosettaE2EFocusAB.lean\"",
        "    preamble := \"open Nat\" })",
        "#docs (Genre.Manual) e2eFocusDoc \"Focus AB\" :=",
        ":::::::",
        "```lspCode \"A\" (context := \"e2e-focus-ab\")",
        "def step (n : Nat) : Nat := succ n",
        "```",
        "",
        "```lspCode \"B\" (context := \"e2e-focus-ab\")",
        "theorem checkStep : step 1 = 2 := rfl",
        "```",
        ":::::::",
        "run_cmd do",
        s!"  let req : Rosetta.Request := if {repr trailingFocusKey} == \"A\" then",
        "    { key := VersoRosetta.requestKey \"e2e-focus-ab\" \"A\", context := \"e2e-focus-ab\", kind := .code, text := \"def step (n : Nat) : Nat := succ n\\n\", origins := #[⟨\"authored:///<editor>\", 12, 0⟩, ⟨\"authored:///<editor>\", 13, 0⟩] }",
        "  else",
        "    { key := VersoRosetta.requestKey \"e2e-focus-ab\" \"B\", context := \"e2e-focus-ab\", kind := .code, text := \"theorem checkStep : step 1 = 2 := rfl\\n\", origins := #[⟨\"authored:///<editor>\", 16, 0⟩, ⟨\"authored:///<editor>\", 17, 0⟩] }",
        "  Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing",
        ""]
      let mut hDocFocus := hDocCtrlZ
      for focusKey in #["A", "B", "A", "B"] do
        hDocFocus ← IO.ofExcept <| (← (hDocFocus.change (mkFocusDoc focusKey)).toBaseIO).mapError toString
        let fDiag ← IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics hDocFocus.toDocument 60000 none).toBaseIO).mapError toString
        check fDiag.diagnostics.isEmpty s!"focus-only A/B/A/B focus={focusKey} emitted diagnostics: [{fmtHDiags fDiag.diagnostics}]"
        let hNatAB ← IO.ofExcept <| (← (hDocFocus.hover ⟨12, 14⟩ 60000).toBaseIO).mapError toString
        let hRflAB ← IO.ofExcept <| (← (hDocFocus.hover ⟨16, 35⟩ 60000).toBaseIO).mapError toString
        check (hNatAB.any (fun h => h.text.contains "Nat") && hRflAB.any (fun h => h.text.contains "rfl"))
          s!"focus-only A/B/A/B live hover failed on focus={focusKey}: nat={repr (hNatAB.map (·.text))}, rfl={repr (hRflAB.map (·.text))}"
      -- Workspace switch A -> B -> undo back to A with identical prefix content:
      -- per-session opaque `AnalysisId` must reject workspace B's hover on workspace A's reused snapshot.
      let wsDirA := hoverRoot / "wsA"
      let wsDirB := hoverRoot / "wsB"
      IO.FS.createDir wsDirA
      IO.FS.createDir wsDirB
      let wsChoice := hoverRoot / "ws_choice.txt"
      IO.FS.writeFile wsChoice wsDirA.toString
      let mkWsDoc (switchToB : Bool) : String := String.intercalate "\n" ([
        "import VersoManual",
        "import VersoRosetta",
        "open Verso Verso.Doc Verso.Genre Verso.Genre.Manual VersoRosetta Rosetta",
        "set_option rosetta.live true",
        "run_cmd VersoRosetta.registerLiveContext \"ws-hover\" {",
        "    profile := do",
        s!"      let root := (← IO.FS.readFile {repr wsChoice.toString}).trimAscii.toString",
        "      return {",
        "        key := \"ws-hover\", languageId := \"mock\",",
        s!"        client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"ws_hover\"], root := root, timeoutMs := 15000 },",
        "        overlay := Rosetta.AnalysisOverlay.static \"Ws.mock\",",
        "        collectDiagnostics := fun doc cancel? => do",
        "          discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 cancel?",
        "          return { coverage := \"ws\", diagnostics := #[] } } }",
        "#docs (Genre.Manual) wsHoverDoc \"Workspace Hover\" :=",
        ":::::::",
        "```lspCode \"same\" (context := \"ws-hover\")",
        "alpha",
        "```",
        ":::::::"] ++
        (if switchToB then [
          "run_cmd do",
          s!"  IO.FS.writeFile {repr wsChoice.toString} {repr wsDirB.toString}",
          "  let req : Rosetta.Request := { key := VersoRosetta.requestKey \"ws-hover\" \"same\", context := \"ws-hover\", kind := .code, text := \"alpha\\n\", origins := #[⟨\"authored:///<editor>\", 17, 0⟩, ⟨\"authored:///<editor>\", 18, 0⟩] }",
          "  Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing"]
        else []) ++ [""])
      let wsDoc1 ← IO.ofExcept <| (← (hDocFocus.change (mkWsDoc false)).toBaseIO).mapError toString
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics wsDoc1.toDocument 60000 none).toBaseIO).mapError toString
      let wsHoverA ← IO.ofExcept <| (← (wsDoc1.hover ⟨17, 2⟩ 60000).toBaseIO).mapError toString
      check (wsHoverA.any (fun h => h.text.contains "hover-from-wsA"))
        s!"workspace A live hover failed: {repr (wsHoverA.map (·.text))}"
      let wsDoc2 ← IO.ofExcept <| (← (wsDoc1.change (mkWsDoc true)).toBaseIO).mapError toString
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics wsDoc2.toDocument 60000 none).toBaseIO).mapError toString
      let wsHoverB ← IO.ofExcept <| (← (wsDoc2.hover ⟨17, 2⟩ 60000).toBaseIO).mapError toString
      check (wsHoverB.any (fun h => h.text.contains "hover-from-wsB"))
        s!"workspace B live hover failed: {repr (wsHoverB.map (·.text))}"
      -- Undo back to workspace A's snapshot (same prefix content, same providerKey, different client sessionId):
      -- must NOT return workspace B's hover!
      let wsDocUndo ← IO.ofExcept <| (← (wsDoc2.change (mkWsDoc false)).toBaseIO).mapError toString
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics wsDocUndo.toDocument 60000 none).toBaseIO).mapError toString
      let wsHoverUndo ← IO.ofExcept <| (← (wsDocUndo.hover ⟨17, 2⟩ 60000).toBaseIO).mapError toString
      check (!(wsHoverUndo.any (fun h => h.text.contains "hover-from-wsB")))
        s!"workspace undo returned stale hover from workspace B: {repr (wsHoverUndo.map (·.text))}"
      runIncrementalDocLiveTests hoverRoot wsDocUndo
    finally
      let report ← hClient.close
      check report.complete s!"live hover LSP server close incomplete: {repr report.errors}"

end VersoRosettaTestSuite.LiveE2E
