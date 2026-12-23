/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import RosettaProverProfiles
import TestSupport

open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace VersoRosettaTestSuite.LiveDeferredAndChain

-- Transactional deferred live projections, single-cache AnalysisId identity, and LiveChain eviction.
run_cmd do
  let env ← Lean.getEnv
  let baseOpts ← Lean.getOptions
  let elabOpts (opts : Lean.Options) (input : String) :=
    TestSupport.elabWithInfo env opts input "<live-test>"
  let collectHovers := TestSupport.collectHovers
  let liveServerOpts := TestSupport.liveServerOpts baseOpts
  let mockLsp ← TestSupport.mockLspPath
  try
    -- 4. Transactional deferred live projections (`withDeferredLiveProjections`):
    --    (a) Mixed foreign card + `{lspRef}` + `lspCode` inside a Verso directive flush in exact authored order
    --        on outer commit, while a preceding rolled-back directive with the exact same keys runs zero prover work.
    --    (b) Nested commit followed by outer rollback runs zero prover work.
    --    (c) Inner exception caught by outer discards inner work while preserving outer work; outer exception
    --        restores `deferredLiveExt` to `none` with zero prover work.
    --    (d) Retry with the exact same keys after rollback succeeds without key conflicts.
    IO.FS.withTempDir fun txTmp => do
      let txDir ← IO.FS.realPath txTmp
      let txDoc := String.intercalate "\n" [
        "open Verso Verso.Doc Verso.Doc.Elab Verso.Genre Verso.Genre.Manual VersoRosetta Rosetta",
        s!"run_cmd VersoRosetta.registerLiveProfile \"tx-lean\" (Rosetta.ProverProfiles.leanProfile · \{",
        s!"  client := \{ command := \"lean\", args := #[\"--server\"], root := {repr txDir.toString}, timeoutMs := 60000 }",
        "  document? := some \"_TxDeferred.lean\" })",
        "@[code_block]",
        "def txForeignCard : CodeBlockExpanderOf CodeConfig",
        "  | config, contents => do",
        "    let req ← pendingCodeRequest config contents",
        "    projectLivePendingRequest req (← Lean.getRef)",
        "    ``(Block.other (Block.lspCode $(Lean.quote req)) #[])",
        "private def runTxDirective (rollback : Bool) (blocks : Array Lean.Doc.VersoBlock) : DocElabM Lean.Term := do",
        "  let res? ← VersoRosetta.withDeferredLiveProjections do",
        "    let savedEnv ← Lean.getEnv",
        "    let elaborated ← blocks.mapM elabBlock",
        "    if rollback then",
        "      Lean.setEnv savedEnv",
        "      return none",
        "    return some elaborated",
        "  match res? with",
        "  | some elaborated => ``(Block.concat #[$elaborated,*])",
        "  | none => ``(Block.concat #[])",
        "@[directive]",
        "def txRollback : DirectiveExpanderOf Unit",
        "  | (), blocks => runTxDirective true blocks",
        "@[directive]",
        "def txCommit : DirectiveExpanderOf Unit",
        "  | (), blocks => runTxDirective false blocks",
        "#docs (Genre.Manual) txManual \"Transactional Live\" :=",
        ":::::::",
        ":::txRollback",
        "```txForeignCard \"c1\" (context := \"tx-lean\")",
        "def cardVal : String := \"rolled_back_broken\"",
        "```",
        "",
        "Broken ref: {lspRef \"r1\" (context := \"tx-lean\")}[`missing_rolled_back`].",
        "",
        "```lspCode \"c2\" (context := \"tx-lean\")",
        "theorem brokenCard : cardVal = 0 := rfl",
        "```",
        ":::",
        "",
        ":::txCommit",
        "```txForeignCard \"c1\" (context := \"tx-lean\")",
        "def cardVal : Nat := 41",
        "```",
        "",
        "Ref: {lspRef \"r1\" (context := \"tx-lean\")}[`cardVal`].",
        "",
        "```lspCode \"c2\" (context := \"tx-lean\")",
        "theorem checkCard : cardVal + 1 = 42 := rfl",
        "```",
        ":::",
        ":::::::",
        ""]
      let (txMsgs, txInfo, txEnv) ← elabOpts liveServerOpts txDoc
      unless txMsgs.toList.isEmpty do
        let ts ← txMsgs.toList.mapM (·.data.toString)
        Lean.throwError m!"withDeferredLiveProjections Verso directive test emitted unexpected messages: {repr ts}"
      let txHovers := txInfo.trees.foldl (init := #[]) fun acc t => collectHovers txInfo t acc
      unless txHovers.any (fun (_, md) => md.contains "cardVal : Nat") do
        Lean.throwError m!"missing live CustomHover for cardVal after committed deferred directive: {repr (txHovers.map (·.2))}"
      let txSemToks := VersoRosetta.Internal.editorSemanticTokens txEnv
      if txSemToks.isEmpty then
        Lean.throwError "missing live semantic tokens after committed deferred directive"
      -- Unit tests with a counting mock verifying exact flush timing (only outer commit runs prover work),
      -- nested commit + outer rollback, inner/outer exceptions, and retry with identical keys after rollback.
      let proverRuns ← IO.mkRef (#[] : Array String)
      let txFileMap := Lean.FileMap.ofString "def good1 := 1\n"
      let txCmdCtx : Lean.Elab.Command.Context := {
        fileName := "<tx-deferred>", fileMap := txFileMap, snap? := none, cancelTk? := none }
      let mkTxReq (key text : String) : Rosetta.Request := {
        context := "tx-mock", key, kind := .code, text
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actTxMock : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "tx-mock" {
          profile := pure <|
            TestSupport.mockProfile "tx-mock" "mock" "ws_tag" mockLsp txDir
              (onText? := some fun t => proverRuns.modify (·.push t)) }
        -- (b) Nested commit followed by outer rollback -> 0 prover runs at every step.
        let rNested? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkTxReq "nested-outer" "outer_discarded\n") Lean.Syntax.missing
          let innerRes? ← VersoRosetta.withDeferredLiveProjections do
            VersoRosetta.projectLiveRequest (mkTxReq "nested-inner" "inner_discarded\n") Lean.Syntax.missing
            return some ()
          unless innerRes?.isSome do
            Lean.throwError "inner deferred scope failed to commit"
          unless (← proverRuns.get).isEmpty do
            Lean.throwError "inner commit ran prover work before outer scope committed"
          return (none : Option Unit)
        unless rNested?.isNone && (← proverRuns.get).isEmpty do
          Lean.throwError m!"outer rollback after nested commit ran prover work: {repr (← proverRuns.get)}"
        -- (c1) Inner exception caught by outer: inner request discarded, outer request flushed on outer commit.
        let rCatch? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkTxReq "catch-outer" "outer_kept\n") Lean.Syntax.missing
          try
            discard <| VersoRosetta.withDeferredLiveProjections (α := Unit) do
              VersoRosetta.projectLiveRequest (mkTxReq "catch-inner" "inner_thrown\n") Lean.Syntax.missing
              Lean.throwError "inner boom"
          catch _ =>
            pure ()
          unless (← proverRuns.get).isEmpty do
            Lean.throwError "outer scope ran prover work before committing"
          return some ()
        let runsAfterCatch ← proverRuns.get
        unless rCatch?.isSome && runsAfterCatch.size == 1 &&
            runsAfterCatch[0]!.contains "outer_kept" && !runsAfterCatch[0]!.contains "inner_thrown" do
          Lean.throwError m!"caught inner exception mismatch: {repr runsAfterCatch}"
        -- (c2) Outer exception: discards queued work, restores `deferredLiveExt` to `none`,
        -- so a subsequent direct `projectLiveRequest` runs immediately.
        let mut outerThrew := false
        try
          discard <| Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections (α := Unit) do
            VersoRosetta.projectLiveRequest (mkTxReq "outer-boom" "outer_thrown\n") Lean.Syntax.missing
            Lean.throwError "outer boom"
        catch _ =>
          outerThrew := true
        unless outerThrew && (← proverRuns.get).size == 1 do
          Lean.throwError m!"outer exception ran prover work or did not propagate: {repr (← proverRuns.get)}"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkTxReq "after-throw" "post_throw_direct\n") Lean.Syntax.missing
        let runsAfterDirect ← proverRuns.get
        unless runsAfterDirect.size == 2 &&
            runsAfterDirect[1]!.contains "post_throw_direct" && !runsAfterDirect[1]!.contains "outer_thrown" do
          Lean.throwError m!"deferredLiveExt was not restored after outer exception: {repr runsAfterDirect}"
        -- (d) Rollback then retry with the EXACT SAME keys (`retry-k1`, `retry-k2`) and different text:
        -- zero prover work on rollback, zero key conflicts on retry, exact authored order on commit.
        let rRoll? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkTxReq "retry-k1" "rolled_back_k1\n") Lean.Syntax.missing
          VersoRosetta.projectLiveRequest (mkTxReq "retry-k2" "rolled_back_k2\n") Lean.Syntax.missing
          return (none : Option Unit)
        unless rRoll?.isNone && (← proverRuns.get).size == 2 do
          Lean.throwError m!"rolled-back retry attempt ran prover work: {repr (← proverRuns.get)}"
        let rRetry? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkTxReq "retry-k1" "committed_k1\n") Lean.Syntax.missing
          VersoRosetta.projectLiveRequest (mkTxReq "retry-k2" "committed_k2\n") Lean.Syntax.missing
          return some ()
        let runsFinal ← proverRuns.get
        unless rRetry?.isSome && runsFinal.size == 4 do
          Lean.throwError m!"committed retry did not flush both deferred requests: {repr runsFinal}"
        let finalOverlay := runsFinal[3]!
        unless !finalOverlay.contains "rolled_back" do
          Lean.throwError m!"rolled-back text leaked into committed retry overlay: {repr finalOverlay}"
        match TestSupport.indexOf? finalOverlay "committed_k1\n",
            TestSupport.indexOf? finalOverlay "committed_k2\n" with
        | some i1, some i2 =>
          unless i1 < i2 do
            Lean.throwError m!"committed retry flushed out of authored order: {repr finalOverlay}"
        | _, _ =>
          Lean.throwError m!"committed retry missing expected blocks: {repr finalOverlay}"
        -- (e) CoreM internal/runtime exception (`throwMaxRecDepthAt`) caught by outer `tryCatchRuntimeEx`:
        -- `finally` must restore `deferredLiveExt` so queued work is discarded and the next direct call runs immediately.
        let countBeforeRt := (← proverRuns.get).size
        let rtCaughtRef ← IO.mkRef false
        Lean.Elab.Command.liftCoreM <|
          Lean.Core.tryCatchRuntimeEx
            (discard <| VersoRosetta.withDeferredLiveProjections (α := Unit) do
              VersoRosetta.projectLiveRequest (mkTxReq "rt-discarded" "runtime_ex_discarded\n") Lean.Syntax.missing
              Lean.throwMaxRecDepthAt Lean.Syntax.missing)
            (fun _ => rtCaughtRef.set true)
        let caughtRt ← rtCaughtRef.get
        unless caughtRt && (← proverRuns.get).size == countBeforeRt do
          Lean.throwError m!"runtime exception ran prover work or was not caught (caught={caughtRt}, runs={repr (← proverRuns.get)})"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkTxReq "after-rt-ex" "post_runtime_ex_direct\n") Lean.Syntax.missing
        let runsAfterRt ← proverRuns.get
        unless runsAfterRt.size == countBeforeRt + 1 &&
            runsAfterRt[countBeforeRt]!.contains "post_runtime_ex_direct" &&
            !runsAfterRt[countBeforeRt]!.contains "runtime_ex_discarded" do
          Lean.throwError m!"deferredLiveExt was not restored after CoreM runtime exception: {repr runsAfterRt}"
        -- (f1) Registration isolation within a transaction:
        -- unregistered requests never activate retroactively, and cross-language re-registration
        -- discards stale deferred entries queued under the superseded registration.
        let reregRuns ← IO.mkRef (#[] : Array String)
        let mkReregReq (key text : String) : Rosetta.Request := {
          context := "tx-rereg", key, kind := .code, text
          origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
        let rRereg? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          -- Unregistered at enqueue -> skipped (must not retroactively activate after registration below).
          VersoRosetta.projectLiveRequest (mkReregReq "unreg" "unregistered_never_runs\n") Lean.Syntax.missing
          VersoRosetta.registerLiveContext "tx-rereg" {
            profile := pure <|
              TestSupport.mockProfile "tx-rereg" "rust" "ws_tag" mockLsp txDir
                (onText? := some fun t => reregRuns.modify (·.push s!"rust:{t}")) }
          VersoRosetta.projectLiveRequest (mkReregReq "r1" "rust_code\n") Lean.Syntax.missing
          VersoRosetta.registerLiveContext "tx-rereg" {
            profile := pure <|
              TestSupport.mockProfile "tx-rereg" "lean4" "ws_tag" mockLsp txDir
                (onText? := some fun t => reregRuns.modify (·.push s!"lean:{t}")) }
          VersoRosetta.projectLiveRequest (mkReregReq "l1" "lean_code\n") Lean.Syntax.missing
          return some ()
        let reregSeen ← reregRuns.get
        unless rRereg?.isSome && reregSeen.size == 1 &&
            reregSeen[0]!.startsWith "lean:" &&
            reregSeen[0]!.contains "lean_code" &&
            !reregSeen[0]!.contains "rust_code" &&
            !reregSeen[0]!.contains "unregistered_never_runs" do
          Lean.throwError m!"deferred registration isolation failed: {repr reregSeen}"
        -- (f2) Same-language re-registration preserves already-analyzed prefix requests.
        let sameRuns ← IO.mkRef (#[] : Array String)
        let mkSameReq (key text : String) : Rosetta.Request := {
          context := "tx-same-lang", key, kind := .code, text
          origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
        VersoRosetta.registerLiveContext "tx-same-lang" {
          profile := pure <|
            TestSupport.mockProfile "tx-same-lang" "mock" "ws_tag" mockLsp txDir
              (onText? := some fun t => sameRuns.modify (·.push t)) }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkSameReq "s1" "prior_same\n") Lean.Syntax.missing
        let rSame? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.registerLiveContext "tx-same-lang" {
            profile := pure <|
              TestSupport.mockProfile "tx-same-lang" "mock" "ws_tag" mockLsp txDir
                (onText? := some fun t => sameRuns.modify (·.push t)) }
          VersoRosetta.projectLiveRequest (mkSameReq "s2" "after_same\n") Lean.Syntax.missing
          return some ()
        let sameSeen ← sameRuns.get
        unless rSame?.isSome && sameSeen.size == 2 &&
            sameSeen[1]!.contains "prior_same" && sameSeen[1]!.contains "after_same" do
          Lean.throwError m!"same-language re-registration dropped already-analyzed prefix: {repr sameSeen}"
        -- (g) Originating `Core.Context.cancelTk?` retained & honored at flush even in an uncancelled outer scope:
        -- cancelled deferred item does not invoke `resolve`, does not pollute `livePrefixExt`,
        -- and allows a later retry with the exact same key.
        let originResolves ← IO.mkRef (0 : Nat)
        let originRuns ← IO.mkRef (#[] : Array String)
        let mkOriginReq (key text : String) : Rosetta.Request := {
          context := "tx-origin-cancel", key, kind := .code, text
          origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
        VersoRosetta.registerLiveContext "tx-origin-cancel" {
          profile := do
            originResolves.modify (· + 1)
            return TestSupport.mockProfile "tx-origin-cancel" "mock" "ws_tag" mockLsp txDir
              (onText? := some fun t => originRuns.modify (·.push t)) }
        let originTk ← IO.CancelToken.new
        let rOriginCancel? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          withReader (fun c : Lean.Core.Context => { c with cancelTk? := some originTk }) do
            VersoRosetta.projectLiveRequest (mkOriginReq "origin-k1" "cancelled_origin\n") Lean.Syntax.missing
          originTk.set
          return some ()
        unless rOriginCancel?.isSome && (← originResolves.get) == 0 && (← originRuns.get).isEmpty do
          Lean.throwError m!"originating cancelTk? was ignored at deferred flush (resolves={← originResolves.get}, runs={repr (← originRuns.get)})"
        -- Subsequent retry with the exact same key `"origin-k1"` under an uncancelled context must succeed with no conflict.
        let rOriginRetry? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkOriginReq "origin-k1" "retried_origin\n") Lean.Syntax.missing
          return some ()
        let originRunsAfter ← originRuns.get
        unless rOriginRetry?.isSome && (← originResolves.get) == 1 && originRunsAfter.size == 1 &&
            originRunsAfter[0]!.contains "retried_origin" && !originRunsAfter[0]!.contains "cancelled_origin" do
          Lean.throwError m!"retry after originating cancelTk? failed: {repr originRunsAfter}"
        -- (h) Save/restore of `env` taken INSIDE `withDeferredLiveProjections`:
        -- restoring discards pre-restore projections while preserving the active deferred scope
        -- for subsequent projections (both on rollback and on commit).
        let countBeforeSave := (← proverRuns.get).size
        let rSaveRoll? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          let saved ← Lean.getEnv
          VersoRosetta.projectLiveRequest (mkTxReq "save-a" "save_discarded_1\n") Lean.Syntax.missing
          Lean.setEnv saved
          VersoRosetta.projectLiveRequest (mkTxReq "save-b" "save_still_deferred\n") Lean.Syntax.missing
          return (none : Option Unit)
        unless rSaveRoll?.isNone && (← proverRuns.get).size == countBeforeSave do
          Lean.throwError m!"in-scope save/restore + rollback ran prover work: {repr (← proverRuns.get)}"
        let rSaveCommit? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          let saved ← Lean.getEnv
          VersoRosetta.projectLiveRequest (mkTxReq "save-c" "save_rolled_back_only\n") Lean.Syntax.missing
          Lean.setEnv saved
          VersoRosetta.projectLiveRequest (mkTxReq "save-d" "save_kept_after_restore\n") Lean.Syntax.missing
          return some ()
        let runsAfterSave ← proverRuns.get
        unless rSaveCommit?.isSome && runsAfterSave.size == countBeforeSave + 1 &&
            runsAfterSave[countBeforeSave]!.contains "save_kept_after_restore" &&
            !runsAfterSave[countBeforeSave]!.contains "save_rolled_back_only" &&
            !runsAfterSave[countBeforeSave]!.contains "save_discarded_1" &&
            !runsAfterSave[countBeforeSave]!.contains "save_still_deferred" do
          Lean.throwError m!"in-scope save/restore + commit mismatch: {repr runsAfterSave}"
        -- (i) Non-live fast path: when `rosetta.live = false`, `withDeferredLiveProjections` runs `action`
        -- directly without starting provers or mutating `deferredLiveExt`.
        let countBeforeInert := (← proverRuns.get).size
        let rInert? ← Lean.Elab.Command.liftCoreM <|
          Lean.withOptions (fun o => VersoRosetta.rosetta.live.set o false) do
            VersoRosetta.withDeferredLiveProjections do
              VersoRosetta.projectLiveRequest (mkTxReq "inert-k" "inert_never_runs\n") Lean.Syntax.missing
              return some (42 : Nat)
        unless rInert? == some 42 && (← proverRuns.get).size == countBeforeInert do
          Lean.throwError m!"non-live withDeferredLiveProjections mismatch: res={repr rInert?}, runs={repr (← proverRuns.get)}"
      let (_, stTxMock) ← (actTxMock.run txCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let txMockWarns ← stTxMock.messages.toList.filterMapM fun m => do
        if m.severity == .warning || m.severity == .error then
          let t ← m.data.toString
          -- Ignore expected `from-` diagnostic from ws_tag mock; reject any Rosetta conflict/failure warning.
          if t.contains "conflicting" || t.contains "live analysis failed:" then
            return some t
        return none
      unless txMockWarns.isEmpty do
        Lean.throwError m!"withDeferredLiveProjections mock tests emitted unexpected warnings: {repr txMockWarns}"

    -- 5. Single-cache opaque `AnalysisId` identity:
    --    (a) Each fresh analysis allocates a strictly unique `AnalysisId` matching `ActiveOverlay`;
    --        prose replay hits `LiveChain` with 0 runs and preserves the matching `AnalysisId`;
    --        non-tail duplicate focus allocates a fresh `AnalysisId` and trims the stale tail entry.
    --    (b) Equal composed overlay text with differing placements/keys, differing provenance,
    --        re-registration, or session close/restart ALWAYS allocates distinct `AnalysisId`s
    --        and never cross-matches.
    --    (c) A rolled-back nested deferred prefix creates zero cache entries / zero `AnalysisId`,
    --        and a subsequent commit with identical keys and different text allocates a fresh ID.
    IO.FS.withTempDir fun idTmp => do
      let idDir ← IO.FS.realPath idTmp
      let idFileMap := Lean.FileMap.ofString "alpha\nbeta\n"
      let idCmdCtx : Lean.Elab.Command.Context := {
        fileName := "<analysis-id>", fileMap := idFileMap, snap? := none, cancelTk? := none }
      let mkIdReq (ctx key text : String) : Rosetta.Request := {
        context := ctx, key, kind := .code, text
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      -- (a) Fresh unique `AnalysisId` per analysis, 0-run tail cache hit, and non-tail duplicate trim.
      let abRuns ← IO.mkRef (0 : Nat)
      let actAB : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "id-ab" {
          profile := pure <|
            TestSupport.mockProfile "id-ab" "mock" "ws_tag" mockLsp idDir
              (onText? := some fun _ => abRuns.modify (· + 1)) }
        let reqA := mkIdReq "id-ab" "A" "alpha\n"
        let reqB := mkIdReq "id-ab" "B" "beta\n"
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest reqA Lean.Syntax.missing
        let some idOnlyA := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-ab"
          | Lean.throwError "missing AnalysisId after [A]"
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest reqB Lean.Syntax.missing
        let some idAB_B1 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-ab"
          | Lean.throwError "missing AnalysisId after [A, B]"
        let some actIdB1 ← VersoRosetta.Internal.liveActiveAnalysisId? "id-ab"
          | Lean.throwError "missing ActiveOverlay after [A, B]"
        unless idAB_B1 != idOnlyA && actIdB1 == idAB_B1 do
          Lean.throwError m!"[A, B] did not allocate distinct AnalysisId from [A]: onlyA={repr idOnlyA}, ab={repr idAB_B1}, active={repr actIdB1}"
        -- Repeating tail `reqB` hits `LiveChain` with 0 runs and keeps the matching `AnalysisId`.
        let runsBeforeHit ← abRuns.get
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest reqB Lean.Syntax.missing
        let some idAB_Hit := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-ab"
          | Lean.throwError "missing AnalysisId after tail cache hit"
        let some actIdHit ← VersoRosetta.Internal.liveActiveAnalysisId? "id-ab"
          | Lean.throwError "missing ActiveOverlay after tail cache hit"
        unless (← abRuns.get) == runsBeforeHit && idAB_Hit == idAB_B1 && actIdHit == idAB_B1 do
          Lean.throwError m!"tail cache hit mismatch: runs={← abRuns.get}/{runsBeforeHit}, id={repr idAB_Hit}, active={repr actIdHit}"
        -- Non-tail duplicate focus `reqA` on `[A, B]` allocates a fresh `AnalysisId` matching `ActiveOverlay`
        -- and trims `[A, B]`'s stale tail entry so a follow-up `reqB` never restores stale `idAB_B1`.
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest reqA Lean.Syntax.missing
        let some idAB_A1 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-ab"
          | Lean.throwError "missing AnalysisId after non-tail focus A"
        let some actIdA1 ← VersoRosetta.Internal.liveActiveAnalysisId? "id-ab"
          | Lean.throwError "missing ActiveOverlay after non-tail focus A"
        unless idAB_A1 != idAB_B1 && actIdA1 == idAB_A1 &&
            (← VersoRosetta.Internal.liveSessionCacheSize "id-ab") == 1 do
          Lean.throwError m!"non-tail focus A mismatch: b1={repr idAB_B1}, a1={repr (idAB_A1, actIdA1)}, size={← VersoRosetta.Internal.liveSessionCacheSize "id-ab"}"
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest reqB Lean.Syntax.missing
        let some idAB_B2 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-ab"
          | Lean.throwError "missing AnalysisId after follow-up focus B"
        let some actIdB2 ← VersoRosetta.Internal.liveActiveAnalysisId? "id-ab"
          | Lean.throwError "missing ActiveOverlay after follow-up focus B"
        unless idAB_B2 != idAB_B1 && idAB_B2 != idAB_A1 && actIdB2 == idAB_B2 do
          Lean.throwError m!"follow-up focus B restored stale AnalysisId: b1={repr idAB_B1}, a1={repr idAB_A1}, b2={repr (idAB_B2, actIdB2)}"
      let (_, stAB) ← (actAB.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let abErrs ← stAB.messages.toList.filterMapM fun m => do
        if m.severity == .warning || m.severity == .error then
          let t ← m.data.toString
          if t.contains "conflicting" || t.contains "live analysis failed:" then return some t
        return none
      unless abErrs.isEmpty do
        Lean.throwError m!"AnalysisId lifecycle test emitted unexpected messages: {repr abErrs}"
      -- (b) Negative non-reuse on equal composed overlay text across placements/keys, provenance,
      -- re-registration, and session restart.
      let provTagRef ← IO.mkRef "v1"
      let mkStaticCfg (ctx : String) : LiveContextConfig := {
        profile := do
          let tag ← provTagRef.get
          return { TestSupport.mockProfile ctx "mock" "ws_tag" mockLsp idDir with
            provenance := Lean.Json.str tag } }
      -- (b1) Equal composed overlay text with different placements/keys within the EXACT SAME
      -- registration and warm live session must still allocate strictly distinct `AnalysisId`s.
      let negPlaceTexts ← IO.mkRef (#[] : Array String)
      let actRegPlace : Lean.Elab.Command.CommandElabM Unit :=
        VersoRosetta.registerLiveContext "id-neg-place" {
          profile := pure <|
            TestSupport.mockProfile "id-neg-place" "mock" "ws_tag" mockLsp idDir
              (onText? := some fun t => negPlaceTexts.modify (·.push t)) }
      let (_, stRegPlace) ← (actRegPlace.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let runInSharedReg (reqs : Array Rosetta.Request) :
          Lean.Elab.Command.CommandElabM Nat := do
        let act : Lean.Elab.Command.CommandElabM Unit := do
          for r in reqs do
            Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest r Lean.Syntax.missing
        let (_, st) ← (act.run idCmdCtx).run (Lean.Elab.Command.mkState stRegPlace.env {} liveServerOpts)
        let some id := VersoRosetta.Internal.livePrefixAnalysisId? st.env "id-neg-place"
          | Lean.throwError m!"missing AnalysisId for id-neg-place: {repr (← st.messages.toList.mapM (·.data.toString))}"
        return id
      let mkTwoLine (key text : String) : Rosetta.Request := {
        context := "id-neg-place", key, kind := .code, text
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩, ⟨"authored:///<editor>", 2, 0⟩] }
      let mkOneLineNoLf (key text : String) : Rosetta.Request := {
        context := "id-neg-place", key, kind := .code, text
        origins := #[⟨"authored:///<editor>", 0, 0⟩] }
      let idSingleK1 ← runInSharedReg #[mkTwoLine "k1" "alpha\nbeta\n"]
      let idSingleK2 ← runInSharedReg #[mkTwoLine "k2" "alpha\nbeta\n"]
      -- `compose` adds a separator newline between requests, so `"alpha"` + `"beta\n"`
      -- composes to the exact same overlay text as single-block `"alpha\nbeta\n"`.
      let idSplitK1K2 ← runInSharedReg #[mkOneLineNoLf "k1" "alpha", mkIdReq "id-neg-place" "k2" "beta\n"]
      let seenPlaceTexts ← negPlaceTexts.get
      unless idSingleK1 != idSingleK2 && idSingleK1 != idSplitK1K2 && idSingleK2 != idSplitK1K2 do
        Lean.throwError m!"equal composed text with different placements reused AnalysisId: k1={repr idSingleK1}, k2={repr idSingleK2}, split={repr idSplitK1K2}"
      -- Verify ALL THREE final overlays (k1, k2, and split [k1, k2]) had byte-for-byte identical
      -- composed overlay text yet still received strictly distinct AnalysisIds.
      let some splitFinalText := seenPlaceTexts.back?
        | Lean.throwError "missing captured overlay texts for id-neg-place"
      unless seenPlaceTexts.size == 4 && seenPlaceTexts[0]! == seenPlaceTexts[1]! &&
          seenPlaceTexts[0]! == splitFinalText do
        Lean.throwError m!"expected identical composed overlay text across k1, k2, and split [k1, k2], got: {repr seenPlaceTexts}"
      -- (b2) Different `provenance` (`"v1"` vs `"v2"`) within the same session/registration.
      let actProvSwitch : Lean.Elab.Command.CommandElabM (Nat × Nat) := do
        VersoRosetta.registerLiveContext "id-neg-prov" (mkStaticCfg "id-neg-prov")
        provTagRef.set "v1"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-prov" "k1" "alpha\n") Lean.Syntax.missing
        let some idV1 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-prov"
          | Lean.throwError "missing AnalysisId for v1"
        provTagRef.set "v2"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-prov" "k1" "alpha\n") Lean.Syntax.missing
        let some idV2 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-prov"
          | Lean.throwError "missing AnalysisId for v2"
        return (idV1, idV2)
      let ((idV1, idV2), _) ← (actProvSwitch.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless idV1 != idV2 do
        Lean.throwError m!"different provenance reused AnalysisId: v1={repr idV1}, v2={repr idV2}"
      -- (b3) Re-registration and session close/restart allocate fresh AnalysisIds.
      provTagRef.set "v1"
      let actReregRestart : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "id-neg-rr" (mkStaticCfg "id-neg-rr")
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-rr" "k1" "alpha\n") Lean.Syntax.missing
        let some idBefore := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-rr"
          | Lean.throwError "missing AnalysisId before re-registration"
        VersoRosetta.registerLiveContext "id-neg-rr" (mkStaticCfg "id-neg-rr")
        unless (VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-rr").isNone do
          Lean.throwError "re-registration did not clear active AnalysisId in livePrefixExt"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-rr" "k1" "alpha\n") Lean.Syntax.missing
        let some idAfterRereg := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-rr"
          | Lean.throwError "missing AnalysisId after re-registration"
        unless idAfterRereg != idBefore do
          Lean.throwError m!"re-registration reused AnalysisId: before={repr idBefore}, after={repr idAfterRereg}"
        discard <| VersoRosetta.closeLiveSession "id-neg-rr"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-rr" "k1" "alpha\n") Lean.Syntax.missing
        let some idAfterRestart := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-rr"
          | Lean.throwError "missing AnalysisId after session close/restart"
        unless idAfterRestart != idAfterRereg && idAfterRestart != idBefore do
          Lean.throwError m!"session close/restart reused AnalysisId: rereg={repr idAfterRereg}, restart={repr idAfterRestart}"
      discard <| (actReregRestart.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      -- (c) Rolled-back nested deferred prefix creates zero cache entries / zero AnalysisId;
      -- subsequent commit with identical keys and different text creates a single fresh entry.
      let actRollNoCache : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "id-tx-roll" (mkStaticCfg "id-tx-roll")
        let rRoll? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkIdReq "id-tx-roll" "k1" "rolled_a\n") Lean.Syntax.missing
          discard <| VersoRosetta.withDeferredLiveProjections do
            VersoRosetta.projectLiveRequest (mkIdReq "id-tx-roll" "k2" "rolled_b\n") Lean.Syntax.missing
            return some ()
          return (none : Option Unit)
        unless rRoll?.isNone &&
            (VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-tx-roll").isNone &&
            (← VersoRosetta.Internal.liveSessionCacheSize "id-tx-roll") == 0 do
          Lean.throwError s!"rolled-back nested deferred prefix created cache entry or AnalysisId (cacheSize={← VersoRosetta.Internal.liveSessionCacheSize "id-tx-roll"})"
        let rCommit? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkIdReq "id-tx-roll" "k1" "committed_a\n") Lean.Syntax.missing
          VersoRosetta.projectLiveRequest (mkIdReq "id-tx-roll" "k2" "committed_b\n") Lean.Syntax.missing
          return some ()
        let some idCommitted := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-tx-roll"
          | Lean.throwError "missing AnalysisId after committed deferred prefix"
        let some actCommitted ← VersoRosetta.Internal.liveActiveAnalysisId? "id-tx-roll"
          | Lean.throwError "missing ActiveOverlay after committed deferred prefix"
        unless rCommit?.isSome && idCommitted == actCommitted &&
            (← VersoRosetta.Internal.liveSessionCacheSize "id-tx-roll") == 2 do
          Lean.throwError m!"committed deferred prefix cache/AnalysisId mismatch (id={repr idCommitted}, active={repr actCommitted}, cacheSize={← VersoRosetta.Internal.liveSessionCacheSize "id-tx-roll"})"
      discard <| (actRollNoCache.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      -- (d) LiveChain active-chain eviction:
      -- prose replay hits with 0 runs, and code edit evicts diverging branch so Ctrl+Z re-syncs
      -- via normal didChange.
      let chainRuns ← IO.mkRef 0
      let mkChainCfg (ctx : String) : VersoRosetta.LiveContextConfig := {
        profile := pure <|
          TestSupport.mockProfile ctx "mock" "ws_tag" mockLsp idDir
            (onText? := some fun _ => chainRuns.modify (· + 1)) }
      let runChainPass (baseEnv : Lean.Environment) (reqs : Array Rosetta.Request) :
          Lean.Elab.Command.CommandElabM (Lean.Environment × Option Nat) := do
        let act : Lean.Elab.Command.CommandElabM (Option Nat) := do
          for r in reqs do
            Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest r Lean.Syntax.missing
          return VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-chain"
        let (id?, st) ← (act.run idCmdCtx).run (Lean.Elab.Command.mkState baseEnv {} liveServerOpts)
        return (st.env, id?)
      let (_, stChainReg) ← ((VersoRosetta.registerLiveContext "id-chain" (mkChainCfg "id-chain") : Lean.Elab.Command.CommandElabM Unit).run idCmdCtx).run
        (Lean.Elab.Command.mkState env {} liveServerOpts)
      let reqA := mkIdReq "id-chain" "A" "alpha\n"
      let reqB := mkIdReq "id-chain" "B" "beta\n"
      let reqB' := mkIdReq "id-chain" "B" "beta2\n"
      discard <| runChainPass stChainReg.env #[reqA, reqB]
      unless (← chainRuns.get) == 2 && (← VersoRosetta.Internal.liveSessionCacheSize "id-chain") == 2 do
        Lean.throwError s!"initial LiveChain run/cache mismatch: runs={← chainRuns.get}, size={← VersoRosetta.Internal.liveSessionCacheSize "id-chain"}"
      -- Prose replay of identical chain hits with 0 extra runs.
      discard <| runChainPass stChainReg.env #[reqA, reqB]
      unless (← chainRuns.get) == 2 && (← VersoRosetta.Internal.liveSessionCacheSize "id-chain") == 2 do
        Lean.throwError s!"LiveChain prose replay re-ran prover: runs={← chainRuns.get}, size={← VersoRosetta.Internal.liveSessionCacheSize "id-chain"}"
      -- Edit B -> B': A hits (0 runs), [A, B'] misses and evicts [A, B] so cacheSize stays 2.
      discard <| runChainPass stChainReg.env #[reqA, reqB']
      unless (← chainRuns.get) == 3 && (← VersoRosetta.Internal.liveSessionCacheSize "id-chain") == 2 do
        Lean.throwError s!"LiveChain edit did not evict diverging branch: runs={← chainRuns.get}, size={← VersoRosetta.Internal.liveSessionCacheSize "id-chain"}"
      -- Ctrl+Z undo (B' -> B): A hits (0 runs), [A, B] misses (evicted!) and refreshes ActiveOverlay.
      let (_, idUndo?) ← runChainPass stChainReg.env #[reqA, reqB]
      let actUndo? ← VersoRosetta.Internal.liveActiveAnalysisId? "id-chain"
      unless (← chainRuns.get) == 4 && (← VersoRosetta.Internal.liveSessionCacheSize "id-chain") == 2 &&
          idUndo?.isSome && actUndo? == idUndo? do
        Lean.throwError m!"LiveChain Ctrl+Z undo did not re-sync ActiveOverlay: runs={← chainRuns.get}, size={← VersoRosetta.Internal.liveSessionCacheSize "id-chain"}, id={repr idUndo?}, active={repr actUndo?}"
      -- (d2) Recoverable diagnostics failure after overlay mutation must trim the diverging
      -- branch immediately so returning to `alpha` re-analyzes and restores a live `ActiveOverlay`.
      let failNextRef ← IO.mkRef false
      let failRuns ← IO.mkRef 0
      let mkFailCfg : VersoRosetta.LiveContextConfig := {
        profile := pure {
          key := "id-fail-trim", languageId := "mock"
          client := { command := "python3", args := #[mockLsp.toString, "ws_hover"], root := idDir.toString, timeoutMs := 15000 }
          overlay := Rosetta.AnalysisOverlay.static "id-fail-trim.mock"
          collectDiagnostics := fun _ _ => do
            failRuns.modify (· + 1)
            if ← failNextRef.get then
              failNextRef.set false
              throw <| Rosetta.ClientError.deadline "textDocument/diagnostic"
            return { coverage := "fail-trim", diagnostics := #[] } } }
      let (_, stFailReg) ← ((VersoRosetta.registerLiveContext "id-fail-trim" mkFailCfg : Lean.Elab.Command.CommandElabM Unit).run idCmdCtx).run
        (Lean.Elab.Command.mkState env {} liveServerOpts)
      let runFailPass (reqs : Array Rosetta.Request) : Lean.Elab.Command.CommandElabM (Option Nat) := do
        let act : Lean.Elab.Command.CommandElabM (Option Nat) := do
          for r in reqs do
            Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest r Lean.Syntax.missing
          return VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-fail-trim"
        let (id?, _) ← (act.run idCmdCtx).run (Lean.Elab.Command.mkState stFailReg.env {} liveServerOpts)
        return id?
      let fAlpha := mkIdReq "id-fail-trim" "k1" "alpha\n"
      let fBeta := mkIdReq "id-fail-trim" "k1" "beta\n"
      -- Failure after syncOverlay: [alpha] -> failing [beta] -> undo [alpha].
      let idFA1? ← runFailPass #[fAlpha]
      unless (← failRuns.get) == 1 && (← VersoRosetta.Internal.liveSessionCacheSize "id-fail-trim") == 1 && idFA1?.isSome do
        Lean.throwError "initial fail-trim run failed"
      failNextRef.set true
      discard <| runFailPass #[fBeta]
      unless (← failRuns.get) == 2 && (← VersoRosetta.Internal.liveSessionCacheSize "id-fail-trim") == 0 do
        Lean.throwError s!"diagnostics failure retained stale chain: runs={← failRuns.get}, size={← VersoRosetta.Internal.liveSessionCacheSize "id-fail-trim"}"
      let idFA2? ← runFailPass #[fAlpha]
      let actFA2? ← VersoRosetta.Internal.liveActiveAnalysisId? "id-fail-trim"
      unless (← failRuns.get) == 3 && idFA2?.isSome && actFA2? == idFA2? do
        Lean.throwError m!"undo after failure did not re-sync ActiveOverlay: runs={← failRuns.get}, id={repr idFA2?}, active={repr actFA2?}"
      -- (d3) Long-document (>256 entries) active chain: 260 entries hit with 0 runs on prose replay,
      -- and editing entry 126 retains 0..125 while evicting the old suffix 126..259.
      let longRuns ← IO.mkRef 0
      let mkLongCfg : VersoRosetta.LiveContextConfig := {
        profile := pure {
          key := "id-long-chain", languageId := "mock"
          client := { command := "python3", args := #[mockLsp.toString, "ws_hover"], root := idDir.toString, timeoutMs := 15000 }
          overlay := Rosetta.AnalysisOverlay.static "id-long-chain.mock"
          collectDiagnostics := fun _ _ => do
            longRuns.modify (· + 1)
            return { coverage := "long", diagnostics := #[] } } }
      let (_, stLongReg) ← ((VersoRosetta.registerLiveContext "id-long-chain" mkLongCfg : Lean.Elab.Command.CommandElabM Unit).run idCmdCtx).run
        (Lean.Elab.Command.mkState env {} liveServerOpts)
      let longReqs : Array Rosetta.Request := Array.ofFn (n := 260) fun i =>
        mkIdReq "id-long-chain" s!"b{i.val}" s!"x{i.val}\n"
      let runLongPass (reqs : Array Rosetta.Request) : Lean.Elab.Command.CommandElabM Unit := do
        let act : Lean.Elab.Command.CommandElabM Unit := do
          for r in reqs do
            Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest r Lean.Syntax.missing
        discard <| (act.run idCmdCtx).run (Lean.Elab.Command.mkState stLongReg.env {} liveServerOpts)
      runLongPass longReqs
      unless (← longRuns.get) == 260 && (← VersoRosetta.Internal.liveSessionCacheSize "id-long-chain") == 260 do
        Lean.throwError s!"260-entry LiveChain initial build mismatch: runs={← longRuns.get}, size={← VersoRosetta.Internal.liveSessionCacheSize "id-long-chain"}"
      runLongPass longReqs
      unless (← longRuns.get) == 260 do
        Lean.throwError s!"260-entry LiveChain prose replay missed cache (expected 260 runs, got {← longRuns.get})"
      let editedPrefix := (longReqs.extract 0 126).push (mkIdReq "id-long-chain" "b126" "x126_edited\n")
      runLongPass editedPrefix
      unless (← longRuns.get) == 261 && (← VersoRosetta.Internal.liveSessionCacheSize "id-long-chain") == 127 do
        Lean.throwError s!"260-entry LiveChain mid-edit did not retain 0..125 and evict suffix: runs={← longRuns.get}, size={← VersoRosetta.Internal.liveSessionCacheSize "id-long-chain"}"
      -- (e) Module visibility: ordinary `import VersoRosetta` must NOT expose `AnalysisId`,
      -- `liveSessionSlots`, `SessionSlot`, `releaseSlot`, or `LiveChain` internals.
      for probe in #[
          "open VersoRosetta.Internal\nexample : AnalysisId := ⟨0⟩",
          "open VersoRosetta.Internal\n#check liveSessionSlots",
          "open VersoRosetta.Internal\n#check SessionSlot",
          "open VersoRosetta.Internal\n#check releaseSlot",
          "open VersoRosetta.SessionPrivate\nexample : AnalysisId := ⟨0⟩",
          "open VersoRosetta.SessionPrivate\n#check liveSessionSlots",
          "open VersoRosetta.SessionPrivate\n#check SessionSlot",
          "open VersoRosetta.SessionPrivate\n#check releaseSlot",
          "open VersoRosetta.SessionPrivate\n#check LiveChain",
          "open VersoRosetta.SessionPrivate\n#check ChainEntry",
          "open VersoRosetta.SessionPrivate\n#check ChainPartition",
          "open VersoRosetta.ManualPrivate\n#check hashHex",
          "open VersoRosetta.ManualPrivate\n#check parseLineStarts"] do
        let (probeMsgs, _, _) ← elabOpts baseOpts probe
        unless probeMsgs.hasErrors do
          Lean.throwError m!"ordinary downstream consumer unexpectedly accessed private live session API:\n{probe}"
  finally
    let reports ← VersoRosetta.closeLiveSessions
    for (ctxName, report) in reports do
      unless report.complete do
        Lean.throwError m!"live session {ctxName} did not close cleanly: {repr report.errors}"


end VersoRosettaTestSuite.LiveDeferredAndChain
