/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import RosettaProverProfiles
import TestSupport

open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace VersoRosettaTestSuite.LiveSourceExcerpts

run_cmd do
  let env ← Lean.getEnv
  let baseOpts ← Lean.getOptions
  let collectHovers := TestSupport.collectHovers
  let serverOpts := Lean.Elab.inServer.set baseOpts true
  let liveServerOpts := TestSupport.liveServerOpts baseOpts
  let liveBatchOpts := VersoRosetta.rosetta.live.set baseOpts true
  let mockLsp ← TestSupport.mockLspPath
  try
    -- Live source excerpt projection (projectLiveSourceExcerpt, liveSourceExcerpt?,
    --    projectSourceSnapshotToEditor bounded diagnostics, last-capture reprojection,
    --    overlay collision & hover fallback, deferred transactions, cancellation, and real lean --server).
    IO.FS.withTempDir fun temporary => do
      let exDir ← IO.FS.realPath temporary
      let srcFile := exDir / "Sample.mock"
      let overlayFile := exDir / "Overlay.mock"
      IO.FS.writeFile srcFile "line one\nline two ```ticks```\nline three\n"
      IO.FS.writeFile overlayFile "disk overlay line 1\ndisk overlay line 2\n"
      let fileMap := Lean.FileMap.ofString ":::foreign_source\n:::\n"
      let mkCmdCtx (tk? : Option IO.CancelToken := none) : Lean.Elab.Command.Context :=
        { fileName := "<live-excerpt>", fileMap, snap? := none, cancelTk? := tk? }
      let spanStx := Lean.Syntax.atom (.synthetic ⟨0⟩ ⟨17⟩ true) ""
      let ex1 : Rosetta.SourceExcerptRequest := {
        key := "ex-sample", context := "ex-mock", target := .fileLines "Sample.mock" 1 2 }
      let ex1Alias : Rosetta.SourceExcerptRequest := {
        key := "ex-sample-alias", context := "ex-mock", target := .fileLines "Sample.mock" 1 2 }
      let exOverlay : Rosetta.SourceExcerptRequest := {
        key := "ex-overlay", context := "ex-mock", target := .fileLines "Overlay.mock" 1 2 }
      let collectCount ← IO.mkRef (0 : Nat)
      let diagMsgRef ← IO.mkRef (some "mock excerpt warning")
      let mkExProfile : EIO Rosetta.ClientError Rosetta.ContextProfile := do
        let base := TestSupport.mockProfile "ex-mock" "mock" "ws_tag" mockLsp exDir
        return { base with
          overlay := Rosetta.AnalysisOverlay.static "Overlay.mock"
          collectDiagnostics := fun doc _ => do
            let uri := doc.uri
            if uri.endsWith "Sample.mock" then
              collectCount.modify (· + 1)
              let diags := match ← diagMsgRef.get with
                | some msg => #[{
                    range := ⟨⟨1, 0⟩, ⟨1, 4⟩⟩
                    severity? := some .warning
                    message := msg }]
                | none => #[]
              return { coverage := "mock", diagnostics := diags, tokens? := some .unsupported }
            return { coverage := "mock", diagnostics := #[], tokens? := some .unsupported } }

      -- (a) Inert outside server or with rosetta.live = false.
      for opts in #[serverOpts, liveBatchOpts] do
        let actInert : Lean.Elab.Command.CommandElabM Unit := do
          VersoRosetta.registerLiveContext "ex-never" {
            profile := Rosetta.ProverProfiles.leanProfile "ex-never" {
              client := { command := "/nonexistent/rosetta-ex-never", args := #["--server"], root := exDir } } }
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveSourceExcerpt { ex1 with context := "ex-never" } spanStx
        let (_, stInert) ← (actInert.run (mkCmdCtx none)).run (Lean.Elab.Command.mkState env {} opts)
        unless stInert.messages.toList.isEmpty &&
            (VersoRosetta.liveSourceExcerpt? stInert.env { ex1 with context := "ex-never" }).isNone do
          Lean.throwError "inert live source excerpt emitted messages or snapshot"

      -- (b) Startup failure latches across two projectLiveSourceExcerpt calls.
      let actFailStartup : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "ex-fail" {
          profile := Rosetta.ProverProfiles.leanProfile "ex-fail" {
            client := { command := "/nonexistent/rosetta-ex-fail", args := #["--server"], root := exDir } } }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveSourceExcerpt { ex1 with context := "ex-fail" } spanStx
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveSourceExcerpt { ex1Alias with context := "ex-fail" } spanStx
      let (_, stFailStart) ← (actFailStartup.run (mkCmdCtx none)).run
        (Lean.Elab.Command.mkState env {} liveServerOpts)
      let failStartList ← stFailStart.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      let startWarns := failStartList.filter fun (s, t) =>
        s == .warning && t.contains "[rosetta:ex-fail] live source excerpt failed:" &&
        t.contains "/nonexistent/rosetta-ex-fail"
      unless startWarns.length == 1 && !stFailStart.messages.hasErrors &&
          (VersoRosetta.liveSourceExcerpt? stFailStart.env { ex1 with context := "ex-fail" }).isNone do
        Lean.throwError m!"expected single latched startup warning for live excerpt, got: {repr failStartList}"

      -- (c) Live capture, Infoview lookup, diagnostics + CustomHover, re-capture on every projection
      --     (no persistent excerpt cache), and disk-edit reprojection.
      let runExCmd (env0 : Lean.Environment) (tk? : Option IO.CancelToken := none)
          (act : Lean.Elab.Command.CommandElabM Unit) :
          Lean.Elab.Command.CommandElabM Lean.Elab.Command.State := do
        let (_, st) ← (act.run (mkCmdCtx tk?)).run (Lean.Elab.Command.mkState env0 {} liveServerOpts)
        return st
      let stReg ← runExCmd env none do
        VersoRosetta.registerLiveContext "ex-mock" { profile := mkExProfile }
      let stCap1 ← runExCmd stReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt ex1 spanStx
      let some got1 := VersoRosetta.liveSourceExcerpt? stCap1.env ex1
        | Lean.throwError "missing liveSourceExcerpt? after capture"
      unless got1.snapshot.text == "line one\nline two ```ticks```" do
        Lean.throwError m!"unexpected live excerpt text: {repr got1.snapshot.text}"
      -- Mismatched target lookup returns none even when key matches.
      unless (VersoRosetta.liveSourceExcerpt? stCap1.env { ex1 with target := .fileLines "Sample.mock" 1 1 }).isNone do
        Lean.throwError "liveSourceExcerpt? returned snapshot for mismatched target"
      let cap1Msgs ← stCap1.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless cap1Msgs.any (fun (s, t) =>
          s == .warning && t.contains "[rosetta:ex-mock]" &&
          t.contains "Sample.mock:2:" && t.contains "mock excerpt warning") do
        Lean.throwError m!"missing projected excerpt diagnostic: {repr cap1Msgs}"
      let cap1Hovers := stCap1.infoState.trees.foldl (init := #[]) fun acc t =>
        collectHovers stCap1.infoState t acc
      unless cap1Hovers.any (fun (_, md) =>
          md.contains "`Sample.mock:1`" && md.contains "````text" && md.contains "line two ```ticks```") do
        Lean.throwError m!"missing or unsafe live excerpt CustomHover: {repr (cap1Hovers.map (·.2))}"
      unless (← collectCount.get) == 1 do
        Lean.throwError m!"expected 1 capture, got count={← collectCount.get}"

      -- Second call with distinct key re-captures against the warm session (no persistent excerpt cache)
      -- and obeys addHover := false.
      let stCap2 ← runExCmd stCap1.env none do
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveSourceExcerpt ex1Alias spanStx (addHover := false)
      let cap2Hovers := stCap2.infoState.trees.foldl (init := #[]) fun acc t =>
        collectHovers stCap2.infoState t acc
      unless (← collectCount.get) == 2 && cap2Hovers.isEmpty &&
          (VersoRosetta.liveSourceExcerpt? stCap2.env ex1Alias).any (·.key == ex1Alias.key) do
        Lean.throwError m!"re-capture or addHover := false failed (collectCount={← collectCount.get}, hovers={cap2Hovers.size})"

      -- Cancelled token suppresses capture and emits nothing.
      let cancelEx ← IO.CancelToken.new
      cancelEx.set
      let stCancelled ← runExCmd stReg.env (some cancelEx) do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt ex1 spanStx
      unless (← collectCount.get) == 2 && stCancelled.messages.toList.isEmpty &&
          (VersoRosetta.liveSourceExcerpt? stCancelled.env ex1).isNone do
        Lean.throwError "cancelled live excerpt ran or projected result"

      -- Editing the external file on disk is reflected immediately on reprojection.
      diagMsgRef.set none
      IO.FS.writeFile srcFile "updated line one!\nupdated line two!\nline three\n"
      let stUpdated ← runExCmd stCap1.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt ex1 spanStx
      unless (← collectCount.get) == 3 && stUpdated.messages.toList.isEmpty &&
          (VersoRosetta.liveSourceExcerpt? stUpdated.env ex1).any
            (·.snapshot.text == "updated line one!\nupdated line two!") do
        Lean.throwError m!"disk edit was not reflected on reprojection (collectCount={← collectCount.get})"

      -- (c2) Bounded diagnostics per directive: errors shown first stably before warnings/info,
      --      plus omitted-count summary preserving highest omitted severity.
      let manyDiags : Array Lean.Lsp.Diagnostic := #[
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity? := some .information, message := "diag-info-0" },
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity? := some .warning, message := "diag-warn-1" },
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity? := some .error, message := "diag-err-2" },
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity? := some .warning, message := "diag-warn-3" },
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity? := some .error, message := "diag-err-4" }]
      let manySnap : Rosetta.SourceSnapshot := {
        uri := (System.Uri.pathToUri srcFile : String)
        range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, text := "hello", languageId := "mock"
        tokens := .unsupported, diagnostics := manyDiags, queries := #[] }
      let stBounded ← runExCmd env none do
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectSourceSnapshotToEditor "ex-bound" manySnap spanStx none true 3
      let boundedMsgs ← stBounded.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      let boundedOrderOk : Bool := match boundedMsgs with
        | [(s0, t0), (s1, t1), (s2, t2), (s3, t3)] =>
          s0 == .error && t0.contains "diag-err-2" &&
          s1 == .error && t1.contains "diag-err-4" &&
          s2 == .warning && t2.contains "diag-warn-1" &&
          s3 == .warning && t3.contains "... and 2 more diagnostic(s) omitted"
        | _ => false
      unless boundedOrderOk do
        Lean.throwError m!"bounded excerpt diagnostics errors-first mismatch: {repr boundedMsgs}"

      -- (d) Coexistence with projectLiveRequest: non-colliding preserves warm overlay;
      --     colliding target releases overlay (hover safely falls back) and reads disk file;
      --     subsequent projectLiveRequest re-establishes warm overlay cleanly.
      let warmReq : Rosetta.Request := {
        key := "warm-r", context := "ex-mock", kind := .code, text := "synthetic\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let stWarm ← runExCmd stReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest warmReq spanStx
      let some idBefore := VersoRosetta.Internal.livePrefixAnalysisId? stWarm.env "ex-mock"
        | Lean.throwError "expected active analysisId after projectLiveRequest"
      let stCoexist ← runExCmd stWarm.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt ex1 spanStx
      unless VersoRosetta.Internal.livePrefixAnalysisId? stCoexist.env "ex-mock" == some idBefore &&
          (← VersoRosetta.Internal.liveActiveAnalysisId? "ex-mock") == some idBefore do
        Lean.throwError "non-colliding live excerpt unexpectedly cleared warm overlay active analysis"
      let stCollide ← runExCmd stCoexist.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt exOverlay spanStx
      unless (VersoRosetta.liveSourceExcerpt? stCollide.env exOverlay).any
            (·.snapshot.text == "disk overlay line 1\ndisk overlay line 2") &&
          (VersoRosetta.Internal.livePrefixAnalysisId? stCollide.env "ex-mock").isNone &&
          (← VersoRosetta.Internal.liveActiveAnalysisId? "ex-mock").isNone do
        Lean.throwError "colliding live excerpt did not release warm overlay or read disk contents"
      let warmReq2 : Rosetta.Request := {
        key := "warm-r2", context := "ex-mock", kind := .code, text := "synthetic2\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let stRecovered ← runExCmd stCollide.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest warmReq2 spanStx
      let some idAfter := VersoRosetta.Internal.livePrefixAnalysisId? stRecovered.env "ex-mock"
        | Lean.throwError "expected projectLiveRequest after colliding excerpt to restore active analysisId"
      unless idAfter != idBefore && (← VersoRosetta.Internal.liveActiveAnalysisId? "ex-mock") == some idAfter do
        Lean.throwError "projectLiveRequest after colliding excerpt did not re-establish fresh warm overlay"

      -- (e) Re-registering clears liveSourceExcerpt? in env.
      let stReReg ← runExCmd stRecovered.env none do
        VersoRosetta.registerLiveContext "ex-mock" { profile := mkExProfile }
      unless (VersoRosetta.liveSourceExcerpt? stReReg.env ex1).isNone &&
          (VersoRosetta.liveSourceExcerpt? stReReg.env exOverlay).isNone do
        Lean.throwError "registerLiveContext did not clear liveSourceExcerpt? for re-registered context"

      -- (f) Transactional withDeferredLiveProjections: rollback skips capture; commit flushes it.
      let countBeforeTx ← collectCount.get
      let stTxAbort ← runExCmd stReReg.env none do
        let res ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveSourceExcerpt ex1 spanStx
          return (none : Option Unit)
        unless res.isNone do Lean.throwError "expected rolled-back deferred excerpt scope"
      unless (← collectCount.get) == countBeforeTx &&
          (VersoRosetta.liveSourceExcerpt? stTxAbort.env ex1).isNone do
        Lean.throwError "rolled-back withDeferredLiveProjections ran live excerpt"
      let stTxCommit ← runExCmd stReReg.env none do
        let res ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveSourceExcerpt ex1 spanStx
          unless (VersoRosetta.liveSourceExcerpt? (← Lean.getEnv) ex1).isNone do
            Lean.throwError "deferred live excerpt ran before commit"
          return some ()
        unless res.isSome do Lean.throwError "expected committed deferred excerpt scope"
      unless (← collectCount.get) == countBeforeTx + 1 &&
          (VersoRosetta.liveSourceExcerpt? stTxCommit.env ex1).any
            (·.snapshot.text == "updated line one!\nupdated line two!") do
        Lean.throwError "committed withDeferredLiveProjections did not flush live excerpt"

      -- (f2) Live excerpt identity conflicts: two conflicting targets with the same key in one
      --      deferred scope warn without overwriting or erasing the first; identical repeat succeeds;
      --      failing conflicting request cannot erase the first request's snapshot.
      let idReq1 : Rosetta.SourceExcerptRequest := {
        key := "shared-id-key", context := "ex-mock", target := .fileLines "Sample.mock" 1 1 }
      let idReq2 : Rosetta.SourceExcerptRequest := {
        key := "shared-id-key", context := "ex-mock", target := .fileLines "Sample.mock" 2 2 }
      let idReqMissing : Rosetta.SourceExcerptRequest := {
        key := "shared-id-key", context := "ex-mock", target := .fileLines "NoSuchFile.mock" 1 1 }
      let countBeforeId ← collectCount.get
      let stIdConflict ← runExCmd stReReg.env none do
        let res ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveSourceExcerpt idReq1 spanStx
          VersoRosetta.projectLiveSourceExcerpt idReq2 spanStx
          return some ()
        unless res.isSome do Lean.throwError "expected committed identity-conflict scope"
      let idConflictMsgs ← stIdConflict.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless (← collectCount.get) == countBeforeId + 1 &&
          (VersoRosetta.liveSourceExcerpt? stIdConflict.env idReq1).any (·.snapshot.text == "updated line one!") &&
          (VersoRosetta.liveSourceExcerpt? stIdConflict.env idReq2).isNone &&
          idConflictMsgs.any (fun (s, t) => s == .warning && t.contains "conflicting source excerpt identity: shared-id-key") do
        Lean.throwError m!"conflicting excerpt identity in deferred scope failed: count={← collectCount.get}, msgs={repr idConflictMsgs}"
      -- Identical repeated placement is allowed and re-captures cleanly.
      let stIdRepeat ← runExCmd stIdConflict.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt idReq1 spanStx
      unless (← collectCount.get) == countBeforeId + 2 &&
          stIdRepeat.messages.toList.isEmpty &&
          (VersoRosetta.liveSourceExcerpt? stIdRepeat.env idReq1).any (·.snapshot.text == "updated line one!") do
        Lean.throwError "identical repeated live excerpt placement failed"
      -- Failing conflicting request (missing file or checkProfile? rejection) must NOT erase idReq1's snapshot.
      let stIdFailConflict ← runExCmd stIdRepeat.env none do
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveSourceExcerpt idReqMissing spanStx
            (checkProfile? := some fun _ => .error "should not erase idReq1")
      let idFailMsgs ← stIdFailConflict.messages.toList.mapM (·.data.toString)
      unless (VersoRosetta.liveSourceExcerpt? stIdFailConflict.env idReq1).any (·.snapshot.text == "updated line one!") &&
          idFailMsgs.any (·.contains "conflicting source excerpt identity: shared-id-key") do
        Lean.throwError m!"failing conflicting excerpt erased idReq1 or missed conflict warning: {repr idFailMsgs}"

      -- (g) checkProfile? rejection and missing-file failure erase stale liveSourceExcerpt? for the SAME request and warn.
      let stRejected ← runExCmd stTxCommit.env none do
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveSourceExcerpt ex1 spanStx
            (checkProfile? := some fun _ => .error "disallowed excerpt profile")
      let rejMsgs ← stRejected.messages.toList.mapM (·.data.toString)
      unless (VersoRosetta.liveSourceExcerpt? stRejected.env ex1).isNone &&
          rejMsgs.any (·.contains "disallowed excerpt profile") do
        Lean.throwError m!"checkProfile? rejection did not clear stale excerpt or warn: {repr rejMsgs}"
      IO.FS.removeFile srcFile
      let stDeleted ← runExCmd stTxCommit.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt ex1 spanStx
      let delMsgs ← stDeleted.messages.toList.mapM (·.data.toString)
      unless (VersoRosetta.liveSourceExcerpt? stDeleted.env ex1).isNone &&
          delMsgs.any (·.contains "live source excerpt failed:") do
        Lean.throwError m!"deleted external file did not clear stale excerpt or warn: {repr delMsgs}"
      let closeEx? ← VersoRosetta.closeLiveSession "ex-mock"
      unless closeEx?.any (·.complete) do
        Lean.throwError "ex-mock session did not close cleanly"

      -- (h) End-to-end real `lean --server` acceptance:
      --     (h1) Author inspects an external declaration, sees zero work on rollback,
      --          and sees updated source + new type error on reprojection.
      let declFile := exDir / "DeclSpec.lean"
      IO.FS.writeFile declFile "def doubleSpec (n : Nat) : Nat := n + n\n"
      let declEx : Rosetta.SourceExcerptRequest := {
        key := "ex-lean-decl", context := "ex-lean", target := .fileLines "DeclSpec.lean" 1 1 }
      let stLeanReg ← runExCmd env none do
        VersoRosetta.registerLiveProfile "ex-lean" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "lean", args := #["--server"], root := exDir, timeoutMs := 60000 }
          document? := some "_RosettaLiveEx.lean" })
      let stLeanAbort ← runExCmd stLeanReg.env none do
        let res ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveSourceExcerpt declEx spanStx
          return (none : Option Unit)
        unless res.isNone do Lean.throwError "expected rolled-back Lean excerpt scope"
      unless (VersoRosetta.liveSourceExcerpt? stLeanAbort.env declEx).isNone &&
          stLeanAbort.messages.toList.isEmpty do
        Lean.throwError "rolled-back Lean excerpt performed work"
      let stLeanDecl1 ← runExCmd stLeanReg.env none do
        let res ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveSourceExcerpt declEx spanStx
          return some ()
        unless res.isSome do Lean.throwError "expected committed Lean excerpt scope"
      let decl1Hovers := stLeanDecl1.infoState.trees.foldl (init := #[]) fun acc t =>
        collectHovers stLeanDecl1.infoState t acc
      unless (VersoRosetta.liveSourceExcerpt? stLeanDecl1.env declEx).any
            (·.snapshot.text == "def doubleSpec (n : Nat) : Nat := n + n") &&
          stLeanDecl1.messages.toList.isEmpty &&
          decl1Hovers.any (fun (_, md) => md.contains "DeclSpec.lean:1" && md.contains "doubleSpec") do
        Lean.throwError "real lean --server initial declaration excerpt mismatch"
      IO.FS.writeFile declFile "def doubleSpec (n : Nat) : Nat := \"bad\"\n"
      let stLeanDecl2 ← runExCmd stLeanDecl1.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt declEx spanStx
      let decl2Msgs ← stLeanDecl2.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless (VersoRosetta.liveSourceExcerpt? stLeanDecl2.env declEx).any
            (·.snapshot.text == "def doubleSpec (n : Nat) : Nat := \"bad\"") &&
          decl2Msgs.any (fun (s, t) =>
            s == .error && t.contains "[rosetta:ex-lean]" &&
            t.contains "DeclSpec.lean:1:" && t.contains "Type mismatch") do
        Lean.throwError m!"real lean --server edited declaration reprojection mismatch: {repr decl2Msgs}"

      --     (h2) Real `lean --server` dependency-edit staleness regression:
      --          editing ONLY `value.txt` included via `include_str` must surface the type error
      --          on explicit reprojection under the same registration with unchanged `Target.lean` text.
      let depTarget := exDir / "Target.lean"
      let depValue := exDir / "value.txt"
      IO.FS.writeFile depTarget "example : (include_str \"value.txt\") = \"A\" := rfl\n"
      IO.FS.writeFile depValue "A"
      let depEx : Rosetta.SourceExcerptRequest := {
        key := "ex-lean-dep", context := "ex-lean", target := .fileLines "Target.lean" 1 1 }
      let stDep1 ← runExCmd stLeanDecl2.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt depEx spanStx
      let some depSnap1 := VersoRosetta.liveSourceExcerpt? stDep1.env depEx
        | Lean.throwError "missing Target.lean excerpt on first projection"
      unless stDep1.messages.toList.isEmpty do
        Lean.throwError "expected a clean initial include_str projection"
      IO.FS.writeFile depValue "B"
      let stDep2 ← runExCmd stDep1.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt depEx spanStx
      let some depSnap2 := VersoRosetta.liveSourceExcerpt? stDep2.env depEx
        | Lean.throwError "missing Target.lean excerpt on second projection"
      let dep2Msgs ← stDep2.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless depSnap1.snapshot.text == depSnap2.snapshot.text &&
          dep2Msgs.any (fun (s, t) =>
            s == .error && t.contains "[rosetta:ex-lean]" && t.contains "Target.lean:1:") do
        Lean.throwError m!"dependency-only edit (value.txt A -> B) did not surface type error on reprojection (msgs={repr dep2Msgs})"

      -- A broken import prevents checking the selected declaration. Keep the
      -- preview and report the failure without assigning the import to line 2.
      let selected := "def bar : Nat := \"wrong\""
      let importEx := { depEx with key := "ex-import", target := .fileLines "Target.lean" 2 2 }
      IO.FS.writeFile depTarget s!"import NoSuchRosettaTestModule\n{selected}\n"
      let broken ← runExCmd stDep2.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt importEx spanStx
      let some preview := VersoRosetta.liveSourceExcerpt? broken.env importEx
        | Lean.throwError "fatal import lost the excerpt preview"
      let warnings ← broken.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      let hovers := broken.infoState.trees.foldl (init := #[]) fun acc t =>
        collectHovers broken.infoState t acc
      unless preview.snapshot.text == selected && preview.snapshot.incompleteReason?.isSome &&
          preview.snapshot.diagnostics.isEmpty && hovers.any (fun (_, md) => md.contains selected) &&
          warnings.any (fun (s, t) => s == .warning && t.contains "Analysis incomplete") do
        Lean.throwError m!"missing document-wide import failure or misplaced diagnostic: {repr warnings}"
      IO.FS.writeFile depTarget s!"import Init\n{selected}\ndef unrelated : Nat := \"other\"\n"
      let repaired ← runExCmd broken.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt importEx spanStx
      let msgs ← repaired.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless (VersoRosetta.liveSourceExcerpt? repaired.env importEx).any (fun ex =>
          ex.snapshot.text == selected && ex.snapshot.incompleteReason?.isNone) &&
          msgs.length == 1 && msgs.any (fun (s, t) =>
            s == .error && t.contains "Target.lean:2:" && t.contains "Type mismatch") do
        Lean.throwError m!"repaired import did not restore just the in-slice error: {repr msgs}"

      --     (h3) Real `lean --server` external bare-CR and CR-CR-LF rejection + CRLF acceptance on live path.
      let liveBareCR := exDir / "LiveBareCR.lean"
      let liveCRCRLF := exDir / "LiveCRCRLF.lean"
      let liveCRLF := exDir / "LiveCRLF.lean"
      IO.FS.writeFile liveBareCR "def foo := 0\rdef exampleTest : Nat := \"wrong\"\n"
      IO.FS.writeFile liveCRCRLF "def foo := 0\r\r\ndef exampleTest : Nat := \"wrong\"\n"
      IO.FS.writeFile liveCRLF "def foo := 0\r\ndef exampleTest : Nat := \"wrong\"\r\n"
      for (key, path) in #[("ex-lean-bare-cr", "LiveBareCR.lean"), ("ex-lean-crcrlf", "LiveCRCRLF.lean")] do
        let crEx : Rosetta.SourceExcerptRequest := {
          key, context := "ex-lean", target := .fileLines path 2 2 }
        let stCrBad ← runExCmd stDep2.env none do
          Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt crEx spanStx
        let crBadMsgs ← stCrBad.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
        unless (VersoRosetta.liveSourceExcerpt? stCrBad.env crEx).isNone &&
            crBadMsgs.any (fun (s, t) => s == .warning && t.contains "bare CR line ending") do
          Lean.throwError m!"live Lean excerpt accepted {path} bare CR: {repr crBadMsgs}"
      let crlfEx : Rosetta.SourceExcerptRequest := {
        key := "ex-lean-crlf", context := "ex-lean", target := .fileLines "LiveCRLF.lean" 2 2 }
      let stCrlfOk ← runExCmd stDep2.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt crlfEx spanStx
      let crlfMsgs ← stCrlfOk.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless (VersoRosetta.liveSourceExcerpt? stCrlfOk.env crlfEx).any
            (·.snapshot.text == "def exampleTest : Nat := \"wrong\"") &&
          crlfMsgs.any (fun (s, t) =>
            s == .error && t.contains "[rosetta:ex-lean]" && t.contains "Type mismatch") do
        Lean.throwError m!"live Lean CRLF excerpt missed expected type mismatch: {repr crlfMsgs}"

      --     (h4) Mixed `lspCode -> .definition -> lspCode` workflow on a static Lean overlay profile:
      --          `.definition` reuses the static overlay URI (invalidating warm code hover to safe fallback)
      --          even for an external declaration (`Nat.add`), and the following `lspCode` recovers cleanly.
      let mixCode1 : Rosetta.Request := {
        key := "mix-c1", context := "ex-lean", kind := .code, text := "def mixOne : Nat := 1\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let mixDefEx : Rosetta.SourceExcerptRequest := {
        key := "mix-def-add", context := "ex-lean", target := .definition "Nat.add" 0 }
      let mixCode2 : Rosetta.Request := {
        key := "mix-c2", context := "ex-lean", kind := .code, text := "def mixTwo : Nat := mixOne + 1\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let stMix1 ← runExCmd stLeanReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest mixCode1 spanStx
      let some mixId1 := VersoRosetta.Internal.livePrefixAnalysisId? stMix1.env "ex-lean"
        | Lean.throwError "mixed workflow step 1 missing active analysisId"
      unless (← VersoRosetta.Internal.liveActiveAnalysisId? "ex-lean") == some mixId1 &&
          stMix1.messages.toList.isEmpty do
        Lean.throwError "mixed workflow step 1 did not establish warm code overlay"
      let stMix2 ← runExCmd stMix1.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt mixDefEx spanStx
      unless (VersoRosetta.liveSourceExcerpt? stMix2.env mixDefEx).any
            (·.snapshot.text.contains "add") &&
          (VersoRosetta.Internal.livePrefixAnalysisId? stMix2.env "ex-lean").isNone &&
          (← VersoRosetta.Internal.liveActiveAnalysisId? "ex-lean").isNone do
        Lean.throwError "mixed workflow step 2 (.definition Nat.add) did not capture or invalidate warm code overlay"
      let stMix3 ← runExCmd stMix2.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest mixCode2 spanStx
      let some mixId2 := VersoRosetta.Internal.livePrefixAnalysisId? stMix3.env "ex-lean"
        | Lean.throwError "mixed workflow step 3 did not recover active analysisId"
      unless mixId2 != mixId1 &&
          (← VersoRosetta.Internal.liveActiveAnalysisId? "ex-lean") == some mixId2 &&
          stMix3.messages.toList.isEmpty do
        Lean.throwError "mixed workflow step 3 did not recover warm code overlay cleanly"

      let closeLeanEx? ← VersoRosetta.closeLiveSession "ex-lean"
      unless closeLeanEx?.any (·.complete) do
        Lean.throwError "ex-lean session did not close cleanly"

      -- (i) Retargeted symlinks, `.definition`, in-flight edits, `.documentCleanup` recovery, and bare CR:
      -- (i1) Retargeted symlink reflects updated target immediately.
      let symA := exDir / "target_a.mock"
      let symB := exDir / "target_b.mock"
      let symLink := exDir / "link.mock"
      IO.FS.writeFile symA "A\n"
      IO.FS.writeFile symB "B\n"
      let lnA ← IO.Process.output { cmd := "ln", args := #["-sf", symA.toString, symLink.toString] }
      unless lnA.exitCode == 0 do Lean.throwError "failed to create symlink A"
      let symEx : Rosetta.SourceExcerptRequest := {
        key := "ex-sym", context := "ex-retarget", target := .fileLines "link.mock" 1 1 }
      let symCollects ← IO.mkRef (0 : Nat)
      let mkSymProf : EIO Rosetta.ClientError Rosetta.ContextProfile := do
        let base := TestSupport.mockProfile "ex-retarget" "mock" "ws_tag" mockLsp exDir
        return { base with
          collectDiagnostics := fun _ _ => do
            symCollects.modify (· + 1)
            return { coverage := "mock", diagnostics := #[], tokens? := some .unsupported } }
      let stSymReg ← runExCmd env none do
        VersoRosetta.registerLiveContext "ex-retarget" { profile := mkSymProf }
      let stSym1 ← runExCmd stSymReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt symEx spanStx
      unless (VersoRosetta.liveSourceExcerpt? stSym1.env symEx).any (·.snapshot.text == "A") &&
          (← symCollects.get) == 1 do
        Lean.throwError "expected initial symlink capture 'A'"
      let lnB ← IO.Process.output { cmd := "ln", args := #["-sf", symB.toString, symLink.toString] }
      unless lnB.exitCode == 0 do Lean.throwError "failed to retarget symlink B"
      let stSym2 ← runExCmd stSym1.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt symEx spanStx
      unless (VersoRosetta.liveSourceExcerpt? stSym2.env symEx).any (·.snapshot.text == "B") &&
          (← symCollects.get) == 2 do
        Lean.throwError m!"retargeted symlink returned stale excerpt (collects={← symCollects.get}, text={repr ((VersoRosetta.liveSourceExcerpt? stSym2.env symEx).map (·.snapshot.text))})"

      -- (i1b) Server-resolved `.definition` targets reflect retargeted symlinks immediately.
      let defScopeMock ← IO.FS.realPath "../tests/lsp/mock_server.py"
      let defLink := exDir / "def_link.mock"
      let defFileA := exDir / "def_a.mock"
      let defFileB := exDir / "def_b.mock"
      IO.FS.writeFile defFileA "Needle\n"
      IO.FS.writeFile defFileB "Needle := new\n"
      let lnDefA ← IO.Process.output { cmd := "ln", args := #["-sf", defFileA.toString, defLink.toString] }
      unless lnDefA.exitCode == 0 do Lean.throwError "failed to create def symlink A"
      let defLinkUri := (System.Uri.pathToUri defLink : String)
      let defTargets := Lean.Json.mkObj [
        ("Needle", Lean.toJson #[Lean.Json.mkObj [
          ("uri", Lean.toJson defLinkUri),
          ("range", Lean.toJson ({ start := ⟨0, 0⟩, «end» := ⟨0, 6⟩ } : Lean.Lsp.Range))]])]
      let mkDefProf : EIO Rosetta.ClientError Rosetta.ContextProfile := pure {
        key := "ex-def-uncached", languageId := "mock"
        client := {
          command := "python3", args := #[defScopeMock.toString], root := exDir
          initializationOptions := Lean.Json.mkObj [
            ("mode", Lean.toJson "analysis"), ("definitionTargets", defTargets)] }
        overlay := Rosetta.AnalysisOverlay.static "probe_def.mock"
        collectDiagnostics := fun _ _ => pure { coverage := "mock", diagnostics := #[], tokens? := some .unsupported } }
      let defEx : Rosetta.SourceExcerptRequest := {
        key := "ex-def-k", context := "ex-def-uncached", target := .definition "Needle" 0 }
      let stDefReg ← runExCmd env none do
        VersoRosetta.registerLiveContext "ex-def-uncached" { profile := mkDefProf }
      let stDef1 ← runExCmd stDefReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt defEx spanStx
      unless (VersoRosetta.liveSourceExcerpt? stDef1.env defEx).any (·.snapshot.text == "Needle") do
        Lean.throwError "expected initial .definition capture 'Needle'"
      let lnDefB ← IO.Process.output { cmd := "ln", args := #["-sf", defFileB.toString, defLink.toString] }
      unless lnDefB.exitCode == 0 do Lean.throwError "failed to retarget def symlink B"
      let stDef2 ← runExCmd stDef1.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt defEx spanStx
      unless (VersoRosetta.liveSourceExcerpt? stDef2.env defEx).any (·.snapshot.text == "Needle := new") do
        Lean.throwError m!"retargeted .definition returned stale excerpt: {repr ((VersoRosetta.liveSourceExcerpt? stDef2.env defEx).map (·.snapshot.text))}"

      -- (i2) File modified OR deleted during collectDiagnostics is reflected cleanly on subsequent capture.
      let raceFile := exDir / "race.mock"
      let delRaceFile := exDir / "del_race.mock"
      IO.FS.writeFile raceFile "old\n"
      IO.FS.writeFile delRaceFile "ephemeral\n"
      let mutateOnce ← IO.mkRef true
      let deleteOnce ← IO.mkRef true
      let mkRaceProf : EIO Rosetta.ClientError Rosetta.ContextProfile := do
        let base := TestSupport.mockProfile "ex-race" "mock" "ws_tag" mockLsp exDir
        return { base with
          collectDiagnostics := fun doc _ => do
            if doc.uri.endsWith "race.mock" && (← mutateOnce.get) then
              mutateOnce.set false
              IO.FS.writeFile raceFile "new and longer\n"
            if doc.uri.endsWith "del_race.mock" && (← deleteOnce.get) then
              deleteOnce.set false
              IO.FS.removeFile delRaceFile
            return { coverage := "mock", diagnostics := #[], tokens? := some .unsupported } }
      let raceEx : Rosetta.SourceExcerptRequest := {
        key := "ex-race-k", context := "ex-race", target := .fileLines "race.mock" 1 1 }
      let delRaceEx : Rosetta.SourceExcerptRequest := {
        key := "ex-del-race-k", context := "ex-race", target := .fileLines "del_race.mock" 1 1 }
      let stRaceReg ← runExCmd env none do
        VersoRosetta.registerLiveContext "ex-race" { profile := mkRaceProf }
      discard <| runExCmd stRaceReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt raceEx spanStx
      let stRace2 ← runExCmd stRaceReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt raceEx spanStx
      unless (VersoRosetta.liveSourceExcerpt? stRace2.env raceEx).any (·.snapshot.text == "new and longer") do
        Lean.throwError m!"in-flight edit was not reflected on reprojection: {repr ((VersoRosetta.liveSourceExcerpt? stRace2.env raceEx).map (·.snapshot.text))}"
      discard <| runExCmd stRaceReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt delRaceEx spanStx
      let stDelRace2 ← runExCmd stRaceReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt delRaceEx spanStx
      let delRaceMsgs ← stDelRace2.messages.toList.mapM (·.data.toString)
      unless (VersoRosetta.liveSourceExcerpt? stDelRace2.env delRaceEx).isNone &&
          delRaceMsgs.any (·.contains "live source excerpt failed:") do
        Lean.throwError m!"in-flight deletion did not fail cleanly on reprojection: {repr delRaceMsgs}"

      -- (i3) Exhausted scoped `.documentCleanup` (`.queueFull`) must NOT wedge subsequent captures.
      let scopeMock ← IO.FS.realPath "../tests/lsp/mock_server.py"
      let satFile := exDir / "sat.mock"
      IO.FS.writeFile satFile "sat ok\n"
      let satOnce ← IO.mkRef true
      let satWrites ← IO.mkRef (#[] : Array (Task (Except Rosetta.ClientError Lean.Json)))
      let resumeTaskRef ← IO.mkRef (none : Option (Task (Except IO.Error Unit)))
      let mkSatProf : EIO Rosetta.ClientError Rosetta.ContextProfile := do
        return {
          key := "ex-sat", languageId := "mock"
          client := {
            command := "python3", args := #[scopeMock.toString], root := exDir
            initializationOptions := Lean.Json.mkObj [("mode", Lean.toJson "scope")]
            retainedNotificationMethods := #["test/scope-write-started"]
            maxQueuedMessages := 3, timeoutMs := 2000, closeTimeoutMs := 5000 }
          overlay := Rosetta.AnalysisOverlay.static "sat.mock"
          collectDiagnostics := fun doc _ => do
            if ← satOnce.get then
              satOnce.set false
              discard <| doc.client.request "test/scope-pause" Lean.Json.null 5000
              let payload := String.ofList (List.replicate (2 * 1024 * 1024) 'x')
              let blocked ← EIO.asTask (doc.client.request "test/scope-ping" (Lean.toJson payload) 15000) .dedicated
              discard <| doc.client.waitForNotification "test/scope-write-started" (fun _ => true) 5000
              -- 3 fillers saturate `maxQueuedMessages := 3`; the 4th guarantees `.queueFull`.
              let f1 ← EIO.asTask (doc.client.request "test/scope-ping" Lean.Json.null 15000) .dedicated
              let f2 ← EIO.asTask (doc.client.request "test/scope-ping" Lean.Json.null 15000) .dedicated
              let f3 ← EIO.asTask (doc.client.request "test/scope-ping" Lean.Json.null 15000) .dedicated
              let f4 ← EIO.asTask (doc.client.request "test/scope-ping" Lean.Json.null 15000) .dedicated
              satWrites.set #[blocked, f1, f2, f3, f4]
              discard <| IO.waitAny [f1, f2, f3, f4]
              -- Resume peer after scoped close timeout (2000ms) has expired, before session closeTimeoutMs (5000ms).
              let rt ← IO.asTask (prio := .dedicated) do
                IO.sleep 3000
                IO.FS.writeFile (exDir / "resume") ""
              resumeTaskRef.set (some rt)
            return { coverage := "mock", diagnostics := #[], tokens? := some .unsupported } }
      let satEx : Rosetta.SourceExcerptRequest := {
        key := "ex-sat-k", context := "ex-sat", target := .fileLines "sat.mock" 1 1 }
      let stSatReg ← runExCmd env none do
        VersoRosetta.registerLiveContext "ex-sat" { profile := mkSatProf }
      let stSat1 ← runExCmd stSatReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt satEx spanStx
      if let some rt ← resumeTaskRef.get then
        discard <| IO.wait rt
      for t in ← satWrites.get do
        discard <| IO.wait t
      let sat1Msgs ← stSat1.messages.toList.mapM (·.data.toString)
      unless sat1Msgs.any (fun m => m.contains "live source excerpt failed:" && m.contains "document cleanup failed") do
        Lean.throwError m!"expected documentCleanup warning on queue saturation, got: {repr sat1Msgs}"
      -- Subsequent capture must succeed cleanly (never stuck on `document is awaiting close`).
      let stSat2 ← runExCmd stSatReg.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt satEx spanStx
      let sat2Msgs ← stSat2.messages.toList.mapM (·.data.toString)
      unless sat2Msgs.isEmpty &&
          (VersoRosetta.liveSourceExcerpt? stSat2.env satEx).any (·.snapshot.text == "sat ok") do
        Lean.throwError m!"subsequent capture after documentCleanup stayed wedged: {repr sat2Msgs}"

      -- (i4) Consistent bare-CR boundary in projectSourceSnapshotToEditor with and without EditorSourceIndex.
      let crSource := "test\rABC"
      let crFileMap := Lean.FileMap.ofString crSource
      let crCtx : Lean.Elab.Command.Context :=
        { fileName := "<cr-excerpt>", fileMap := crFileMap, snap? := none, cancelTk? := none }
      let crSpan := Lean.Syntax.atom (.synthetic ⟨0⟩ ⟨4⟩ true) ""
      let crSnap : Rosetta.SourceSnapshot := {
        uri := "file:///tmp/cr.rs", range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩, text := "abc", languageId := "rust"
        tokens := .unsupported
        diagnostics := #[{ range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩, severity? := some .warning, message := "cr-warn" }]
        queries := #[] }
      let (_, stCrWith) ← ((Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectSourceSnapshotToEditor "cr" crSnap crSpan
            (some (VersoRosetta.EditorSourceIndex.ofString crSource))).run crCtx).run
        (Lean.Elab.Command.mkState env {} liveServerOpts)
      let (_, stCrWithout) ← ((Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectSourceSnapshotToEditor "cr" crSnap crSpan none).run crCtx).run
        (Lean.Elab.Command.mkState env {} liveServerOpts)
      let crHoversWith := stCrWith.infoState.trees.foldl (init := #[]) fun acc t =>
        collectHovers stCrWith.infoState t acc
      let crHoversWithout := stCrWithout.infoState.trees.foldl (init := #[]) fun acc t =>
        collectHovers stCrWithout.infoState t acc
      unless stCrWith.messages.toList.length == 1 && stCrWithout.messages.toList.length == 1 &&
          crHoversWith.size == 1 && crHoversWithout.size == 1 do
        Lean.throwError m!"projectSourceSnapshotToEditor bare-CR boundary mismatch (with={stCrWith.messages.toList.length}/{crHoversWith.size}, without={stCrWithout.messages.toList.length}/{crHoversWithout.size})"

      for ctxName in #["ex-retarget", "ex-def-uncached", "ex-race", "ex-sat"] do
        let rep? ← VersoRosetta.closeLiveSession ctxName
        unless rep?.all (·.complete) do
          Lean.throwError m!"session {ctxName} did not close cleanly"

  finally
    let reports ← VersoRosetta.closeLiveSessions
    for (ctxName, report) in reports do
      unless report.complete do
        Lean.throwError m!"live session {ctxName} did not close cleanly: {repr report.errors}"

end VersoRosettaTestSuite.LiveSourceExcerpts
