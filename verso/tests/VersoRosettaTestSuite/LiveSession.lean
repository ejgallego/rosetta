/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import RosettaProverProfiles
import TestSupport

open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace VersoRosettaTestSuite.LiveSession

private unsafe def withTestSideEffectImpl {α : Type} (act : BaseIO Unit) (result : α) : α :=
  unsafeBaseIO do
    act
    return result

@[implemented_by withTestSideEffectImpl]
private def withTestSideEffect {α : Type} (_act : BaseIO Unit) (result : α) : α := result


-- Live persistent-server editor mode: inert off/outside server, live lean --server projection,
-- prefix memoization, warm edit updates, graceful errors, and clean teardown.
run_cmd do
  let env ← Lean.getEnv
  let baseOpts ← Lean.getOptions
  let elabOpts (opts : Lean.Options) (input : String) :=
    TestSupport.elabWithInfo env opts input "<live-test>"
  let collectHovers := TestSupport.collectHovers
  let serverOpts := Lean.Elab.inServer.set baseOpts true
  let liveServerOpts := TestSupport.liveServerOpts baseOpts
  let liveBatchOpts := VersoRosetta.rosetta.live.set baseOpts true
  let mockLsp ← TestSupport.mockLspPath
  try
    -- 1. Inert when rosetta.live = false (even in server) OR when Elab.inServer = false (batch build).
    let neverLaunched := String.intercalate "\n" [
      "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta",
      "run_cmd VersoRosetta.registerLiveContext \"never\" {",
      "  profile := Rosetta.ProverProfiles.leanProfile \"never\" {",
      "    client := { command := \"/nonexistent/rosetta-never-spawn\", args := #[\"--server\"], root := \".\" } } }",
      "#docs (Genre.Manual) inertDoc \"Inert\" :=",
      ":::::::",
      "```lspCode \"b\" (context := \"never\")",
      "def x := 1",
      "```",
      "",
      "```lspCode \"b2\" (context := \"never\")",
      "def y := 2",
      "```",
      ":::::::",
      ""]
    for opts in #[serverOpts, liveBatchOpts] do
      let (msgs, _, inertEnv) ← elabOpts opts neverLaunched
      unless msgs.toList.isEmpty do
        let texts ← msgs.toList.mapM (·.data.toString)
        Lean.throwError m!"inert live mode emitted unexpected messages: {repr texts}"
      unless (VersoRosetta.Internal.editorSemanticTokens inertEnv).isEmpty do
        Lean.throwError "inert live mode emitted unexpected semantic tokens"
    -- Graceful warning (not fatal error) when live server fails to launch under inServer + rosetta.live:
    -- startup failure latches so two blocks emit exactly ONE warning mentioning the failing executable.
    let (failMsgs, _, failEnv) ← elabOpts liveServerOpts neverLaunched
    unless (VersoRosetta.Internal.editorSemanticTokens failEnv).isEmpty do
      Lean.throwError "failed live startup emitted unexpected semantic tokens"
    let failList ← failMsgs.toList.mapM fun m => return (m.severity, ← m.data.toString)
    let startupWarns := failList.filter fun (s, t) =>
      s == .warning && t.contains "[rosetta:never] live analysis failed:" && t.contains "/nonexistent/rosetta-never-spawn"
    unless startupWarns.length == 1 && !failMsgs.hasErrors do
      Lean.throwError m!"expected exactly one startup failure warning with executable name, got: {repr failList}"

    -- 2. Live multi-block Lean 4 projection via real `lean --server` with persistent warm session.
    IO.FS.withTempDir fun temporary => do
      let dir ← IO.FS.realPath temporary
      let mkDoc (proofLine refName : String) : String := String.intercalate "\n" [
        "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta",
        "run_cmd VersoRosetta.registerLiveProfile \"live-lean\" (Rosetta.ProverProfiles.leanProfile · {",
        s!"    client := \{ command := \"lean\", args := #[\"--server\"], root := {repr dir.toString}, timeoutMs := 60000 }",
        "    document? := some \"_RosettaLiveTest.lean\"",
        "    preamble := \"open Nat\" })",
        "#docs (Genre.Manual) liveDoc \"Live Lean\" :=",
        ":::::::",
        "```lspCode \"defs\" (context := \"live-lean\")",
        "structure Box where",
        "  val : Nat",
        "def step (n : Nat) : Nat := succ n",
        "def myBox : Box := ⟨step 1⟩",
        "```",
        "",
        "```lspCode \"proof\" (context := \"live-lean\")",
        proofLine,
        "```",
        "",
        s!"See \{lspRef \"ref-step\" (context := \"live-lean\")}[`step`] and \{lspRef \"ref-extra\" (context := \"live-lean\")}[`{refName}`].",
        ":::::::",
        ""]
      -- First pass: type error in proof block + unknown ref + valid ref-step.
      let erroredDoc := mkDoc "def broken : Nat := \"oops\"" "missing_ident_xyz"
      let (errMsgs, errInfo, _) ← elabOpts liveServerOpts erroredDoc
      let errList ← errMsgs.toList.mapM fun m => return (m.severity, m.pos, m.endPos, ← m.data.toString)
      -- Line 15 (0-based) = 1-based line 16: `def broken : Nat := "oops"` (col 20..26 is `"oops"`).
      unless errList.any (fun (s, p, ep?, t) =>
          s == .error && p.line == 16 && ep?.any (·.line == 16) &&
          t.contains "[rosetta:live-lean]" && t.contains "Type mismatch") do
        Lean.throwError m!"missing or misplaced live Lean error diagnostic: {repr errList}"
      -- Line 18 (0-based) = 1-based line 19: ref-extra `missing_ident_xyz`.
      unless errList.any (fun (s, p, _, t) =>
          s == .error && p.line == 19 && t.contains "missing_ident_xyz") do
        Lean.throwError m!"missing or misplaced live Lean reference error: {repr errList}"
      let errHovers := errInfo.trees.foldl (init := #[]) fun acc t => collectHovers errInfo t acc
      unless errHovers.any (fun (_, md) => md.contains "step (n : Nat) : Nat") do
        Lean.throwError m!"missing live Lean CustomHover for ref-step: {repr (errHovers.map (·.2))}"

      -- Second pass (warm session edit): fix proof and ref-extra -> zero errors + myBox.val hover + semantic tokens!
      let fixedDoc := mkDoc "theorem ex : myBox.val = 2 := rfl" "myBox.val"
      let (okMsgs, okInfo, okEnv) ← elabOpts liveServerOpts fixedDoc
      unless okMsgs.toList.isEmpty do
        let texts ← okMsgs.toList.mapM (·.data.toString)
        Lean.throwError m!"fixed live Lean doc still emitted diagnostics: {repr texts}"
      let okHovers := okInfo.trees.foldl (init := #[]) fun acc t => collectHovers okInfo t acc
      unless okHovers.any (fun (_, md) => md.contains "step (n : Nat) : Nat") &&
          okHovers.any (fun (_, md) => md.contains "Box.val") do
        Lean.throwError m!"missing live Lean CustomHover after edit: {repr (okHovers.map (·.2))}"
      let okSemToks := VersoRosetta.Internal.editorSemanticTokens okEnv
      let fixedIdx := Rosetta.SourceIndex.ofString fixedDoc
      let hasLiveTok (line colStart colEnd : Nat) (kind : Lean.Lsp.SemanticTokenType) : Bool :=
        match fixedIdx.byteRange? ⟨⟨line, colStart⟩, ⟨line, colEnd⟩⟩ with
        | some (s, e) => okSemToks.any fun t => t.range.start == ⟨s⟩ && t.range.stop == ⟨e⟩ && t.type == kind
        | none => false
      -- Line 8: `structure Box where`, Line 10: `def step (n : Nat) : Nat := succ n`, Line 15: `theorem ex : myBox.val = 2 := rfl`.
      unless hasLiveTok 8 0 9 .keyword && hasLiveTok 10 0 3 .keyword &&
          hasLiveTok 10 10 11 .variable && hasLiveTok 10 33 34 .variable &&
          hasLiveTok 15 0 7 .keyword && hasLiveTok 15 19 22 .property do
        Lean.throwError m!"missing expected live Lean semantic tokens (total {okSemToks.size})"
      unless (← dir.readDir).isEmpty do
        Lean.throwError "live Lean scratch overlay wrote files into root directory"
      let leanClose? ← VersoRosetta.closeLiveSession "live-lean"
      unless leanClose?.any (·.complete) do
        Lean.throwError s!"expected complete CloseReport for live-lean, got: {repr (leanClose?.map (·.errors))}"

    -- 3. Astra regressions:
    -- (a) Cancelled token must suppress cached hits (no duplicate diagnostic emitted).
    IO.FS.withTempDir fun temporary => do
      let dir ← IO.FS.realPath temporary
      let cancel ← IO.CancelToken.new
      let runWithToken (env0 : Lean.Environment) : Lean.Elab.Command.CommandElabM (Lean.MessageLog × Lean.Environment) := do
        let fileMap := Lean.FileMap.ofString "def broken : Nat := \"oops\"\n"
        let ctx : Lean.Elab.Command.Context := {
          fileName := "<cancel-cache>", fileMap, snap? := none, cancelTk? := some cancel }
        let st := Lean.Elab.Command.mkState env0 {} liveServerOpts
        let act : Lean.Elab.Command.CommandElabM Unit := do
          VersoRosetta.registerLiveContext "cancel-cache" {
            profile :=
              Rosetta.ProverProfiles.leanProfile "cancel-cache" {
                client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
                document? := some "CancelCache.lean" } }
          let req : Rosetta.Request := {
            key := "k1", context := "cancel-cache", kind := .code
            text := "def broken : Nat := \"oops\"\n"
            origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
          Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing
          cancel.set
          -- Second call with the same cached prefix after cancellation must NOT project.
          Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing
        let (_, st') ← (act.run ctx).run st
        return (st'.messages, st'.env)
      let (msgs, _) ← runWithToken env
      unless msgs.toList.length == 1 do
        let texts ← msgs.toList.mapM (·.data.toString)
        Lean.throwError m!"cancelled cache hit emitted extra diagnostics (expected 1): {repr texts}"
      let closeRep? ← VersoRosetta.closeLiveSession "cancel-cache"
      unless closeRep?.any (·.complete) do
        Lean.throwError "cancel-cache session did not close cleanly"

    -- (b) Dynamic workspace root change invalidates cache before lookup (never serves old workspace).
    IO.FS.withTempDir fun temporary => do
      let base ← IO.FS.realPath temporary
      let dirA := base / "wsA"
      let dirB := base / "wsB"
      IO.FS.createDir dirA
      IO.FS.createDir dirB
      let rootRef ← IO.mkRef dirA
      let mkMockProfile (ctxName : String) (envVars : Array (String × Option String)) : EIO Rosetta.ClientError Rosetta.ContextProfile := do
        let root ← rootRef.get
        return TestSupport.mockProfile ctxName "mock" "ws_tag" mockLsp root (env := envVars)
      let fileMap := Lean.FileMap.ofString "abc\n"
      let cmdCtx : Lean.Elab.Command.Context := {
        fileName := "<ws-switch>", fileMap, snap? := none, cancelTk? := none }
      let req (ctxName : String) : Rosetta.Request := {
        key := "k", context := ctxName, kind := .code, text := "abc\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actWs : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "ws-switch" { profile := mkMockProfile "ws-switch" #[] }
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "ws-switch") Lean.Syntax.missing
        rootRef.set dirB
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "ws-switch") Lean.Syntax.missing
      let (_, stWs) ← (actWs.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let wsTexts ← stWs.messages.toList.mapM (·.data.toString)
      unless wsTexts.any (·.contains "from-wsA") && wsTexts.any (·.contains "from-wsB") do
        Lean.throwError m!"workspace switch served stale cache instead of re-analyzing wsB: {repr wsTexts}"

      -- (c) Terminal transport error (malformed JSON -> protocol) evicts the retired client so the next request succeeds.
      rootRef.set dirA
      let actRecover : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "proto-recover" { profile := mkMockProfile "proto-recover" #[("BAD_ONCE", some "1")] }
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "proto-recover") Lean.Syntax.missing
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "proto-recover") Lean.Syntax.missing
      let (_, stRec) ← (actRecover.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let recTexts ← stRec.messages.toList.mapM (·.data.toString)
      unless recTexts.any (·.contains "live analysis failed:") && recTexts.any (·.contains "from-wsA") do
        Lean.throwError m!"retired transport was not evicted after protocol failure: {repr recTexts}"

      -- (e) Re-registering with a changed preamble invalidates the prefix cache while reusing the warm client.
      let leanFileMap := Lean.FileMap.ofString "def consumer : Nat := base\n"
      let leanCmdCtx : Lean.Elab.Command.Context := {
        fileName := "<preamble-switch>", fileMap := leanFileMap, snap? := none, cancelTk? := none }
      let consumerReq : Rosetta.Request := {
        key := "c", context := "preamble-switch", kind := .code, text := "def consumer : Nat := base\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let mkPreambleReg (pre : String) : Lean.Elab.Command.CommandElabM Unit :=
        VersoRosetta.registerLiveContext "preamble-switch" {
          profile := Rosetta.ProverProfiles.leanProfile "preamble-switch" {
            client := { command := "lean", args := #["--server"], root := dirA, timeoutMs := 60000 }
            document? := some "PreambleSwitch.lean", preamble := pre } }
      let (_, stRegPre1) ← ((mkPreambleReg "def base : Nat := 1\n").run leanCmdCtx).run
        (Lean.Elab.Command.mkState env {} liveServerOpts)
      let (_, stPre1) ← ((Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest consumerReq Lean.Syntax.missing).run leanCmdCtx).run
        (Lean.Elab.Command.mkState stRegPre1.env {} liveServerOpts)
      unless stPre1.messages.toList.isEmpty do
        let ts ← stPre1.messages.toList.mapM (·.data.toString)
        Lean.throwError m!"expected clean Nat preamble, got: {repr ts}"
      let (_, stRegPre2) ← ((mkPreambleReg "def base : String := \"oops\"\n").run leanCmdCtx).run
        (Lean.Elab.Command.mkState env {} liveServerOpts)
      let (_, stPre2) ← ((Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest consumerReq Lean.Syntax.missing).run leanCmdCtx).run
        (Lean.Elab.Command.mkState stRegPre2.env {} liveServerOpts)
      let pre2Texts ← stPre2.messages.toList.mapM (·.data.toString)
      unless pre2Texts.any (·.contains "Type mismatch") do
        Lean.throwError m!"re-registration preamble change served stale cache: {repr pre2Texts}"

      -- (e2) Local `.staleDocument` recovery on a healthy client resets the DocumentSession
      -- without cold-restarting the LSP server, clears stale LiveChain history, does not
      -- loop when `.staleDocument` persists on a healthy client, and still falls back to a
      -- fresh server restart when transport death coincides with `.staleDocument` (either on
      -- the initial attempt or during local retry).
      let staleDocs ← IO.mkRef (#[] : Array Rosetta.Document)
      -- 0 = ok, 1 = transient stale (alive), 2 = persistent stale (alive),
      -- 3 = dead client + stale on initial attempt, 4 = alive stale then dead client + stale on local retry
      let staleMode ← IO.mkRef (0 : Nat)
      let staleProf : Rosetta.ContextProfile := {
        key := "stale-recover", languageId := "mock"
        client := { command := "python3", args := #[mockLsp.toString, "ws_hover"], root := dirA.toString, timeoutMs := 15000 }
        overlay := Rosetta.AnalysisOverlay.static "StaleRecover.mock"
        collectDiagnostics := fun doc _ => do
          staleDocs.modify (·.push doc)
          let mode ← staleMode.get
          if mode == 1 then
            staleMode.set 0
            throw <| Rosetta.ClientError.staleDocument doc.uri doc.version none
          else if mode == 2 then
            throw <| Rosetta.ClientError.staleDocument doc.uri doc.version none
          else if mode == 3 then
            staleMode.set 0
            discard <| doc.client.close
            throw <| Rosetta.ClientError.staleDocument doc.uri doc.version none
          else if mode == 4 then
            staleMode.set 3
            throw <| Rosetta.ClientError.staleDocument doc.uri doc.version none
          return { coverage := "stale-recover", diagnostics := #[] } }
      let staleReq1 : Rosetta.Request := {
        key := "s1", context := "stale-recover", kind := .code, text := "alpha\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let staleReq2 : Rosetta.Request := {
        key := "s2", context := "stale-recover", kind := .code, text := "beta\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actStale : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "stale-recover" { profile := pure staleProf }
        -- Run 1: warm up session & cache [s1].
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest staleReq1 Lean.Syntax.missing
        -- Run 2: fail once with `.staleDocument` -> recovers locally on the SAME Client with fresh version.
        staleMode.set 1
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest staleReq2 Lean.Syntax.missing
      let (_, stStale) ← (actStale.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let staleMsgs ← stStale.messages.toList.mapM (·.data.toString)
      let seenStaleDocs ← staleDocs.get
      let some d0 := seenStaleDocs[0]?
        | Lean.throwError "local .staleDocument recovery recorded no documents"
      let sameClientAlive ← match seenStaleDocs with
        | #[d0, d1, d2] => do
          let alive0 ← d0.client.isAlive
          pure (d2.belongsTo d0.client && d2.version > d1.version && alive0)
        | _ => pure false
      unless staleMsgs.isEmpty && sameClientAlive do
        Lean.throwError m!"local .staleDocument recovery failed or restarted client: msgs={repr staleMsgs}, versions={repr (seenStaleDocs.map (·.version))}"
      -- LiveChain was cleared on `.staleDocument` recovery (only [s1, s2] recorded -> size 1, NOT 2).
      unless (← VersoRosetta.Internal.liveSessionCacheSize "stale-recover") == 1 do
        Lean.throwError s!"local .staleDocument recovery did not clear prior chain: size={← VersoRosetta.Internal.liveSessionCacheSize "stale-recover"}"
      -- Persistent `.staleDocument` fails after the single local retry with a warning and keeps the client alive.
      staleMode.set 2
      let (_, stStalePersist) ← ((Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { staleReq2 with key := "s3" } Lean.Syntax.missing).run cmdCtx).run
        (Lean.Elab.Command.mkState stStale.env {} liveServerOpts)
      let stalePersistMsgs ← stStalePersist.messages.toList.mapM (·.data.toString)
      let stalePersistDocs ← staleDocs.get
      let persistSameClient := match stalePersistDocs[4]? with
        | some d4 => d4.belongsTo d0.client
        | none => false
      unless stalePersistMsgs.any (·.contains "live analysis failed:") &&
          (← d0.client.isAlive) && stalePersistDocs.size == 5 && persistSameClient do
        Lean.throwError m!"persistent .staleDocument did not stop after single local retry: msgs={repr stalePersistMsgs}, count={stalePersistDocs.size}"
      -- Dead client coinciding with `.staleDocument` on initial attempt restarts on a fresh Client.
      staleMode.set 3
      let (_, stStaleDeadInit) ← ((Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { staleReq2 with key := "s4" } Lean.Syntax.missing).run cmdCtx).run
        (Lean.Elab.Command.mkState stStale.env {} liveServerOpts)
      let staleDeadInitMsgs ← stStaleDeadInit.messages.toList.mapM (·.data.toString)
      let staleDeadInitDocs ← staleDocs.get
      let some dRestart1 := staleDeadInitDocs[6]?
        | Lean.throwError s!"dead-client initial .staleDocument did not restart: count={staleDeadInitDocs.size}"
      unless staleDeadInitMsgs.isEmpty && !dRestart1.belongsTo d0.client && (← dRestart1.client.isAlive) do
        Lean.throwError m!"dead-client initial .staleDocument restart mismatch: msgs={repr staleDeadInitMsgs}, count={staleDeadInitDocs.size}"
      -- Client dying during local `.staleDocument` retry also restarts cleanly on a fresh Client.
      staleMode.set 4
      let (_, stStaleDeadRetry) ← ((Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { staleReq2 with key := "s5" } Lean.Syntax.missing).run cmdCtx).run
        (Lean.Elab.Command.mkState stStaleDeadInit.env {} liveServerOpts)
      let staleDeadRetryMsgs ← stStaleDeadRetry.messages.toList.mapM (·.data.toString)
      let staleDeadRetryDocs ← staleDocs.get
      let some dRestart2 := staleDeadRetryDocs[9]?
        | Lean.throwError s!"dead-client retry .staleDocument did not restart: count={staleDeadRetryDocs.size}"
      unless staleDeadRetryMsgs.isEmpty && !dRestart2.belongsTo dRestart1.client && (← dRestart2.client.isAlive) do
        Lean.throwError m!"dead-client retry .staleDocument restart mismatch: msgs={repr staleDeadRetryMsgs}, count={staleDeadRetryDocs.size}"
      discard <| VersoRosetta.closeLiveSession "stale-recover"

      -- (f) Incomplete CloseReport during automatic client replacement is propagated as a warning.
      let holderRelease := base / "release-holder"
      let holderDone := base / "holder-done"
      let leakReq (ctx key text : String) : Rosetta.Request := {
        context := ctx, key, kind := .code, text
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      -- (f1) Uncancelled cleanup failure on block 2 logs cleanup warning AND retains block 2 in livePrefixExt
      -- so the recovered prover on block 3 receives all three blocks in order.
      let holderRelease1 := dirA / "release-holder-1"
      let holderDone1 := dirA / "holder-done-1"
      let leakRoot1 ← IO.mkRef dirA
      let recoveredTexts ← IO.mkRef (#[] : Array String)
      let actLeak1 : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "leak-replace-active" {
          profile := do
            let root ← leakRoot1.get
            let hold := if root == dirA then "1" else "0"
            return TestSupport.mockProfile "leak-replace-active" "mock" "hold_stdio" mockLsp root
              (env := #[("ROSETTA_RELEASE", some holderRelease1.toString),
                        ("ROSETTA_DONE", some holderDone1.toString),
                        ("ROSETTA_HOLD", some hold)])
              (onText? := some fun t => recoveredTexts.modify (·.push t)) }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "leak-replace-active" "b1" "def first := 1\n") Lean.Syntax.missing
        leakRoot1.set dirB
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "leak-replace-active" "b2" "def second := first\n") Lean.Syntax.missing
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "leak-replace-active" "b3" "#check second\n") Lean.Syntax.missing
      let (_, stLeak1) ← try
          (actLeak1.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
        finally
          discard <| VersoRosetta.closeLiveSession "leak-replace-active"
          IO.FS.writeFile holderRelease1 "go\n"
          discard <| TestSupport.waitForPath holderDone1 3000
      let leak1Texts ← stLeak1.messages.toList.mapM (·.data.toString)
      unless leak1Texts.any (fun t => t.contains "live analysis failed:" && t.contains "cleanup") do
        Lean.throwError m!"incomplete CloseReport during uncancelled automatic replacement was dropped: {repr leak1Texts}"
      let seenOverlays ← recoveredTexts.get
      unless seenOverlays.size == 2 do
        Lean.throwError m!"expected 2 analyzed overlays (b1 and recovered b3), got {seenOverlays.size}"
      let recovered := seenOverlays[1]!
      match TestSupport.indexOf? recovered "def first := 1",
          TestSupport.indexOf? recovered "def second := first",
          TestSupport.indexOf? recovered "#check second" with
      | some i1, some i2, some i3 =>
        unless i1 < i2 && i2 < i3 do
          Lean.throwError m!"recovered overlay blocks out of order: {repr recovered}"
      | _, _, _ =>
        Lean.throwError m!"recovered overlay omitted block(s) after uncancelled cleanup failure: {repr recovered}"
      -- (f1b) Post-admission `matchesConfig` failure (e.g. root with embedded NUL throwing during
      -- canonicalization) logs a warning AND retains block 2 in `livePrefixExt` so block 3 recovers
      -- with all three blocks in order.
      let cfgRootRef ← IO.mkRef dirA
      let cfgOverlays ← IO.mkRef (#[] : Array String)
      let passMockCheck : Rosetta.ContextProfile → Except String Unit := fun p =>
        if p.languageId == "mock" then .ok () else .error s!"unexpected language {p.languageId}"
      let actCfgFail : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "matches-config-recover" {
          profile := do
            let root ← cfgRootRef.get
            return TestSupport.mockProfile "matches-config-recover" "mock" "ws_tag" mockLsp root
              (onText? := some fun t => cfgOverlays.modify (·.push t)) }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "matches-config-recover" "b1" "first\n")
            Lean.Syntax.missing (checkProfile? := some passMockCheck)
        cfgRootRef.set (System.FilePath.mk "ws\x00bad")
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "matches-config-recover" "b2" "second\n")
            Lean.Syntax.missing (checkProfile? := some passMockCheck)
        cfgRootRef.set dirA
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "matches-config-recover" "b3" "third\n")
            Lean.Syntax.missing (checkProfile? := some passMockCheck)
      let (_, stCfgFail) ← try
          (actCfgFail.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
        finally
          discard <| VersoRosetta.closeLiveSession "matches-config-recover"
      let cfgFailMsgs ← stCfgFail.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless cfgFailMsgs.any (fun (s, t) => s == .warning && t.contains "live analysis failed:") do
        Lean.throwError m!"post-admission matchesConfig failure did not emit warning: {repr cfgFailMsgs}"
      let cfgSeen ← cfgOverlays.get
      unless cfgSeen.size == 2 do
        Lean.throwError m!"expected 2 analyzed overlays for matchesConfig recovery (b1 and b3), got {cfgSeen.size}: {repr cfgSeen}"
      let cfgRecovered := cfgSeen[1]!
      match TestSupport.indexOf? cfgRecovered "first\n",
          TestSupport.indexOf? cfgRecovered "second\n",
          TestSupport.indexOf? cfgRecovered "third\n" with
      | some i1, some i2, some i3 =>
        unless i1 < i2 && i2 < i3 do
          Lean.throwError m!"matchesConfig recovered overlay blocks out of order: {repr cfgRecovered}"
      | _, _, _ =>
        Lean.throwError m!"matchesConfig recovered overlay omitted block(s): {repr cfgSeen}"
      -- (f2) Cancelled cleanup failure during replacement still surfaces the cleanup warning.
      let leakRootRef ← IO.mkRef dirA
      let leakCancel ← IO.CancelToken.new
      let actLeak : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "leak-replace" {
          profile := do
            let root ← leakRootRef.get
            if root == dirB then
              -- Cancel while replacement is closing the old client; cleanup failure must still surface.
              let _ ← BaseIO.asTask (prio := .dedicated) do
                IO.sleep 150
                leakCancel.set
            return TestSupport.mockProfile "leak-replace" "mock" "hold_stdio" mockLsp root
              (env := #[("ROSETTA_RELEASE", some holderRelease.toString),
                        ("ROSETTA_DONE", some holderDone.toString),
                        ("ROSETTA_HOLD", some "1")]) }
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "leak-replace") Lean.Syntax.missing
        leakRootRef.set dirB
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "leak-replace") Lean.Syntax.missing
      let (_, stLeak) ← try
          (actLeak.run { cmdCtx with cancelTk? := some leakCancel }).run (Lean.Elab.Command.mkState env {} liveServerOpts)
        finally
          IO.FS.writeFile holderRelease "go\n"
          discard <| TestSupport.waitForPath holderDone 3000
      let leakTexts ← stLeak.messages.toList.mapM (·.data.toString)
      unless leakTexts.any (fun t => t.contains "live analysis failed:" && t.contains "cleanup") do
        Lean.throwError m!"incomplete CloseReport during cancelled automatic replacement was dropped: {repr leakTexts}"

      -- (g) Provider failure arriving after cancellation suppresses warning and prefix pollution.
      let lateCancel ← IO.CancelToken.new
      let actLateCancel : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "late-cancel" {
          profile := do
            lateCancel.set
            throw <| Rosetta.ClientError.invalidInput "late provider error" }
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "late-cancel") Lean.Syntax.missing
      let (_, stLate) ← (actLateCancel.run { cmdCtx with cancelTk? := some lateCancel }).run
        (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless stLate.messages.toList.isEmpty do
        let ts ← stLate.messages.toList.mapM (·.data.toString)
        Lean.throwError m!"provider failure after cancellation still emitted warning: {repr ts}"

    -- (d) Fresh-overlay profiles (e.g. Isabelle unversioned PIDE/decoration) allocate a new URI per edit
    -- and never consume an earlier edit's trailer evidence.
    IO.FS.withTempDir fun temporary => do
      let dir := (← IO.FS.realPath temporary) / "root+dir"
      IO.FS.createDir dir
      let isabelleMock ← IO.FS.realPath "../tests/lsp/mock_server.py"
      let fileMap := Lean.FileMap.ofString "typedecl running\n"
      let cmdCtx : Lean.Elab.Command.Context := {
        fileName := "<isabelle-live>", fileMap, snap? := none, cancelTk? := none }
      let isaProfile : EIO Rosetta.ClientError Rosetta.ContextProfile := do
        let p ← Rosetta.ProverProfiles.isabelleProfile "isa-live" {
          executable := "isabelle", root := dir, readinessTimeoutMs := 400, timeoutMs := 5000 }
        return { p with client := { p.client with
          command := "python3", args := #[isabelleMock.toString]
          initializationOptions := Lean.Json.mkObj [("mode", "isabelle")] } }
      let r1 : Rosetta.Request := {
        key := "b", context := "isa-live", kind := .code, text := "typedecl ready\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let r2 : Rosetta.Request := {
        key := "b", context := "isa-live", kind := .code, text := "typedecl running\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      -- Register ONCE and reuse that single registration across both edits.
      let regIsa : Lean.Elab.Command.CommandElabM Unit :=
        VersoRosetta.registerLiveContext "isa-live" { profile := isaProfile }
      let (_, stRegIsa) ← (regIsa.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let runOne (r : Rosetta.Request) : Lean.Elab.Command.CommandElabM (List String) := do
        let act : Lean.Elab.Command.CommandElabM Unit :=
          Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest r Lean.Syntax.missing
        let (_, st') ← (act.run cmdCtx).run (Lean.Elab.Command.mkState stRegIsa.env {} liveServerOpts)
        st'.messages.toList.mapM (·.data.toString)
      let m1 ← runOne r1
      unless m1.any (·.contains "plus diagnostic") && m1.all (!·.contains "live analysis failed:") do
        Lean.throwError m!"first Isabelle live edit failed unexpectedly: {repr m1}"
      let m2 ← runOne r2
      unless m2.any (fun t => t.contains "live analysis failed:" && t.contains "PIDE/decoration") do
        Lean.throwError m!"second Isabelle live edit falsely consumed edit 1 trailer evidence: {repr m2}"

      -- (i) Event-driven IO.CancelToken (Core.Context.cancelTk?) via onSet
      -- + re-registration clearing a latched startup failure + focus-only live query verification.
      let coreTk ← IO.CancelToken.new
      let coreCtx : Lean.Elab.Command.Context := {
        fileName := "<core-cancel>", fileMap := Lean.FileMap.ofString "def ok : Nat := 1\n"
        snap? := none, cancelTk? := some coreTk }
      let okReq : Rosetta.Request := {
        key := "ok", context := "core-cancel", kind := .code, text := "def ok : Nat := 1\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actCoreReg : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "core-cancel" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
          document? := some "_CoreCancel.lean" })
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest okReq Lean.Syntax.missing
      let (_, stCoreWarm) ← (actCoreReg.run coreCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless stCoreWarm.messages.toList.isEmpty do
        Lean.throwError m!"core-cancel warm run emitted unexpected messages: {repr (← stCoreWarm.messages.toList.mapM (·.data.toString))}"
      -- Cache hit with live coreCancel? must succeed quickly without polling delay (10 hits < 50ms).
      let t0 ← IO.monoMsNow
      for _ in List.range 10 do
        let (_, stCoreHit) ← ((Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest okReq Lean.Syntax.missing).run coreCtx).run
          (Lean.Elab.Command.mkState stCoreWarm.env {} liveServerOpts)
        unless stCoreHit.messages.toList.isEmpty do
          Lean.throwError "core-cancel cache hit emitted unexpected messages"
      let hitMs := (← IO.monoMsNow) - t0
      unless hitMs < 80 do
        Lean.throwError s!"10 core-cancel cache hits took {hitMs}ms (expected < 80ms with zero-sleep onSet bridge)"
      -- Mid-flight cancellation via Core.Context.cancelTk? (onSet).
      let coreTkMid ← IO.CancelToken.new
      let midObserved ← IO.mkRef false
      let midCtx : Lean.Elab.Command.Context := { coreCtx with cancelTk? := some coreTkMid }
      let actMidCore : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "mid-core-cancel" (fun k => pure {
          key := k, languageId := "mock"
          client := { command := "python3", args := #[isabelleMock.toString], root := dir, timeoutMs := 5000 }
          overlay := Rosetta.AnalysisOverlay.static "MidCore.mock"
          collectDiagnostics := fun _ cancel? => do
            let _ ← BaseIO.asTask (prio := .dedicated) do
              IO.sleep 30
              coreTkMid.set
            let deadline := (← IO.monoMsNow) + 3000
            while (← IO.monoMsNow) < deadline do
              if let some tk := cancel? then
                if ← tk.isCancelled then
                  midObserved.set true
                  throw <| Rosetta.ClientError.cancelled "mid-core"
              IO.sleep 5
            throw <| Rosetta.ClientError.deadline "coreTk.onSet did not cancel bridged token" })
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with context := "mid-core-cancel" } Lean.Syntax.missing
      let (_, stMidCore) ← (actMidCore.run midCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless (← midObserved.get) && stMidCore.messages.toList.isEmpty do
        Lean.throwError m!"mid-flight coreTk.onSet cancellation failed (observed={← midObserved.get}, msgs={repr (← stMidCore.messages.toList.mapM (·.data.toString))})"
      -- Re-registering after a latched startup failure clears the latch AND preserves intermediate blocks
      -- (b2 defines latchVal while latched; recovered b3 depends on latchVal).
      let actRecoverLatch : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "latch-rec" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "/nonexistent/rosetta-latch-rec", args := #["--server"], root := dir } })
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b1", context := "latch-rec" } Lean.Syntax.missing
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b2", context := "latch-rec", text := "def latchVal : Nat := 42\n" } Lean.Syntax.missing
        VersoRosetta.registerLiveProfile "latch-rec" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
          document? := some "_LatchRec.lean" })
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b3", context := "latch-rec", text := "def bad : String := latchVal\n" } Lean.Syntax.missing
      let (_, stLatch) ← (actRecoverLatch.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let latchMsgs ← stLatch.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      let latchStartupWarns := latchMsgs.filter fun (s, t) =>
        s == .warning && t.contains "/nonexistent/rosetta-latch-rec"
      let latchRecoveredErr := latchMsgs.any fun (s, t) =>
        s == .error && t.contains "[rosetta:latch-rec]" && t.contains "Type mismatch" && !t.contains "Unknown identifier"
      unless latchStartupWarns.length == 1 && latchRecoveredErr do
        Lean.throwError m!"startup failure latch/recovery mismatch: {repr latchMsgs}"
      -- Focus-only live query check: adding a second block must NOT send hover or definition RPCs for block 1.
      let countLog := dir / "rpc_counts.jsonl"
      let focusProfile (k : String) : EIO Rosetta.ClientError Rosetta.ContextProfile := pure <|
        TestSupport.mockProfile k "mock" "count_rpc" mockLsp dir
          (docPath := "Focus.mock") (env := #[("ROSETTA_COUNT_LOG", some countLog.toString)])
          (tokens? := some (.ok #[]))
      let fRef1 : Rosetta.Request := {
        key := "r1", context := "focus-live", kind := .reference, text := "alpha"
        origins := #[⟨"authored:///<editor>", 0, 0⟩] }
      let fRef2 : Rosetta.Request := {
        key := "r2", context := "focus-live", kind := .reference, text := "beta"
        origins := #[⟨"authored:///<editor>", 0, 0⟩] }
      let actFocus : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "focus-live" focusProfile
        -- Rejected `checkProfile?` must warn before client startup, cache lookup, or prefix mutation.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { fRef1 with text := "rejected-text" } Lean.Syntax.missing
            (checkProfile? := some fun p =>
              if p.languageId == "rocq" then .ok () else .error s!"expected rocq, got {p.languageId}")
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest fRef1 Lean.Syntax.missing
            (checkProfile? := some fun p =>
              if p.languageId == "mock" then .ok () else .error "unexpected language")
        -- Even after `fRef1` is cached, a mismatched `checkProfile?` still warns without serving cache.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest fRef1 Lean.Syntax.missing
            (checkProfile? := some fun _ => .error "post-cache mismatch")
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest fRef2 Lean.Syntax.missing
      let (_, stFocus) ← (actFocus.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let focusMsgs ← stFocus.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      let focusWarns := focusMsgs.filter (·.1 == .warning)
      unless focusWarns.length == 2 &&
          focusWarns.any (·.2.contains "[rosetta:focus-live] expected rocq, got mock") &&
          focusWarns.any (·.2.contains "[rosetta:focus-live] post-cache mismatch") do
        Lean.throwError m!"checkProfile? warnings mismatch on focus-live: {repr focusMsgs}"
      let rpcLines := (← IO.FS.readFile countLog).splitOn "\n" |>.filter (!·.isEmpty)
      -- Exactly 2 hovers total (1 for r1 on pass 1, 1 for r2 on pass 2) and 0 definitions.
      unless rpcLines.length == 2 && rpcLines.all (·.contains "textDocument/hover") do
        Lean.throwError m!"live mode sent redundant hover or definition RPCs: {repr rpcLines}"
      -- Live options (`LiveAnalysisOptions`, whether omitted or with partial overrides like
      -- `{ requestTimeoutMs? := some 2000 }`) always send ZERO speculative hover/definition RPCs
      -- for multi-identifier `.code` blocks.
      let codeCountLog := dir / "code_rpc_counts.jsonl"
      let codeCountProfile (k : String) : EIO Rosetta.ClientError Rosetta.ContextProfile := pure <|
        TestSupport.mockProfile k "mock" "count_rpc" mockLsp dir
          (docPath := "CodeCount.mock") (env := #[("ROSETTA_COUNT_LOG", some codeCountLog.toString)])
          (tokens? := some (.ok #[
            { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := "function", modifiers := #[] },
            { range := ⟨⟨0, 6⟩, ⟨0, 10⟩⟩, tokenType := "variable", modifiers := #[] },
            { range := ⟨⟨0, 11⟩, ⟨0, 16⟩⟩, tokenType := "type", modifiers := #[] }]))
      let fCode : Rosetta.Request := {
        key := "c1", context := "code-no-eager", kind := .code, text := "alpha beta gamma\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let fCodeTimeout : Rosetta.Request := {
        key := "c1", context := "code-timeout-only", kind := .code, text := "alpha beta gamma\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actCodeZero : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "code-no-eager" codeCountProfile
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest fCode Lean.Syntax.missing
        VersoRosetta.registerLiveProfile "code-timeout-only" codeCountProfile { requestTimeoutMs? := some 2000 }
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest fCodeTimeout Lean.Syntax.missing
      let (_, stCodeZero) ← (actCodeZero.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless stCodeZero.messages.toList.isEmpty do
        Lean.throwError m!"code-no-eager emitted unexpected messages: {repr (← stCodeZero.messages.toList.mapM (·.data.toString))}"
      let mut codeRpcLines : List String := []
      if ← codeCountLog.pathExists then
        codeRpcLines := (← IO.FS.readFile codeCountLog).splitOn "\n" |>.filter (!·.isEmpty)
      unless codeRpcLines.isEmpty do
        Lean.throwError m!"live mode (omitted or timeout-only LiveAnalysisOptions) sent speculative code-block RPCs: {repr codeRpcLines}"
      -- Language switch on the same context (both static re-registration and effectful `profile`,
      -- including after a latched startup failure) must reset `livePrefixExt` so prior-language
      -- requests are never mixed into the new language's overlay.
      let rustLikeReq : Rosetta.Request := {
        key := "card1", context := "lang-switch", kind := .code, text := "fn rust_only() -> u32 { 1 }\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let leanCardReq : Rosetta.Request := {
        key := "card2", context := "lang-switch", kind := .code, text := "def okLean : Nat := 1\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actStaticLangSwitch : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "lang-switch" focusProfile
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest rustLikeReq Lean.Syntax.missing
            (checkProfile? := some fun p => if p.languageId == "mock" then .ok () else .error "expected mock")
        VersoRosetta.registerLiveProfile "lang-switch" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
          document? := some "_LangSwitchStatic.lean" })
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest leanCardReq Lean.Syntax.missing
            (checkProfile? := some fun p => if p.languageId == "lean4" then .ok () else .error "expected lean4")
      let (_, stStaticSwitch) ← (actStaticLangSwitch.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless stStaticSwitch.messages.toList.isEmpty do
        Lean.throwError m!"static language switch leaked prior-language prefix: {repr (← stStaticSwitch.messages.toList.mapM (·.data.toString))}"
      let dynLangRef ← IO.mkRef "mock"
      let actDynLangSwitch : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "dyn-lang-switch" {
          profile := do
            let lang ← dynLangRef.get
            if lang == "mock" then
              focusProfile "dyn-lang-switch"
            else
              Rosetta.ProverProfiles.leanProfile "dyn-lang-switch" {
                client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
                document? := some "_LangSwitchDyn.lean" } }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { rustLikeReq with context := "dyn-lang-switch" } Lean.Syntax.missing
        dynLangRef.set "lean4"
        -- Reusing the same key `card1` under the new language must NOT conflict or retain the old mock card.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { leanCardReq with key := "card1", context := "dyn-lang-switch" } Lean.Syntax.missing
      let (_, stDynSwitch) ← (actDynLangSwitch.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless stDynSwitch.messages.toList.isEmpty do
        Lean.throwError m!"dynamic language switch leaked prior-language prefix: {repr (← stDynSwitch.messages.toList.mapM (·.data.toString))}"
      -- Dynamic language switch after a latched startup failure unlatches, drops the failed language's
      -- prefix, and resolves the dynamic provider only ONCE per request (both with and without `checkProfile?`).
      for withHook in #[true, false] do
        let ctxName := if withHook then "dyn-latch-switch" else "dyn-latch-no-hook"
        let dynLatchRef ← IO.mkRef "rust"
        let resolveCountRef ← IO.mkRef (0 : Nat)
        let actDynLatchSwitch : Lean.Elab.Command.CommandElabM Unit := do
          VersoRosetta.registerLiveContext ctxName {
            profile := do
              resolveCountRef.modify (· + 1)
              let lang ← dynLatchRef.get
              if lang == "rust" then
                return {
                  key := ctxName, languageId := "rust"
                  client := { command := "/nonexistent/dyn-latch-rust", args := #[], root := dir }
                  overlay := Rosetta.AnalysisOverlay.static "Dead.rs"
                  collectDiagnostics := fun _ _ => pure { coverage := "rust", diagnostics := #[] } }
              else
                Rosetta.ProverProfiles.leanProfile ctxName {
                  client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
                  document? := some s!"_LangSwitchLatch_{withHook}.lean" } }
          let checkRust? := if withHook then some (fun p : Rosetta.ContextProfile => if p.languageId == "rust" then .ok () else .error "expected rust") else none
          let checkLean? := if withHook then some (fun p : Rosetta.ContextProfile => if p.languageId == "lean4" then .ok () else .error "expected lean4") else none
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest { rustLikeReq with key := "card1", context := ctxName } Lean.Syntax.missing
              (checkProfile? := checkRust?)
          dynLatchRef.set "lean4"
          -- Reuse the exact same key `"card1"` to prove no false key conflict against the failed Rust card.
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest { leanCardReq with key := "card1", context := ctxName } Lean.Syntax.missing
              (checkProfile? := checkLean?)
        let (_, stDynLatch) ← (actDynLatchSwitch.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
        let dynLatchMsgs ← stDynLatch.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
        let resolveCount ← resolveCountRef.get
        unless resolveCount == 2 && dynLatchMsgs.length == 1 &&
            dynLatchMsgs.all (fun (s, t) => s == .warning && t.contains "/nonexistent/dyn-latch-rust") do
          Lean.throwError m!"dynamic language switch after startup latch (withHook={withHook}, resolves={resolveCount}) mismatch: {repr dynLatchMsgs}"
      -- Rejected `checkProfile?` on a cold context with a nonexistent command must NOT spawn the prover.
      let actNoStart : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "check-no-start" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "/nonexistent/must-not-spawn", args := #["--server"], root := dir } })
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with context := "check-no-start" } Lean.Syntax.missing
            (checkProfile? := some fun p =>
              if p.languageId == "rocq" then .ok () else .error s!"expected rocq, got {p.languageId}")
      let (_, stNoStart) ← (actNoStart.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let noStartMsgs ← stNoStart.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless noStartMsgs.length == 1 &&
          noStartMsgs.all (fun (s, t) =>
            s == .warning && t.contains "[rosetta:check-no-start] expected rocq, got lean" &&
            !t.contains "must-not-spawn") do
        Lean.throwError m!"checkProfile? spawned prover on mismatch: {repr noStartMsgs}"
      -- Resolver failures before `checkProfile?` (both normal and latched) must NOT record the
      -- unchecked request into `livePrefixExt`.
      let failResolveRef ← IO.mkRef true
      let actResolveErr : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "check-resolve-err" {
          profile := do
            if ← failResolveRef.get then
              throw <| Rosetta.ClientError.invalidInput "transient resolver failure"
            focusProfile "check-resolve-err" }
        let checkMock (p : Rosetta.ContextProfile) : Except String Unit :=
          if p.languageId == "mock" then .ok () else .error "mismatch"
        -- Call 1 fails in `resolve` before `checkProfile?` runs -> must NOT enter prefix.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { fRef1 with context := "check-resolve-err", text := "unchecked" }
            Lean.Syntax.missing (checkProfile? := some checkMock)
        failResolveRef.set false
        -- Call 2 reuses key `r1` with valid text -> must succeed without key conflict.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { fRef1 with context := "check-resolve-err" }
            Lean.Syntax.missing (checkProfile? := some checkMock)
      let (_, stResErr) ← (actResolveErr.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let resErrMsgs ← stResErr.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless resErrMsgs.length == 1 &&
          resErrMsgs.all (fun (s, t) => s == .warning && t.contains "transient resolver failure") do
        Lean.throwError m!"resolver error before checkProfile? polluted prefix: {repr resErrMsgs}"
      let latchedFailRef ← IO.mkRef false
      let actLatchedCheck : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "check-latched" {
          profile := do
            if ← latchedFailRef.get then
              throw <| Rosetta.ClientError.invalidInput "latched resolver failure"
            Rosetta.ProverProfiles.leanProfile "check-latched" {
              client := { command := "/nonexistent/check-latched-bin", args := #["--server"], root := dir } } }
        let checkLean (p : Rosetta.ContextProfile) : Except String Unit :=
          if p.languageId == "lean4" then .ok () else .error "expected lean4"
        -- Latch startup failure after passing `checkProfile?`.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b1", context := "check-latched" }
            Lean.Syntax.missing (checkProfile? := some checkLean)
        -- While latched, resolver failure before `checkProfile?` must NOT record `b2`.
        latchedFailRef.set true
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b2", context := "check-latched", text := "bad_unchecked\n" }
            Lean.Syntax.missing (checkProfile? := some checkLean)
        -- Re-register with a working profile and reuse `b2` with valid text -> no conflict.
        VersoRosetta.registerLiveProfile "check-latched" focusProfile
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { fRef1 with key := "b2", context := "check-latched" }
            Lean.Syntax.missing (checkProfile? := some fun p =>
              if p.languageId == "mock" then .ok () else .error "expected mock")
      let (_, stLatchedCheck) ← (actLatchedCheck.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let latchedCheckMsgs ← stLatchedCheck.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless latchedCheckMsgs.length == 2 &&
          latchedCheckMsgs.any (fun (s, t) => s == .warning && t.contains "/nonexistent/check-latched-bin") &&
          latchedCheckMsgs.any (fun (s, t) => s == .warning && t.contains "latched resolver failure") do
        Lean.throwError m!"latched resolver error before checkProfile? polluted prefix: {repr latchedCheckMsgs}"
      -- Cancellation triggered inside latched `checkProfile?` (both `.ok` and `.error` outcomes)
      -- must actually invoke the hook, suppress spurious warnings, and NOT record into `livePrefixExt`.
      let cancelOnLatchedOk ← IO.CancelToken.new
      let cancelOnLatchedErr ← IO.CancelToken.new
      let latchedOkHookRan ← IO.mkRef false
      let latchedErrHookRan ← IO.mkRef false
      let actLatchedCancelReal : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "check-latched-cancel-ok" {
          profile :=
            Rosetta.ProverProfiles.leanProfile "check-latched-cancel-ok" {
              client := { command := "/nonexistent/check-latched-cancel-ok-bin", args := #["--server"], root := dir } } }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b1", context := "check-latched-cancel-ok" }
            Lean.Syntax.missing
        -- Latched validation reaches `checkProfile?`, which cancels the token while returning `.ok ()` -> must NOT record `b2`.
        Lean.Elab.Command.liftCoreM <|
          withReader (fun c : Lean.Core.Context => { c with cancelTk? := some cancelOnLatchedOk }) <|
            VersoRosetta.projectLiveRequest { okReq with key := "b2", context := "check-latched-cancel-ok", text := "cancelled_b2\n" }
              Lean.Syntax.missing (checkProfile? := some fun _ =>
                withTestSideEffect (do latchedOkHookRan.set true; cancelOnLatchedOk.set) (.ok ()))
        -- Re-register working profile and reuse `b2` with different text -> must NOT conflict.
        VersoRosetta.registerLiveProfile "check-latched-cancel-ok" focusProfile
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { fRef1 with key := "b2", context := "check-latched-cancel-ok" }
            Lean.Syntax.missing
        -- Also verify `.error` returned by `checkProfile?` after in-hook cancellation logs no warning and records nothing.
        VersoRosetta.registerLiveContext "check-latched-cancel-err" {
          profile :=
            Rosetta.ProverProfiles.leanProfile "check-latched-cancel-err" {
              client := { command := "/nonexistent/check-latched-cancel-err-bin", args := #["--server"], root := dir } } }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b1", context := "check-latched-cancel-err" }
            Lean.Syntax.missing
        Lean.Elab.Command.liftCoreM <|
          withReader (fun c : Lean.Core.Context => { c with cancelTk? := some cancelOnLatchedErr }) <|
            VersoRosetta.projectLiveRequest { okReq with key := "b2", context := "check-latched-cancel-err", text := "cancelled_err_b2\n" }
              Lean.Syntax.missing (checkProfile? := some fun _ =>
                withTestSideEffect (do latchedErrHookRan.set true; cancelOnLatchedErr.set)
                  (.error "cancelled hook warning must be suppressed"))
      let (_, stLatchedCancel) ← (actLatchedCancelReal.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let latchedCancelMsgs ← stLatchedCancel.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless (← latchedOkHookRan.get) && (← latchedErrHookRan.get) do
        Lean.throwError "latched cancellation regression never entered checkProfile?"
      unless latchedCancelMsgs.length == 2 &&
          latchedCancelMsgs.any (fun (s, t) => s == .warning && t.contains "/nonexistent/check-latched-cancel-ok-bin") &&
          latchedCancelMsgs.any (fun (s, t) => s == .warning && t.contains "/nonexistent/check-latched-cancel-err-bin") do
        Lean.throwError m!"cancelled latched checkProfile? polluted prefix or logged spuriously: {repr latchedCancelMsgs}"
      -- Latched `resolve` must stay serialized per context under the session slot (no overlap).
      let inResolveRef ← IO.mkRef false
      let overlapRef ← IO.mkRef false
      let latchedSerStep ← IO.mkRef (0 : Nat)
      let actLatchInit : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "check-latched-ser" {
          profile := do
            let step ← latchedSerStep.modifyGet fun n => (n, n + 1)
            if step > 0 then
              if ← inResolveRef.modifyGet fun b => (b, true) then
                overlapRef.set true
              IO.sleep 30
              inResolveRef.set false
            Rosetta.ProverProfiles.leanProfile "check-latched-ser" {
              client := { command := "/nonexistent/check-latched-ser-bin", args := #["--server"], root := dir } } }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b1", context := "check-latched-ser" }
            Lean.Syntax.missing
      let (_, stLatchBase) ← (actLatchInit.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let runLatchedCheck (k : String) : IO Unit := do
        let act : Lean.Elab.Command.CommandElabM Unit :=
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest { okReq with key := k, context := "check-latched-ser" }
              Lean.Syntax.missing (checkProfile? := some fun _ => .ok ())
        discard <| ((act.run cmdCtx).run stLatchBase).toBaseIO
      let tSer1 ← IO.asTask (prio := .dedicated) (runLatchedCheck "s1")
      let tSer2 ← IO.asTask (prio := .dedicated) (runLatchedCheck "s2")
      discard <| IO.ofExcept (← IO.wait tSer1)
      discard <| IO.ofExcept (← IO.wait tSer2)
      if ← overlapRef.get then
        Lean.throwError "latched resolve bypassed per-context slot serialization (overlapping calls observed)"
      -- Single-worker (`-j1`) slot cancellation + post-resolve no-spawn regression:
      -- 1) cancelling a waiter on the sole Lean worker via `Core.Context.cancelTk?` must wake
      --    the condvar and complete BEFORE the slot owner releases the slot (no polling, no worker deadlock).
      -- 2) when `resolve` or `checkProfile?` cancels `coreTk` under `-j1`, `Client.start` may not run.
      let j1Script := dir / "j1_slot_cancel.lean"
      let spawnMarker := dir / "j1_should_not_spawn.marker"
      let spawnCmd := dir / "j1_spawn_marker.sh"
      IO.FS.writeFile spawnCmd s!"#!/bin/sh\necho spawned > {spawnMarker}\nexit 1\n"
      let chmodOut ← IO.Process.output { cmd := "chmod", args := #["+x", spawnCmd.toString] }
      unless chmodOut.exitCode == 0 do
        Lean.throwError m!"failed to chmod {spawnCmd}: {chmodOut.stderr}"
      IO.FS.writeFile j1Script <|
        "import VersoRosetta.Live\n" ++
        "open Lean VersoRosetta\n" ++
        "private unsafe def withSideImpl {α : Type} (act : BaseIO Unit) (r : α) : α := unsafeBaseIO (do act; return r)\n" ++
        "@[implemented_by withSideImpl] private def withSide {α : Type} (_act : BaseIO Unit) (r : α) : α := r\n" ++
        "def runCase (env : Lean.Environment) (opts : Lean.Options) (label : String) : IO Unit := do\n" ++
        "  let entered ← IO.Promise.new\n" ++
        "  let release ← IO.Promise.new\n" ++
        "  let mkCtx (tk? : Option IO.CancelToken) : Lean.Core.Context :=\n" ++
        "    { fileName := \"j1.lean\", fileMap := Lean.FileMap.ofString \"\", options := opts, cancelTk? := tk? }\n" ++
        "  let req : Rosetta.Request := {\n" ++
        "    key := \"k\", context := label, kind := .code, text := \"x\"\n" ++
        "    origins := #[⟨\"authored:///<editor>\", 0, 0⟩] }\n" ++
        "  let runCore (env : Lean.Environment) (act : Lean.CoreM Unit) : IO Lean.Environment := do\n" ++
        "    match ← (act.run (mkCtx none) { env }).toBaseIO with\n" ++
        "    | .ok (_, st) => return st.env\n" ++
        "    | .error err => throw (IO.userError (← err.toMessageData.toString))\n" ++
        "  let regEnv ← runCore env <| registerLiveContext label {\n" ++
        "    profile := do\n" ++
        "      entered.resolve ()\n" ++
        "      discard <| IO.wait release.result?\n" ++
        "      throw <| Rosetta.ClientError.invalidInput \"done\"\n" ++
        "  }\n" ++
        "  let coreTk ← IO.CancelToken.new\n" ++
        "  -- Register an extra synchronous listener BEFORE launching the waiter (Lean runs `onSet`\n" ++
        "  -- callbacks LIFO) so `coreTk.set` delays flipping `isSet` AFTER `acquireSlot`'s `onSet`\n" ++
        "  -- wakes the condvar, catching any lost wakeup before `setRef`.\n" ++
        "  coreTk.onSet (IO.sleep 60)\n" ++
        "  let waitEnv ← runCore env <| registerLiveContext label {\n" ++
        "    profile := throw <| Rosetta.ClientError.invalidInput \"waiter should cancel\"\n" ++
        "  }\n" ++
        "  let ownerTask ← IO.asTask (prio := .dedicated) do\n" ++
        "    discard <| ((projectLiveRequest (m := Lean.CoreM) req Lean.Syntax.missing).run (mkCtx none) { env := regEnv }).toBaseIO\n" ++
        "  discard <| IO.wait entered.result?\n" ++
        "  let waiterTask ← IO.asTask (prio := .default) do\n" ++
        "    discard <| ((projectLiveRequest (m := Lean.CoreM) req Lean.Syntax.missing).run (mkCtx (some coreTk)) { env := waitEnv }).toBaseIO\n" ++
        "  IO.sleep 30\n" ++
        "  let setTask ← IO.asTask (prio := .dedicated) coreTk.set\n" ++
        "  let mut finishedEarly := false\n" ++
        "  for _ in [:40] do\n" ++
        "    if ← IO.hasFinished waiterTask then\n" ++
        "      finishedEarly := true\n" ++
        "      break\n" ++
        "    IO.sleep 10\n" ++
        "  release.resolve ()\n" ++
        "  discard <| IO.wait setTask\n" ++
        "  discard <| IO.wait ownerTask\n" ++
        "  discard <| IO.wait waiterTask\n" ++
        "  unless finishedEarly do\n" ++
        "    throw (IO.userError s!\"cancelled slot waiter stayed blocked under -j1 ({label})\")\n" ++
        "def runResolveCancelNoSpawn (env : Lean.Environment) (opts : Lean.Options) : IO Unit := do\n" ++
        "  let mkCtx (tk? : Option IO.CancelToken) : Lean.Core.Context :=\n" ++
        "    { fileName := \"j1.lean\", fileMap := Lean.FileMap.ofString \"\", options := opts, cancelTk? := tk? }\n" ++
        "  let mkReg (label : String) (cancelInResolve : Bool) (coreTk : IO.CancelToken) : IO Lean.Environment := do\n" ++
        "    match ← ((registerLiveContext (m := Lean.CoreM) label {\n" ++
        "      profile := do\n" ++
        "        if cancelInResolve then coreTk.set\n" ++
        "        return {\n" ++
        "          key := label, languageId := \"mock\"\n" ++
        "          client := { command := " ++ reprStr spawnCmd.toString ++ ", args := #[], root := " ++ reprStr dir.toString ++ " }\n" ++
        "          overlay := Rosetta.AnalysisOverlay.static \"a.mock\"\n" ++
        "          collectDiagnostics := fun _ _ => pure { coverage := \"\", diagnostics := #[] } }\n" ++
        "    }).run (mkCtx none) { env }).toBaseIO with\n" ++
        "      | .ok (_, st) => pure st.env\n" ++
        "      | .error err => throw (IO.userError (← err.toMessageData.toString))\n" ++
        "  let runOne (label : String) (cancelInResolve : Bool) (expectHook : Bool)\n" ++
        "      (mkHook : IO.CancelToken → IO.Ref Bool → Rosetta.ContextProfile → Except String Unit) : IO Unit := do\n" ++
        "    let coreTk ← IO.CancelToken.new\n" ++
        "    let hookRan ← IO.mkRef false\n" ++
        "    let regEnv ← mkReg label cancelInResolve coreTk\n" ++
        "    let req : Rosetta.Request := {\n" ++
        "      key := \"k\", context := label, kind := .code, text := \"x\"\n" ++
        "      origins := #[⟨\"authored:///<editor>\", 0, 0⟩] }\n" ++
        "    let task ← IO.asTask (prio := .default) do\n" ++
        "      let res ← ((projectLiveRequest (m := Lean.CoreM) req Lean.Syntax.missing\n" ++
        "        (checkProfile? := some (mkHook coreTk hookRan))).run (mkCtx (some coreTk)) { env := regEnv }).toBaseIO\n" ++
        "      match res with\n" ++
        "      | .ok (_, st) => return st.messages.toList.length\n" ++
        "      | .error _ => return 99\n" ++
        "    let msgCount ← IO.ofExcept (← IO.wait task)\n" ++
        "    let didRun ← hookRan.get\n" ++
        "    unless didRun == expectHook do\n" ++
        "      throw (IO.userError s!\"{label}: unexpected checkProfile? invocation (ran={didRun}, expected={expectHook})\")\n" ++
        "    unless msgCount == 0 do\n" ++
        "      throw (IO.userError s!\"{label}: logged unexpected messages despite cancellation (msgs={msgCount})\")\n" ++
        s!"    if ← (System.FilePath.mk {repr spawnMarker.toString}).pathExists then\n" ++
        "      throw (IO.userError s!\"{label}: prover spawned under -j1 despite cancellation\")\n" ++
        "  -- 1) resolve cancels coreTk + rejecting hook: hook must NOT run and prover must NOT spawn.\n" ++
        "  runOne \"j1-no-spawn-reject\" true false fun _ ran _ =>\n" ++
        "    withSide (ran.set true) (.error \"hook should not run\")\n" ++
        "  -- 2) resolve cancels coreTk + accepting hook: hook must NOT run and prover must NOT spawn.\n" ++
        "  runOne \"j1-no-spawn-accept\" true false fun _ ran _ =>\n" ++
        "    withSide (ran.set true) (.ok ())\n" ++
        "  -- 3) resolve succeeds, accepting hook cancels coreTk: hook MUST run and prover must NOT spawn.\n" ++
        "  runOne \"j1-no-spawn-in-hook\" false true fun coreTk ran _ =>\n" ++
        "    withSide (do ran.set true; coreTk.set) (.ok ())\n" ++
        "def main : IO Unit := do\n" ++
        "  Lean.initSearchPath (← Lean.findSysroot)\n" ++
        "  let env ← Lean.importModules #[{ module := `VersoRosetta.Live }] {} 0\n" ++
        "  let opts := (rosetta.live.set ({} : Lean.Options) true).setBool `Elab.inServer true\n" ++
        "  for i in [:3] do\n" ++
        "    runCase env opts s!\"j1-core-condvar-{i}\"\n" ++
        "  runResolveCancelNoSpawn env opts\n"
      let j1Out ← IO.Process.output { cmd := "lean", args := #["-j1", "--run", j1Script.toString] }
      unless j1Out.exitCode == 0 do
        Lean.throwError m!"-j1 slot cancellation regression failed (exit {j1Out.exitCode}):\nstdout: {j1Out.stdout}\nstderr: {j1Out.stderr}"

      -- Synchronous `coreTk.set` inside `profile.overlay` must abort BEFORE
      -- `DocumentSession.syncOverlay` sends `didChange` (via push-based `onSet`),
      -- keeping the warm v1 Document readable.
      for iter in List.range 10 do
        let overlayCoreTk ← IO.CancelToken.new
        let firstDocRef ← IO.mkRef (none : Option Rosetta.Document)
        let prepRef ← IO.mkRef (0 : Nat)
        let analyzedRef ← IO.mkRef (#[] : Array String)
        let baseProf := TestSupport.mockProfile "overlay-cancel" "mock" "ws_tag" mockLsp dir
        let overlayCancelProf : Rosetta.ContextProfile := { baseProf with
          overlay := do
            let n ← prepRef.get
            prepRef.set (n + 1)
            if n == 1 then
              overlayCoreTk.set
            baseProf.overlay
          collectDiagnostics := fun doc _ => do
            if (← firstDocRef.get).isNone then
              firstDocRef.set (some doc)
            let src ← doc.text
            analyzedRef.modify (·.push src)
            return { coverage := "mock", diagnostics := #[], tokens? := some .unsupported } }
        let overlayCancelCtx : Lean.Elab.Command.Context := { coreCtx with cancelTk? := some overlayCoreTk }
        let mkOverlayReq (key text : String) : Rosetta.Request := {
          key, context := "overlay-cancel", kind := .code, text
          origins := #[⟨"authored:///<editor>", 0, 0⟩] }
        let actOverlayCancel : Lean.Elab.Command.CommandElabM Unit := do
          VersoRosetta.registerLiveContext "overlay-cancel" { profile := pure overlayCancelProf }
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest (mkOverlayReq "first" "first") Lean.Syntax.missing
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest (mkOverlayReq "second" "second") Lean.Syntax.missing
        let (_, stOverlayCancel) ← (actOverlayCancel.run overlayCancelCtx).run
          (Lean.Elab.Command.mkState env {} liveServerOpts)
        unless stOverlayCancel.messages.toList.isEmpty do
          Lean.throwError m!"overlay-cancel iter {iter} logged unexpected messages: {repr (← stOverlayCancel.messages.toList.mapM (·.data.toString))}"
        let some firstDoc ← firstDocRef.get
          | Lean.throwError s!"overlay-cancel iter {iter}: missing first document"
        let analyzed ← analyzedRef.get
        let docTextRes ← firstDoc.text.toBaseIO
        discard <| VersoRosetta.closeLiveSession "overlay-cancel"
        unless (← prepRef.get) == 2 && analyzed.size == 1 && (docTextRes matches .ok _) do
          Lean.throwError m!"overlay-cancel iter {iter}: cancelled second overlay mutated warm document (preps={← prepRef.get}, analyzed={repr analyzed}, firstDoc={repr docTextRes})"

    -- 4. Live source excerpt projection (projectLiveSourceExcerpt, liveSourceExcerpt?,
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
      let hash1 := VersoRosetta.sourceContentHash depSnap1.snapshot.text
      unless stDep1.messages.toList.isEmpty && hash1 == "86093bf71b42514d" do
        Lean.throwError m!"expected clean initial include_str projection with hash 86093bf71b42514d, got hash={hash1}, msgs={stDep1.messages.toList.length}"
      IO.FS.writeFile depValue "B"
      let stDep2 ← runExCmd stDep1.env none do
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveSourceExcerpt depEx spanStx
      let some depSnap2 := VersoRosetta.liveSourceExcerpt? stDep2.env depEx
        | Lean.throwError "missing Target.lean excerpt on second projection"
      let hash2 := VersoRosetta.sourceContentHash depSnap2.snapshot.text
      let dep2Msgs ← stDep2.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless hash2 == hash1 &&
          dep2Msgs.any (fun (s, t) =>
            s == .error && t.contains "[rosetta:ex-lean]" && t.contains "Target.lean:1:") do
        Lean.throwError m!"dependency-only edit (value.txt A -> B) did not surface type error on reprojection (hash1={hash1}, hash2={hash2}, msgs={repr dep2Msgs})"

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

end VersoRosettaTestSuite.LiveSession
