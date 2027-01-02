/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import RosettaProverProfiles
import RosettaTestSupport

open Lean Rosetta
open RosettaTestSupport (check range failsWith)

namespace RosettaTestSuite.ProverRunners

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
        | [p0, p1] => p0.key == "isabelle" && p1.key == "isabelle-terms" && p0.client == p1.client &&
            p0.client.closeTimeoutMs == 5000
        | _ => false)
      "toProfiles did not produce two profiles sharing one ClientConfig with 5000ms closeTimeoutMs"
    let customCloseProfiles ← ({ executable? := some fakeExe, root? := some dir, closeTimeoutMs := 9000 } : IsabelleSessionConfig).toProfiles
    check (customCloseProfiles[0]?.any (·.client.closeTimeoutMs == 9000))
      "IsabelleSessionConfig did not propagate custom closeTimeoutMs"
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
        thySnap.snapshot.incompleteReason?.isSome &&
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

public def run (server : String) : EIO ClientError Unit := do
  isabelleDecorationChecks server
  isabelleSessionRunnerChecks
  leanProfileChecks

end RosettaTestSuite.ProverRunners
