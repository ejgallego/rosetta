/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import RosettaWorkflow.Support
import RosettaProverProfiles

open Lean Rosetta Rosetta.ProverProfiles Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace IsabelleWorkflow

#docs (Genre.Manual) document "Isabelle acceptance" :=
:::::::
```lspCode "body" (context := "isabelle")
definition rosetta_step :: "nat ⇒ nat" where
  "rosetta_step n = Suc n"
datatype rosetta_tag = RosettaTag nat
lemma (* 😀
    multiline comment *) rosetta_identity: "rosetta_step x = Suc x"
  by (simp add: rosetta_step_def)
lemma rosetta_all: "(\<forall>q::'a. q = q) ∧ (∀z::nat. z = z)"
  by simp
```

The local fact {lspRef "local" "rosetta_identity" (context := "isabelle")}[]
and the imported fact {lspRef "imported" "HOL.if_True" (context := "isabelle")}[]
come from the checked theory.
:::::::

private def check (condition : Bool) (message : String) : EIO ClientError Unit :=
  unless condition do throw (.invalidInput message)

private def checkedUri (bundle : Bundle) : EIO ClientError String := do
  let #[context] := bundle.contexts | throw (.invalidInput "expected one Isabelle observation")
  check (context.completion.getObjValD "complete" == toJson true) "Isabelle trailer was not checked"
  EIO.ofExcept <| (context.completion.getObjValAs? String "uri").mapError ClientError.protocol

private def request (context key text : String) (kind : RequestKind := .code) : Request :=
  { context, key, text, kind
    origins := (text.splitOn "\n" |>.toArray).mapIdx fun line _ => ⟨"authored://isabelle", line, 0⟩ }

private def validate (bundle : Bundle) : EIO ClientError Unit := do
  discard <| checkedUri bundle
  check (bundle.requests.all (·.diagnostics.isEmpty) &&
    bundle.contexts.all (·.generatedDiagnostics.isEmpty)) "valid Isabelle theory had diagnostics"
  let some body := bundle.requests.find? (·.request.kind == .code)
    | throw (.invalidInput "missing Isabelle code snapshot")
  let .ok spans := body.tokens | throw (.invalidInput "missing Isabelle semantic spans")
  for kind in #["keyword", "comment", "variable", "typeParameter"] do
    check (spans.any (·.tokenType == kind)) s!"missing Isabelle {kind} color"
  check ((spans.filter (·.tokenType == "comment")).size == 2) "multiline comment was not split"
  check (spans.any (fun span => span.tokenType == "comment" &&
    span.range == ⟨⟨3, 6⟩, ⟨3, 11⟩⟩)) "emoji comment did not preserve UTF-16 columns"
  for column in #[30, 48] do
    check (body.queries.any fun query =>
      query.range == ⟨⟨6, column⟩, ⟨6, column + 1⟩⟩ && (match query.hover with
        | .ok (some hover) => hover.text.contains "bound variable"
        | _ => false)) "bound variable after an Isabelle symbol had the wrong position or hover"
  check (body.queries.any fun query => match query.hover with
    | .ok (some hover) => hover.text.contains "free variable" && hover.text.contains ":: nat"
    | _ => false) "no typed Isabelle variable hover"
  for snapshot in bundle.requests do
    if snapshot.request.kind != .reference then continue
    let #[query] := snapshot.queries | throw (.invalidInput "missing Isabelle fact query")
    let .ok (some hover) := query.hover | throw (.invalidInput "missing Isabelle fact hover")
    check (hover.text.contains snapshot.request.text) "hover resolved a different fact"
    let .ok #[target] := query.definitions | throw (.invalidInput "missing Isabelle fact definition")
    if snapshot.request.text == "HOL.if_True" then
      check (target.uri.endsWith "/src/HOL/HOL.thy") "imported fact resolved outside HOL.thy"
    else check (query.localTargets.contains body.request.key) "local fact did not resolve to the code block"

private def analyzeManual (config : IsabelleConfig) : EIO ClientError Bundle := do
  let profile ← isabelleProfile config "isabelle"
  let requests ← EIO.ofExcept <| (collect document.toPart).mapError ClientError.invalidInput
  Client.withSession profile.client fun client => do
    let valid ← analyzeWithClient client profile requests
    validate valid
    let first ← checkedUri valid
    let bad := request "isabelle" "bad" "lemma rosetta_bad: False\n  by simp\n"
    let invalid ← analyzeWithClient client profile #[bad]
    let badUri ← checkedUri invalid
    let badSnap ← EIO.ofExcept <| (invalid.find bad).mapError ClientError.protocol
    check (badSnap.diagnostics.any (·.message.contains "Failed to apply initial proof method"))
      "expected an Isabelle proof error in authored source"
    let again ← analyzeWithClient client profile requests
    validate again
    let finalUri ← checkedUri again
    check (first != badUri && badUri != finalUri && first != finalUri)
      "Isabelle repeated an overlay URI on the same connection"
    let termProfile ← isabelleProfile { config with termReferences := true } "term"
    let term := request "term" "successor" "Suc" .reference
    let terms ← analyzeWithClient client termProfile #[term]
    let snapshot ← EIO.ofExcept <| (terms.find term).mapError ClientError.protocol
    check (snapshot.queries.any fun q => match q.hover, q.definitions with
      | .ok (some hover), .ok #[target] =>
        hover.text.contains "Nat.Suc" && target.uri.endsWith "/src/HOL/Nat.thy"
      | _, _ => false) "Isabelle term reference did not resolve"
    IO.println (Json.mkObj [("overlays", toJson #[first, badUri, finalUri]),
      ("diagnostic", toJson badSnap.diagnostics)]).compress
    return valid

private def exerciseClose (config : IsabelleConfig) (hang : Bool) : EIO ClientError Unit := do
  let profile ← isabelleProfile config "isabelle"
  let client ← Client.start profile.client
  let experiment ← (show EIO ClientError Unit from do
    let uri := System.Uri.pathToUri (config.root / "Fault.thy")
    let theory := if hang then
        "theory Fault imports Main begin\nML \\<open>OS.Process.sleep (Time.fromSeconds 60)\\<close>\nend\n"
      else "theory Fault imports Main begin\nend\n"
    let doc ← client.openDocument uri "isabelle" theory
    if hang then
      discard <| client.waitForNotification "PIDE/decoration" (fun params =>
        params.getObjValD "uri" == toJson doc.uri &&
          ((params.getObjValAs? (Array Json) "entries").toOption.getD #[]).any (fun entry =>
            entry.getObjValD "type" == toJson "background_running1" &&
              !((entry.getObjValAs? (Array Json) "content").toOption.getD #[]).isEmpty)) 12000
    else
      -- The acceptance launcher records the leader of this Client's own group.
      let label ← IO.FS.readFile (config.root / "server.pid")
      let some pid := label.trimAscii.toString.toNat? | throw (.invalidInput "invalid Isabelle PID")
      let parent ← IO.Process.getPID
      let status ← IO.FS.readFile s!"/proc/{pid}/status"
      check (pid > 1 && (status.splitOn "\n").any (fun line =>
        (line.dropPrefix? "PPid:").any (fun suffix => suffix.trimAscii.toString == toString parent)))
        "recorded Isabelle PID is not a child of the probe"
      let killed ← IO.Process.output { cmd := "kill", args := #["-KILL", "--", s!"-{pid}"] }
      check (killed.exitCode == 0) killed.stderr
      let result ← (client.request "workspace/symbol" (Json.mkObj [("query", toJson "True")])
        (timeoutMs := 3000)).toBaseIO
      check (match result with | .error .disconnected | .error .closed | .error (.io _) => true | _ => false)
        "abrupt Isabelle exit did not surface a transport failure").toBaseIO
  let start ← IO.monoMsNow
  let report ← client.close
  let ms := (← IO.monoMsNow) - start
  IO.println (Json.mkObj [("mode", toJson (if hang then "hung" else "abrupt")),
    ("closeMs", toJson ms), ("reaped", toJson report.reaped), ("forced", toJson report.forced),
    ("complete", toJson report.complete), ("errors", toJson report.errors)]).compress
  EIO.ofExcept experiment
  check (report.reaped && ms < 10000) "Isabelle close did not reap the leader within the test bound"

end IsabelleWorkflow

open IsabelleWorkflow in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["analyze", isabelle, root, output] =>
    let bundle ← (analyzeManual { executable := isabelle, root }).toIO (IO.userError ∘ toString)
    IO.FS.createDirAll output
    RosettaWorkflow.saveBundle (System.FilePath.mk output / "analysis.json") bundle
    RosettaWorkflow.renderDocument bundle document.toPart output
  | ["replay", bundle, output] =>
    RosettaWorkflow.renderDocument (← RosettaWorkflow.loadBundle bundle) document.toPart output
  | [mode, isabelle, root] =>
    unless mode == "hung" || mode == "abrupt" do throw (IO.userError "expected hung or abrupt")
    (exerciseClose { executable := isabelle, root } (mode == "hung")).toIO (IO.userError ∘ toString)
    return 0
  | _ => throw (IO.userError "expected analyze ISABELLE ROOT OUTPUT, replay BUNDLE OUTPUT, or hung|abrupt ISABELLE ROOT")
