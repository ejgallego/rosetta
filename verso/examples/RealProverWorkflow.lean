/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import RosettaWorkflow.Support
import RosettaProverProfiles

open Lean Rosetta Rosetta.ProverProfiles Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace RealProverWorkflow

#docs (Genre.Manual) rustChapter "Rust" :=
:::::::
```lspCode "body" (context := "rust")
pub fn step(n: u64) -> u64 { n + 1 }
pub fn example() -> u64 { /* 😀 */ step(2) }
```

The function {lspRef "reference" "step" (context := "rust")}[] is defined in the block above.
:::::::

#docs (Genre.Manual) rocqChapter "Rocq" :=
:::::::
```lspCode "body" (context := "rocq")
Definition step (n : nat) : nat := S n.
Example step_two : step 2 = 3.
Proof. reflexivity. Qed.
```

The definition {lspRef "reference" "step" (context := "rocq")}[] is checked by Rocq.
:::::::

private def page (title file : String) : Part Genre.Manual := {
  title := #[.text title], titleString := title
  metadata := some { file := some file, tag := some file }
  content := #[], subParts := #[rustChapter.toPart, rocqChapter.toPart] }

/-- Both inclusions share requests and logical targets. Verso assigns occurrence IDs. -/
def document : Part Genre.Manual := {
  title := #[.text "Real prover acceptance"], titleString := "Real prover acceptance"
  metadata := none, content := #[]
  subParts := #[page "First inclusion" "first", page "Repeated inclusion" "second"] }

def validateEvidence (bundle : Bundle) : Except String Unit := do
  unless bundle.requests.size == 4 && bundle.contexts.size == 2 do
    throw "expected one body/reference pair for each real prover"
  for context in bundle.contexts do
    match context.key, context.languageId with
    | "rust", "rust" =>
      let status ← context.completion.getObjVal? "observedProcessStatus"
      let quiescent ← status.getObjValAs? Bool "quiescent"
      let version ← context.completion.getObjValAs? Nat "admittedDocumentVersion"
      unless quiescent && version > 0 do throw "missing Rust diagnostic readiness evidence"
    | "rocq", "coq" =>
      let completion ← context.completion.getObjVal? "completed"
      let status ← completion.getObjValAs? (Array String) "status"
      unless status == #["Yes"] do throw "Rocq did not complete the valid document"
    | _, _ => throw s!"unexpected context/language pair: {context.key}/{context.languageId}"
    if context.diagnosticCoverage.isEmpty then throw "missing diagnostic coverage"
    if context.generatedDiagnostics.any (·.severity? == some .error) then
      throw s!"unexpected generated-context error: {context.key}"
  for snapshot in bundle.requests do
    let request := snapshot.request
    if snapshot.diagnostics.any (·.severity? == some .error) then
      throw s!"unexpected diagnostic error in {request.key}"
    if let .failed message := snapshot.tokens then throw s!"semantic token request failed: {message}"
    if request.kind == .code then
      if request.context == "rust" then
        let .ok spans := snapshot.tokens | throw "missing Rust semantic tokens"
        if spans.isEmpty then throw "empty Rust semantic tokens"
      else
        unless snapshot.tokens matches .unsupported do
          throw "expected explicit unsupported Rocq semantic tokens"
    else
      let #[query] := snapshot.queries | throw "expected one explicit reference query"
      let .ok (some hover) := query.hover | throw s!"missing hover for {request.context}"
      if hover.text.isEmpty then throw "empty real-prover hover"
      let .ok #[_] := query.definitions | throw s!"expected one real-prover definition for {request.context}"
      unless query.localTargets == #[requestKey request.context "body"] do
        throw s!"reference did not resolve to its own authored block: {request.context}"

/-- The optional recorder relays the same LSP traffic and records frame metadata. -/
def analyzeDocument (resolveSource : SourceResolver) (rustServer coqServer rustRoot rocqRoot : System.FilePath)
    (recording? : Option (System.FilePath × System.FilePath) := none) : EIO ClientError Bundle := do
  let cwd ← IO.currentDir
  let absolute := fun (path : System.FilePath) => if path.isAbsolute then path else cwd / path
  let config := fun (language : String) (server root : System.FilePath) =>
    let server := (absolute server).toString
    let client : ClientConfig := match recording? with
      | none => { command := server, root, timeoutMs := 60000 }
      | some (recorder, directory) => {
        command := "python3", root, timeoutMs := 60000
        args := #[(absolute recorder).toString,
          (absolute directory / s!"{language}.wire.jsonl").toString, server] }
    { client, provenance := Json.mkObj [("consumer", toJson "Verso Manual")] : ProverProfiles.Config }
  let rust ← rustProfile "rust" { toConfig := config "rust" rustServer rustRoot, document := "src/lib.rs" }
  let rocq ← coqProfile "rocq" { toConfig := config "rocq" coqServer rocqRoot, document := "Probe.v" }
  let requests ← EIO.ofExcept <| (collect resolveSource document).mapError ClientError.invalidInput
  let bundle ← analyze #[rust, rocq] requests
  EIO.ofExcept <| (validateEvidence bundle).mapError ClientError.invalidInput
  return bundle

end RealProverWorkflow
