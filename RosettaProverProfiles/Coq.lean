/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module
public import RosettaProverProfiles.Common
import all RosettaProverProfiles.Common
public section
namespace Rosetta.ProverProfiles
open Lean _root_.Rosetta.ProverProfiles.Internal

structure CoqConfig extends Config where
  document : System.FilePath

/-- Enable automatic checking and final push diagnostics in coq-lsp. -/
def coqClientConfig (client : ClientConfig) : EIO ClientError ClientConfig := do
  let options ← objectOptions client.initializationOptions "initializationOptions"
  return { client with initializationOptions := options.mergeObj <| Json.mkObj [
    ("check_only_on_request", toJson false),
    ("eager_diagnostics", toJson false),
    ("send_diags", toJson true)] }

/-- Wait for the admitted version's final push before asking for the terminal
coq/getDocument result. Both steps share a deadline. An earlier request can
remain pending after a failure. -/
def coqDiagnostics (doc : Document) (timeoutMs : Nat := 60000)
    (cancel? : Option Std.CancellationToken := none) : EIO ClientError DiagnosticEvidence := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let snapshot ← waitForVersionDiagnostics "coq-lsp current-version diagnostics" doc deadline cancel?
  let params := Json.mkObj [("textDocument", Json.mkObj [
    ("uri", toJson doc.uri), ("version", toJson doc.version)])]
  let completion ← doc.request "coq/getDocument" params (← remainingTime "coq/getDocument" deadline) cancel?
  let status ← EIO.ofExcept <| ((completion.getObjVal? "completed") >>= (·.getObjValAs? (Array String) "status")).mapError ClientError.protocol
  unless status == #["Yes"] || status == #["Failed"] do
    throw <| ClientError.protocol s!"expected terminal coq-lsp completion status: {repr status}"
  return {
    incompleteReason? := if status == #["Failed"] then some "coq-lsp reported failed document checking" else none
    coverage := "coq-lsp final current-version push diagnostics and getDocument", completion
    diagnostics := snapshot.diagnostics }

/-- Analyze an existing Rocq project member and query references with Check. -/
def coqProfile (key : String) (config : CoqConfig) : EIO ClientError ContextProfile := do
  return {
    key, languageId := "coq", client := ← coqClientConfig config.client
    overlay := AnalysisOverlay.static config.document
    referenceEnvelope := fun _ => ("Check ", ".")
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => coqDiagnostics doc config.readinessTimeoutMs cancel? }

end Rosetta.ProverProfiles
