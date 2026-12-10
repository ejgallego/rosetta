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

structure RustConfig extends Config where
  document : System.FilePath

private def rustReferenceOffset : String → Nat :=
  qualifiedReferenceOffset "::" (some "::") fun segment =>
    isIdentifierCandidate (segment.dropPrefix "r#").toString

/-- Enable rust-analyzer native diagnostics and disable check-on-save, build scripts and proc macros. -/
def rustClientConfig (client : ClientConfig) : EIO ClientError ClientConfig := do
  let options ← objectOptions client.initializationOptions "initializationOptions"
  let cargo ← objectOptions (options.getObjValD "cargo") "cargo"
  let scripts ← objectOptions (cargo.getObjValD "buildScripts") "cargo.buildScripts"
  let procMacro ← objectOptions (options.getObjValD "procMacro") "procMacro"
  let diagnostics ← objectOptions (options.getObjValD "diagnostics") "diagnostics"
  let experimental ← objectOptions client.experimentalCapabilities "experimentalCapabilities"
  return { client with
    initializationOptions := options.mergeObj <| Json.mkObj [
      ("checkOnSave", toJson false),
      ("cargo", cargo.mergeObj <| Json.mkObj [("buildScripts", scripts.mergeObj <| Json.mkObj [("enable", toJson false)])]),
      ("procMacro", procMacro.mergeObj <| Json.mkObj [("enable", toJson false)]),
      ("diagnostics", diagnostics.mergeObj <| Json.mkObj [("enable", toJson true)])]
    experimentalCapabilities := experimental.mergeObj <| Json.mkObj [("serverStatusNotification", toJson true)]
    retainedNotificationMethods := client.retainedNotificationMethods.push "experimental/serverStatus" }

/-- Observe process-wide quiescence, then pull diagnostics for this admitted document
using the same deadline. -/
def rustDiagnostics (doc : Document) (timeoutMs : Nat := 60000)
    (cancel? : Option Std.CancellationToken := none) : EIO ClientError DiagnosticEvidence := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let status ← doc.client.waitForNotification "experimental/serverStatus" (fun status =>
    (status.getObjValAs? Bool "quiescent").toOption == some true) timeoutMs cancel?
  let params := Json.mkObj [("textDocument", Json.mkObj [("uri", toJson doc.uri)])]
  let report ← doc.request "textDocument/diagnostic" params
    (← remainingTime "textDocument/diagnostic" deadline) cancel?
  let diagnostics ← EIO.ofExcept <| (report.getObjValAs? (Array Lsp.Diagnostic) "items").mapError ClientError.protocol
  return {
    coverage := "rust-analyzer native pull diagnostics (cargo check disabled)"
    completion := Json.mkObj [("observedProcessStatus", status),
      ("admittedDocumentVersion", toJson doc.version)]
    diagnostics }

/-- Analyze an existing Rust project member. Simple qualified references query the final
segment, including Rust raw identifiers. Set referenceQueryOffset for other expressions. -/
def rustProfile (key : String) (config : RustConfig) : EIO ClientError ContextProfile := do
  return {
    key, languageId := "rust", client := ← rustClientConfig config.client
    overlay := AnalysisOverlay.static config.document
    referenceEnvelope := fun _ => ("const _: () = { let _ = ", "; };")
    referenceQueryOffset := rustReferenceOffset
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => rustDiagnostics doc config.readinessTimeoutMs cancel?
    collectSourceDiagnostics? := some fun doc cancel? => rustDiagnostics doc config.readinessTimeoutMs cancel? }

end Rosetta.ProverProfiles
