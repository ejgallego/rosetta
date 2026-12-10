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

structure ClangdConfig extends Config where
  document : System.FilePath
  languageId : String := "cpp"
  compileCommandsDir? : Option System.FilePath := none
  backgroundIndex : Bool := false
  preamble : String := ""

private def clangdReferenceOffset : String → Nat :=
  qualifiedReferenceOffset "::" (some "::") isIdentifierCandidate

/-- Configure clangd's compilation database and background index, using UTF-16 offsets.
Relative database directories resolve against the client's project root. -/
def clangdClientConfig (client : ClientConfig) (compileCommandsDir? : Option System.FilePath := none)
    (backgroundIndex : Bool := false) : EIO ClientError ClientConfig := do
  for arg in client.args do
    let flag := (arg.splitOn "=").head!
    if #["--offset-encoding", "-offset-encoding", "--compile-commands-dir", "-compile-commands-dir",
        "--background-index", "-background-index"].contains flag then
      throw (.invalidInput s!"configure clangd flag {flag} through clangdClientConfig")
  let mut args := client.args ++ #["--offset-encoding=utf-16",
    if backgroundIndex then "--background-index" else "--background-index=false"]
  if let some dir := compileCommandsDir? then
    if dir.toString.isEmpty || dir.toString.contains '\x00' then
      throw (.invalidInput "clangd compilation database directory must be a nonempty path without NUL")
    let dir ← if dir.isAbsolute then pure dir else do
      let root ← IO.FS.realPath client.root
      pure (root / dir)
    args := args.push s!"--compile-commands-dir={dir}"
  return { client with args }

/-- Await clangd's push diagnostics for the admitted document version. -/
def clangdDiagnostics (doc : Document) (timeoutMs : Nat := 60000)
    (cancel? : Option Std.CancellationToken := none) : EIO ClientError DiagnosticEvidence := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let snapshot ← waitForVersionDiagnostics "clangd current-version diagnostics" doc deadline cancel?
  return {
    coverage := "clangd current-version push diagnostics"
    completion := Json.mkObj [("admittedDocumentVersion", toJson doc.version)]
    diagnostics := snapshot.diagnostics }

/-- Analyze an existing C-family project member. Each reference expression is
wrapped in an indexed function. Simple qualified names query their final segment. -/
def clangdProfile (key : String) (config : ClangdConfig) : EIO ClientError ContextProfile := do
  unless #["c", "cpp", "objective-c", "objective-cpp"].contains config.languageId do
    throw (.invalidInput s!"unsupported clangd language ID: {config.languageId}")
  let preamble := config.preamble ++
    (if config.preamble.isEmpty || config.preamble.endsWith "\n" then "" else "\n")
  return {
    key, languageId := config.languageId
    client := ← clangdClientConfig config.client config.compileCommandsDir? config.backgroundIndex
    overlay := AnalysisOverlay.static config.document preamble
    referenceEnvelope := fun index =>
      (s!"__attribute__((__unused__)) static void rosetta_reference_{index}(void) \{ (void)(", "); }")
    referenceQueryOffset := clangdReferenceOffset
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => clangdDiagnostics doc config.readinessTimeoutMs cancel?
    collectSourceDiagnostics? := some fun doc cancel? => clangdDiagnostics doc config.readinessTimeoutMs cancel? }

end Rosetta.ProverProfiles
