/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

import RosettaProverProfiles
import RosettaTestSupport
import RosettaTestSuite

open Lean Rosetta
open RosettaTestSupport (check range)

private def queryParams (uri : String) (line character : Nat) : Json := Json.mkObj [
  ("textDocument", Json.mkObj [("uri", toJson uri)]),
  ("position", toJson (⟨line, character⟩ : Lsp.Position))]

private def probe (language command root : String) : EIO ClientError Unit := do
  let root ← IO.FS.realPath root
  let config : ProverProfiles.Config := { client := { command, root, timeoutMs := 15000 } }
  let profile ← match language with
    | "rust" => ProverProfiles.rustProfile language { toConfig := config, document := "src/lib.rs" }
    | "rocq" => ProverProfiles.coqProfile language { toConfig := config, document := "Probe.v" }
    | _ => throw <| ClientError.invalidInput s!"unknown probe language: {language}"
  let file := root / (← profile.overlay).document
  let text ← IO.FS.readFile file
  let uri := (System.Uri.pathToUri file : String)
  Client.withSession profile.client fun client => do
    let mut document ← client.openDocument uri profile.languageId text
    let baseline ← profile.collectDiagnostics document none
    let (line, character) := if language == "rust" then (7, 32) else (6, 7)
    let result ← document.request "textDocument/definition" (queryParams uri line character)
    let targets ← IO.ofExcept <| definitionTargets result
    let hover ← document.request "textDocument/hover" (queryParams uri line character)
    let (blockLine, blockCharacter) := if language == "rust" then (4, 36) else (2, 20)
    let blockDefinition ← document.request "textDocument/definition" (queryParams uri blockLine blockCharacter)
    let blockTargets ← IO.ofExcept <| definitionTargets blockDefinition
    check (targets.any fun target => blockTargets.any fun block =>
      target.uri == block.uri && target.selectionRange == block.selectionRange)
      "block and named reference did not resolve to the same declaration"
    let caps ← client.capabilities
    let spans ← if caps.getObjValD "semanticTokensProvider" == .null then pure #[] else do
      let spans ← document.semanticTokens
      check (!spans.isEmpty) "server advertised semantic tokens but returned no spans"
      pure spans
    check (!(baseline.diagnostics.any (·.severity? == some .error))) "valid authored block has errors"

    -- Analyze an unsaved invalid fragment in the real project. The prefix is
    -- generated context; only the fragment has an authored-source location.
    let invalid := if language == "rust" then "fn invalid( {\n"
      else "Check missing_name.\n"
    let invalidSource := SourceIndex.ofString invalid
    let projection ← IO.ofExcept <| compose #[.generated (text ++ "\n"),
      .source { uri := "verso-source://spike/invalid", source := invalidSource, range := invalidSource.fullRange }]
    document ← document.change projection.text
    let errors ← profile.collectDiagnostics document none
    let invalidHasError := errors.diagnostics.any (·.severity? == some .error)
    let mut mappedLocations := #[]
    for diagnostic in errors.diagnostics do
      let (_, mapped) ← IO.ofExcept <| projection.mapServerRange diagnostic.range
      for location in mapped.locations do
        mappedLocations := mappedLocations.push <| Json.mkObj [
          ("uri", toJson location.uri), ("range", toJson location.range),
          ("message", toJson diagnostic.message)]
    document ← document.change text
    let restored ← profile.collectDiagnostics document none
    check (!(restored.diagnostics.any (·.severity? == some .error))) "error survived document restoration"

    let mut detachedDefinition := Json.null
    if language == "rust" then
      let detachedUri := (System.Uri.pathToUri (root / "Detached.rs") : String)
      let detached ← client.openDocument detachedUri "rust"
        "use rosetta_spike::step;\nfn probe() { let _ = step; }\n"
      detachedDefinition ← detached.request "textDocument/definition" (queryParams detachedUri 1 22)
    let (notifications, dropped) ← client.notifications
    let diagnostics ← document.diagnostics
    let output := Json.mkObj [
      ("language", toJson language), ("capabilities", caps),
      ("definition", result), ("targets", toJson targets), ("hover", hover),
      ("blockDefinition", blockDefinition), ("semanticSpans", toJson spans),
      ("baselineDiagnostics", toJson baseline.diagnostics), ("completion", baseline.completion),
      ("invalidCompletion", errors.completion), ("invalidDiagnostics", toJson errors.diagnostics),
      ("mappedDiagnostics", toJson mappedLocations), ("restoredDiagnostics", toJson restored.diagnostics),
      ("detachedDefinition", detachedDefinition),
      ("diagnostics", toJson diagnostics), ("notifications", toJson notifications),
      ("droppedNotifications", toJson dropped), ("stderr", toJson (← client.stderr))]
    IO.println output.compress
    check invalidHasError "invalid fragment produced no error"
    check (!mappedLocations.isEmpty) "real diagnostic did not map to the authored fragment"
    check (!targets.isEmpty) s!"{language}: no definition targets"
    check (hover != Json.null) s!"{language}: no hover"

public def main (args : List String) : IO Unit := do
  match args with
  | ["mock", server] =>
    RosettaTestSuite.PureAndDocuments.run
    (RosettaTestSuite.Profiles.run server *>
      RosettaTestSuite.TransportAndClient.run server *>
      RosettaTestSuite.DocumentScope.run server *>
      RosettaTestSuite.Analysis.run server *>
      RosettaTestSuite.ProverRunners.run server *>
      RosettaTestSuite.SourceExcerpts.run server *>
      RosettaTestSuite.WorkspaceAndSnapshots.run server).toIO (IO.userError ∘ toString)
  | ["probe", language, command, root] => (probe language command root).toIO (IO.userError ∘ toString)
  | _ => throw <| IO.userError "usage: rosetta-spike mock SERVER.py | probe LANGUAGE COMMAND ROOT"
