/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

import RosettaWorkflow

public def main (args : List String) : IO UInt32 := do
  let examples ← IO.FS.realPath "examples"
  let resolveSource ← IO.ofExcept (← (VersoRosetta.resolveModuleSources #[examples] RosettaWorkflow.document).run)
  match args with
  | ["analyze", server, output] =>
    let bundle ← (RosettaWorkflow.analyzeDocument resolveSource server).toIO (IO.userError ∘ toString)
    IO.FS.createDirAll output
    IO.FS.writeFile (System.FilePath.mk output / "analysis.json") (← IO.ofExcept bundle.toJsonString)
    RosettaWorkflow.render resolveSource bundle output
  | ["replay", saved, output] =>
    let text ← IO.FS.readFile saved
    let bundle ← IO.ofExcept <| (Rosetta.Bundle.parseJson text).mapError fun error => s!"{saved}: {error}"
    RosettaWorkflow.render resolveSource bundle output
  | _ => throw <| IO.userError "usage: rosetta-workflow analyze SERVER.py OUTPUT | replay BUNDLE.json OUTPUT"
