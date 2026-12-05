/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import Rosetta

open Lean Rosetta Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace RosettaWorkflow

def saveBundle (file : System.FilePath) (bundle : Bundle) : IO Unit := do
  IO.ofExcept bundle.validate
  IO.FS.writeFile file (toJson bundle).pretty

def loadBundle (file : System.FilePath) : IO Bundle := do
  let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile file)
  let bundle ← IO.ofExcept <| (fromJson? json : Except String Bundle)
  IO.ofExcept bundle.validate
  return bundle

/-- Resolve the example modules using the examples' Lake source directory. -/
def exampleSourceResolver (document : Part Genre.Manual) : IO SourceResolver := do
  let dir ← IO.FS.realPath "examples"
  IO.ofExcept (← (resolveModuleSources #[dir] document).run)

/-- Offline rendering consults only saved evidence and compiled requests. -/
def renderDocument (resolveSource : SourceResolver) (bundle : Bundle) (document : Part Genre.Manual)
    (output : System.FilePath) (features : HtmlFeatures := {}) : IO UInt32 := do
  let enriched ← IO.ofExcept <| enrich resolveSource bundle document
  manualMain enriched (options := []) (config := {
    destination := output, emitHtmlSingle := .immediately, emitHtmlMulti := .immediately
    features })

end RosettaWorkflow
