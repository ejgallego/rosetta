/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import VersoRosetta
public import Rosetta

public section

open Lean Rosetta Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace WorkflowSupport

def saveBundle (file : System.FilePath) (bundle : Bundle) : IO Unit := do
  IO.FS.writeFile file (← IO.ofExcept bundle.toJsonString)

def loadBundle (file : System.FilePath) : IO Bundle := do
  let text ← IO.FS.readFile file
  IO.ofExcept <| (Bundle.parseJson text).mapError fun error => s!"{file}: {error}"

/-- Resolve a document using the caller's Lake source directories. -/
def sourceResolver (dirs : Array System.FilePath) (document : Part Genre.Manual) : IO SourceResolver := do
  let dirs ← dirs.mapM IO.FS.realPath
  IO.ofExcept (← (resolveModuleSources dirs document).run)

/-- Offline rendering consults only saved evidence and compiled requests. -/
def renderDocument (resolveSource : SourceResolver) (bundle : Bundle) (document : Part Genre.Manual)
    (output : System.FilePath) (features : HtmlFeatures := {}) : IO UInt32 := do
  let enriched ← IO.ofExcept <| enrich resolveSource bundle document
  manualMain enriched (options := []) (config := {
    destination := output, emitHtmlSingle := .immediately, emitHtmlMulti := .immediately
    features })

end WorkflowSupport
