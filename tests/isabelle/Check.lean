/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

import Rosetta

open Lean Rosetta

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "usage: Check.lean EXPORT.json")
  let value ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let declarations ← IO.ofExcept (value.getObjValAs? (Array Json) "declarations")
  for declaration in declarations do
    let name ← IO.ofExcept (declaration.getObjValAs? String "name")
    let excerpt ← IO.ofExcept (declaration.getObjValAs? SourceExcerpt "excerpt")
    let selectionRange ← IO.ofExcept (declaration.getObjValAs? Lsp.Range "selectionRange")
    let some path := System.Uri.fileUriToPath? excerpt.location.uri
      | throw (IO.userError s!"Invalid file URI for {name}")
    let source ← IO.FS.readFile path
    let index := SourceIndex.ofString source
    let some (start, stop) := index.byteRange? excerpt.location.range
      | throw (IO.userError s!"Invalid excerpt range for {name}")
    let some (nameStart, nameStop) := index.byteRange? selectionRange
      | throw (IO.userError s!"Invalid selection range for {name}")
    unless start ≤ nameStart && nameStart < nameStop && nameStop ≤ stop do
      throw (IO.userError s!"Name selection falls outside the excerpt for {name}")
    let command := String.Pos.Raw.extract source ⟨start⟩ ⟨stop⟩
    let selection := String.Pos.Raw.extract source ⟨nameStart⟩ ⟨nameStop⟩
    unless excerpt.languageId == "isabelle" &&
        command == String.join (excerpt.pieces.toList.map (·.text)) &&
        (name == selection || name.endsWith ("." ++ selection)) do
      throw (IO.userError s!"Source excerpt or selection differs from the theory file for {name}")
  IO.println s!"Rosetta decoded {declarations.size} Isabelle declarations and verified their source ranges"
