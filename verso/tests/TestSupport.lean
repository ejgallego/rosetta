/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import VersoRosetta
public import Rosetta

public section

namespace TestSupport
open Lean Rosetta VersoRosetta

def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do
    throw (IO.userError message)

def rejects (messageStart : String) : Except String α → Bool
  | .error message => message.startsWith messageStart
  | .ok _ => false

def checkOrigins (path : System.FilePath) (request : Request) : IO Unit := do
  let text ← IO.ofExcept request.checkedSourceIndex
  let source := SourceIndex.ofString (← IO.FS.readFile path)
  let uri := System.Uri.pathToUri path
  for line in [:text.lineCount] do
    let origin := request.origins[line]!
    check (origin.uri == uri) s!"expected authored origin {uri}, got {origin.uri}"
    let lineText := text.lineByteRange? line |>.map fun (start, stop) =>
      String.Pos.Raw.extract request.text ⟨start⟩ ⟨stop⟩
    let some lineText := lineText | throw <| IO.userError "missing request line"
    let some (start, stop) := source.byteRange? {
      start := ⟨origin.line, origin.character⟩
      «end» := ⟨origin.line, origin.character + lineText.utf16Length⟩ }
      | throw <| IO.userError "authored origin is outside its source"
    check (String.Pos.Raw.extract source.text ⟨start⟩ ⟨stop⟩ == lineText)
      "deindentation lost an exact authored line"

def elabWithInfo (env : Environment) (opts : Options) (input : String)
    (fileName : String := "<input>") :
    IO (MessageLog × Elab.InfoState × Environment) := do
  let inputCtx := Parser.mkInputContext input fileName
  let cmdState := { Elab.Command.mkState env {} opts with
    infoState := { enabled := true } }
  let finalState ← Elab.IO.processCommands inputCtx {} cmdState
  return (finalState.commandState.messages, finalState.commandState.infoState, finalState.commandState.env)

partial def collectHovers (infoState : Elab.InfoState) :
    Elab.InfoTree → Array (Syntax × String) → Array (Syntax × String)
  | .context _ tree, acc => collectHovers infoState tree acc
  | .node info children, acc =>
    let acc := match info with
      | .ofCustomInfo ⟨stx, data⟩ =>
        match data.get? Verso.Hover.CustomHover with
        | some h => acc.push (stx, h.markedString)
        | none => acc
      | _ => acc
    children.foldl (init := acc) fun acc child => collectHovers infoState child acc
  | .hole id, acc =>
    match infoState.assignment.find? id with
    | some t => collectHovers infoState t acc
    | none =>
      match infoState.lazyAssignment.find? id with
      | some t => collectHovers infoState t.get acc
      | none => acc

def waitForPath (path : System.FilePath) (timeoutMs : Nat := 3000) : IO Bool := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  while !(← path.pathExists) && (← IO.monoMsNow) < deadline do
    IO.sleep 10
  path.pathExists

def mockLspPath : IO System.FilePath :=
  IO.FS.realPath "tests/fixtures/mock_lsp.py"

def leanCancelFilterPath : IO System.FilePath :=
  IO.FS.realPath "tests/fixtures/lean_cancel_filter.py"

def liveServerOpts (base : Options := {}) : Options :=
  VersoRosetta.rosetta.live.set (Lean.Elab.inServer.set base true) true

def indexOf? (haystack needle : String) : Option Nat :=
  (haystack.splitOn needle).head?.bind fun prefixPart =>
    if prefixPart.length < haystack.length then some prefixPart.length else none

def pullDiagnostics (doc : Document) (timeoutMs : Nat := 5000)
    (cancel? : Option Std.CancellationToken := none) : EIO ClientError (Array Lsp.Diagnostic) := do
  let r ← doc.request "textDocument/diagnostic"
    (Json.mkObj [("textDocument", Json.mkObj [("uri", toJson doc.uri)])]) timeoutMs cancel?
  EIO.ofExcept <| (r.getObjValAs? (Array Lsp.Diagnostic) "items").mapError ClientError.protocol

def mockProfile (key languageId mode : String) (mockScript root : System.FilePath)
    (docPath : String := "Doc.mock") (env : Array (String × Option String) := #[])
    (timeoutMs : Nat := 5000) (coverage : String := "mock")
    (tokens? : Option (Outcome (Array SemanticSpan)) := none)
    (onText? : Option (String → BaseIO Unit) := none) : ContextProfile :=
  { key, languageId
    client := { command := "python3", args := #[mockScript.toString, mode], root, env, timeoutMs }
    overlay := AnalysisOverlay.static docPath
    collectDiagnostics := fun doc cancel? => do
      if let some onText := onText? then
        onText (← doc.text)
      let items ← pullDiagnostics doc timeoutMs cancel?
      return { coverage, diagnostics := items, tokens? } }

end TestSupport
