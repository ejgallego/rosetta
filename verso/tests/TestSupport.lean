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
