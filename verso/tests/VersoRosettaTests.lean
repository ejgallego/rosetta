/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import RosettaWorkflow

open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace VersoRosettaTests

#docs (Genre.Manual) document "Inert foreign-language requests" :=
:::::::
```lspCode "body" (context := "demo")
foreign code
```

A named reference {lspRef "reference" "foreign" (context := "demo")}[] shares its context.
:::::::

#guard (collect "/workspace" document.toPart).toOption.any fun requests =>
  requests.size == 2 && requests[0]!.kind == .code && requests[1]!.kind == .reference &&
    requests.all (·.context == "demo") && requests[0]!.text == "foreign code\n" &&
    requests[1]!.text == "foreign"

#guard requestKey "a:b" "c" != requestKey "a" "b:c"

run_cmd do
  let source := r#"open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) mixedEndings "Mixed line endings" :=
:::::::
```lspCode "mixed" (context := "demo")
"# ++ "alpha\r😀beta\n" ++ r#"```

A named reference {lspRef "after" "alpha" (context := "demo")}[].
:::::::

#guard (collect "/workspace" mixedEndings.toPart).toOption.any fun requests =>
  if let #[body, reference] := requests then
    let first := body.origins[0]!.line
    body.text == "alpha\r😀beta\n" &&
      body.origins.map (·.line) == #[first, first + 1, first + 2] &&
      reference.origins.map (·.line) == #[first + 4] &&
      (body.origins ++ reference.origins).all (·.uri == "authored:///<input>")
  else false
"#
  let (_, messages) ← Lean.Elab.process source (← Lean.getEnv) (← Lean.getOptions)
  if messages.hasErrors then
    for message in messages.toList do Lean.logError message.data

-- Generate a large block so this test exercises compilation without a long fixture file.
run_cmd do
  let source := r#"open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) largeBlock "Large code block" :=
:::::::
```lspCode "large" (context := "demo")
"# ++ String.join (List.replicate 640 "foreign code\n") ++ r#"```
:::::::

#guard (collect "/workspace" largeBlock.toPart).toOption.any fun requests =>
  if let #[body] := requests then
    let origin := fun line => ({ uri := "authored:///<input>", line, character := 0 } : Rosetta.LineOrigin)
    body.origins.size == 641 &&
      body.origins[0]? == some (origin 5) &&
      body.origins[320]? == some (origin 325) &&
      body.origins[639]? == some (origin 644) &&
      body.origins[640]? == some (origin 645)
  else false
"#
  let options ← Lean.getOptions
  unless Lean.maxRecDepth.get options == 512 do
    Lean.throwError "expected the default maxRecDepth of 512"
  let (_, messages) ← Lean.Elab.process source (← Lean.getEnv) options
  if messages.hasErrors then
    for message in messages.toList do Lean.logError message.data

end VersoRosettaTests

open Lean Rosetta

namespace VersoRosettaTests

#docs (Genre.Manual) unicodeDocument "Unicode and indentation" :=
:::::::
* A nested code block:

  ```lspCode "unicode" (context := "unicode")
  😀sample <>&
    βeta
  ```
:::::::

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError message

private def checkOrigins (path : System.FilePath) (request : Request) : IO Unit := do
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

private def validationChecks (sourceRoot : System.FilePath) : IO Unit := do
  let emptyBundle : Bundle := { requests := #[], contexts := #[] }
  let pending : PendingRequest := {
    key := "fixture", context := "demo", kind := .code, text := "code"
    sourcePath? := some "tests/VersoRosettaTests.lean", lineStarts := "0:0" }
  let part (request : PendingRequest) := { document.toPart with
    content := #[.other (VersoRosetta.Block.lspCode request) #[]] }
  let rejected {α : Type} (messageStart : String) (result : Except String α) : Bool := match result with
    | .error message => message.startsWith messageStart
    | .ok _ => false
  let checkRejected (root : System.FilePath) (request : PendingRequest) (messageStart : String) : IO Unit := do
    let fixture := part request
    check (rejected messageStart (collect root fixture)) s!"collect should reject {messageStart}"
    check (rejected messageStart (enrich root emptyBundle fixture)) s!"enrich should reject {messageStart}"
  checkRejected "relative" pending "authored source root must be absolute"
  let fromRoot ← IO.ofExcept <| collect "/" (part pending)
  check (fromRoot[0]?.any (·.origins[0]?.any (·.uri == "file:///tests/VersoRosettaTests.lean")))
    "a root directory should resolve each path with one separator"
  for path in #["", "../escape", "/abs", "nested\\file", ".", "nested/../file",
      "nested/./file", "nested//file", "nested/file/", "C:/file", "C:file", "bad\x00name"] do
    checkRejected sourceRoot { pending with sourcePath? := some path } "invalid workspace-relative authored source path"
  for starts in #["", "0", "0:", ":0", "-1:0", "0:+1", "x:1", "0:0:1", "0: 0"] do
    checkRejected sourceRoot { pending with lineStarts := starts } "invalid authored line start"
  for starts in #["0:0;1:2", "0:0;"] do
    checkRejected sourceRoot { pending with lineStarts := starts } "invalid authored line count"
  checkRejected sourceRoot { pending with text := "one\rtwo", lineStarts := "0:0" } "invalid authored line count"

def checkCompiledOrigins (sourceRoot : System.FilePath) : IO Unit := do
  for (relative, part) in #[("tests/VersoRosettaTests.lean", document.toPart),
      ("tests/VersoRosettaTests.lean", unicodeDocument.toPart),
      ("examples/RosettaWorkflow.lean", RosettaWorkflow.document)] do
    let requests ← IO.ofExcept <| collect sourceRoot part
    check (!requests.isEmpty) "compiled Manual should contain requests"
    for request in requests do
      checkOrigins (sourceRoot / relative) request
  IO.println s!"Checked compiled origins under {System.Uri.pathToUri sourceRoot}"

def run : IO Unit := IO.FS.withTempDir fun output => do
  let sourceRoot ← IO.FS.realPath "."
  validationChecks sourceRoot
  let executable := (← IO.appPath).parent.getD "." / "rosetta-workflow"
  let emptyPath := output / "empty-path"
  IO.FS.createDir emptyPath
  let runWorkflow (stage : String) (input destination : System.FilePath) : IO Unit := do
    let result ← IO.Process.output {
      cmd := executable.toString
      args := #[stage, input.toString, destination.toString]
      env := if stage == "replay" then #[("PATH", some emptyPath.toString)] else #[] }
    check (result.exitCode == 0) s!"Workflow {stage} failed: {result.stdout}\n{result.stderr}"
  let analyzed := output / "analyzed"
  let saved := analyzed / "analysis.json"
  runWorkflow "analyze" "../tests/lsp/mock_server.py" analyzed
  runWorkflow "replay" saved (output / "replayed")
  let requests ← IO.ofExcept <| collect sourceRoot RosettaWorkflow.document
  check (requests.size == 4) "repeated inclusions were not collected"
  let bundle ← RosettaWorkflow.loadBundle saved
  check (bundle.requests.size == 2) "identical requests did not share analysis"
  check (bundle.contexts[0]?.any fun context => context.completion.getObjValD "kind" == toJson "full")
    "analysis did not save the mock's diagnostic report"
  check (bundle.requests.all fun snapshot => !snapshot.queries.isEmpty) "analysis did not collect queries"
  check (bundle.requests.all fun snapshot => match snapshot.tokens with
    | .ok spans => !spans.isEmpty | _ => false) "analysis did not produce semantic coloring"
  check (bundle.requests.all fun snapshot => snapshot.queries.all fun query => match query.hover with
    | .ok (some hover) => !hover.text.isEmpty | _ => false) "analysis did not produce successful hovers"
  -- Untrusted hover text must remain text even after saved-data replay.
  let bundle := { bundle with requests := bundle.requests.map fun snapshot =>
    { snapshot with queries := snapshot.queries.map fun query =>
      { query with hover := .ok (some { format := "plaintext", text := "<script>alert('hover')</script>&" }) } } }
  let escaped := output / "escaped.json"
  RosettaWorkflow.saveBundle escaped bundle
  let replay ← RosettaWorkflow.loadBundle escaped
  check (toJson replay == toJson bundle) "bundle round trip changed evidence"
  let some first := requests[0]? | throw <| IO.userError "missing test request"
  check (!(replay.find { first with text := first.text ++ "changed" }).isOk) "accepted changed source"
  check (!(replay.find { first with origins := first.origins.map fun o => { o with line := o.line + 1 } }).isOk)
    "accepted changed authored origins"
  check (!(enrich sourceRoot { replay with formatRevision := 1 } RosettaWorkflow.document).isOk) "accepted old bundle revision"
  let enriched ← IO.ofExcept <| enrich sourceRoot replay RosettaWorkflow.document
  check ((← IO.ofExcept <| collect sourceRoot enriched) == requests) "enrichment changed authored requests"
  runWorkflow "replay" escaped (output / "escaped")
  let unicodeRequests ← IO.ofExcept <| collect sourceRoot unicodeDocument.toPart
  let some unicode := unicodeRequests[0]? | throw <| IO.userError "missing Unicode request"
  check (unicode.text == "😀sample <>&\n  βeta\n") "nested code lost Unicode or indentation"
  checkOrigins (sourceRoot / "tests/VersoRosettaTests.lean") unicode
  let unicodeBundle : Bundle := {
    contexts := #[{
      key := "unicode", languageId := "mock", diagnosticCoverage := "fixture"
      completion := .null, generatedDiagnostics := #[] }]
    requests := #[{
      request := unicode, languageId := "mock", diagnostics := #[], queries := #[]
      tokens := .ok #[{
        range := { start := ⟨0, 2⟩, «end» := ⟨0, 8⟩ }
        tokenType := "function", modifiers := #[] }] }] }
  let unicodePart ← IO.ofExcept <| enrich sourceRoot unicodeBundle unicodeDocument.toPart
  let code ← manualMain unicodePart (options := []) (config := {
    destination := output / "unicode", emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "Unicode HTML generation failed"
  let checked ← IO.Process.output {
    cmd := "python3", args := #["tests/check_rendering.py", output.toString] }
  check (checked.exitCode == 0) s!"HTML regression: {checked.stdout}\n{checked.stderr}"
  IO.println checked.stdout

end VersoRosettaTests

def main (args : List String) : IO Unit := do
  match args with
  | [] => VersoRosettaTests.run
  | ["check-origins"] => VersoRosettaTests.checkCompiledOrigins (← IO.FS.realPath ".")
  | _ => throw (IO.userError "usage: VersoRosettaTests [check-origins]")
