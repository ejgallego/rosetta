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

#guard (collect (fun _ => .ok "file:///workspace/VersoRosettaTests.lean") document.toPart).toOption.any fun requests =>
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
"#
  let virtual := source ++ r#"
#guard (collect (fun _ => .error "unexpected source module") mixedEndings.toPart).toOption.any fun requests =>
  if let #[body, reference] := requests then
    let first := body.origins[0]!.line
    body.text == "alpha\r😀beta\n" &&
      body.origins.map (·.line) == #[first, first + 1, first + 2] &&
      reference.origins.map (·.line) == #[first + 4] &&
      (body.origins ++ reference.origins).all (·.uri == "authored:///<input>")
  else false
"#
  let env ← Lean.getEnv
  let options ← Lean.getOptions
  for fileName in #[none, some "untitled:Untitled-1",
      some "vscode-notebook-cell:/workspace/Book.ipynb#cell"] do
    let (_, messages) ← Lean.Elab.process virtual env options fileName
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data
  for (env, expected) in #[(env, "does not match Lean module"),
      (env.setMainModule .anonymous, "requires a named Lean module")] do
    let (_, messages) ← Lean.Elab.process source env options (some "examples/RosettaWorkflow.lean")
    unless ← messages.toList.anyM (fun message => do return (← message.data.toString).contains expected) do
      Lean.logError m!"missing authored file error: {expected}"
  let physical := source ++ r#"
#guard (collect (fun mod =>
  if mod == `RosettaWorkflow then .ok "file:///workspace/RosettaWorkflow.lean"
  else .error "unexpected source module") mixedEndings.toPart).toOption.any fun requests =>
    requests[0]?.any (·.origins[0]?.any (·.uri == "file:///workspace/RosettaWorkflow.lean"))
"#
  let fileUri := System.Uri.pathToUri (← IO.FS.realPath "examples/RosettaWorkflow.lean")
  let shortUri := "file:" ++ (fileUri.drop "file://".length).toString
  for fileName in #[shortUri, fileUri] do
    let (_, messages) ← Lean.Elab.process physical (env.setMainModule `RosettaWorkflow)
      options (some fileName)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data

-- Generate a large block so this test exercises compilation without a long fixture file.
run_cmd do
  let source := r#"open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) largeBlock "Large code block" :=
:::::::
```lspCode "large" (context := "demo")
"# ++ String.join (List.replicate 640 "foreign code\n") ++ r#"```
:::::::

#guard (collect (fun _ => .error "unexpected source module") largeBlock.toPart).toOption.any fun requests =>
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

#docs (Genre.Manual) shiftedUnicodeDocument "Unicode after editing prose" :=
:::::::
A new introduction adds lines before the unchanged code.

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

private def rejects (messageStart : String) : Except String α → Bool
  | .error message => message.startsWith messageStart
  | .ok _ => false

private def validationChecks : IO Unit := IO.FS.withTempDir fun temporary => do
  let root ← IO.FS.realPath temporary
  let emptyBundle : Bundle := { requests := #[], contexts := #[] }
  let pending : PendingRequest := {
    key := "fixture", context := "demo", kind := .code, text := "code"
    sourceModule? := some `Nested.Book, lineStarts := "0:0" }
  let part (request : PendingRequest) := { document.toPart with
    content := #[.other (VersoRosetta.Block.lspCode request) #[]] }
  let checkRejected (resolveSource : SourceResolver) (request : PendingRequest)
      (messageStart : String) : IO Unit := do
    let fixture := part request
    check (rejects messageStart (collect resolveSource fixture)) s!"collect should reject {messageStart}"
    check (rejects messageStart (enrich resolveSource emptyBundle fixture)) s!"enrich should reject {messageStart}"

  let fixture := part pending
  let checkDirs (dirs : Array System.FilePath) (message : String) : IO Unit := do
    let result ← (resolveModuleSources dirs fixture).run
    check (rejects message result) s!"source resolution should reject {message}"
  checkDirs #["relative"] "authored source directory must be absolute"
  checkDirs #[root / "bad\x00dir"] "authored source directory contains NUL"
  for dir in #["C:relative", "z:"] do
    checkDirs #[dir] "authored source directory must not be drive-relative"

  let first := root / "first"
  let second := root / "second"
  let path := first / "Nested/Book.lean"
  IO.FS.createDirAll (first / "Nested")
  IO.FS.createDirAll (second / "Nested")
  IO.FS.writeFile path ""
  checkDirs #[second] "missing authored source"
  let resolveSource ← IO.ofExcept (← (resolveModuleSources #[first, second] fixture).run)
  let requests ← IO.ofExcept <| collect resolveSource fixture
  check (requests[0]?.any (·.origins[0]?.any (·.uri == System.Uri.pathToUri path)))
    "Lean module did not resolve to its canonical nested path"
  check (rejects "missing authored source" (resolveSource `Nested.Missing)) "resolved an unknown module"
  let repeated ← IO.ofExcept (← (resolveModuleSources #[first, first / "."] fixture).run)
  check ((← IO.ofExcept <| collect repeated fixture) == requests)
    "equivalent source directories should resolve to a single file"
  IO.FS.writeFile (second / "Nested/Book.lean") ""
  checkDirs #[first, second] "ambiguous authored source"
  IO.FS.removeFile (second / "Nested/Book.lean")
  let linked ← IO.Process.output { cmd := "ln", args := #["-s", path.toString, (second / "Nested/Book.lean").toString] }
  check (linked.exitCode == 0) linked.stderr
  checkDirs #[second] "authored source for Nested.Book escapes source directory"

  for mod in #[.anonymous, .num `Nested 1] ++
      (#["", ".", "..", "with/slash", "with\\slash", "has:colon", "nul\x00byte"].map Name.mkSimple) do
    checkRejected resolveSource { pending with sourceModule? := some mod } "invalid authored source module"
  for name in #["«Book»", "#Book", "Book.v1"] do
    let mod := Name.str `Nested name
    let unusual := { pending with sourceModule? := some mod }
    let json := toJson unusual
    check ((← IO.ofExcept <| json.getObjValAs? (Array String) "sourceModule") == #["Nested", name])
      "authored module JSON should store raw string components"
    let decoded : PendingRequest ← IO.ofExcept <| fromJson? json
    check (decoded.sourceModule? == some mod) "module JSON changed a raw name component"
    let path := Lean.modToFilePath first mod "lean"
    IO.FS.writeFile path ""
    let fixture := part unusual
    let resolver ← IO.ofExcept (← (resolveModuleSources #[first] fixture).run)
    let requests ← IO.ofExcept <| collect resolver fixture
    check (requests[0]?.any (·.origins[0]?.any (·.uri == System.Uri.pathToUri path)))
      "module with an unusual name did not resolve to its exact filename"
  for uri in #["", "authored://bad\x00uri", "file:C:relative", "FILE:relative",
      "file:///tmp/escaped%00nul", "file:///tmp/raw\x00nul", "file://elsewhere/tmp/Book.lean",
      "file:///tmp/raw space", "file:///tmp/raw\ttab", "file:///tmp/raw\nnewline",
      "file:///tmp/raw\x01control", "file:///tmp/raw\x7fdel"] do
    checkRejected (fun _ => .ok uri) pending "invalid authored source URI"
  let escaped := "file:///tmp/encoded%20space"
  let requests ← IO.ofExcept <| collect (fun _ => .ok escaped) fixture
  check (requests[0]?.any (·.origins[0]?.any (·.uri == escaped)))
    "an encoded space should be accepted in a file URI"
  for starts in #["", "0", "0:", ":0", "-1:0", "0:+1", "x:1", "0:0:1", "0: 0", "1_0:2", "0:1_0"] do
    checkRejected resolveSource { pending with lineStarts := starts } "invalid authored line start"
  for starts in #["0:0;1:2", "0:0;"] do
    checkRejected resolveSource { pending with lineStarts := starts } "invalid authored line count"
  checkRejected resolveSource { pending with text := "one\rtwo", lineStarts := "0:0" } "invalid authored line count"
  for starts in #["42:0;1:0", "5:0;5:0"] do
    checkRejected resolveSource { pending with text := "one\rtwo", lineStarts := starts }
      "authored line starts must be strictly increasing"

def checkCompiledOrigins (sourceRoot : System.FilePath) : IO Unit := do
  for (relative, part) in #[("tests/VersoRosettaTests.lean", document.toPart),
      ("tests/VersoRosettaTests.lean", unicodeDocument.toPart),
      ("examples/RosettaWorkflow.lean", RosettaWorkflow.document)] do
    let dirs := #[sourceRoot / "tests", sourceRoot / "examples"]
    let resolveSource ← IO.ofExcept (← (resolveModuleSources dirs part).run)
    let requests ← IO.ofExcept <| collect resolveSource part
    check (!requests.isEmpty) "compiled Manual should contain requests"
    for request in requests do
      checkOrigins (sourceRoot / relative) request
  IO.println s!"Checked compiled origins under {System.Uri.pathToUri sourceRoot}"

private def snapshotHtmlChecks : IO Unit := do
  let extent : Lsp.Range := ⟨⟨1, 0⟩, ⟨1, 3⟩⟩
  let snapshot : SourceSnapshot := {
    uri := "file:///workspace/sample.cpp", range := ⟨⟨8, 2⟩, ⟨9, 3⟩⟩, text := "😀\nfoo", languageId := "cpp"
    tokens := .ok #[{ range := extent, tokenType := "function", modifiers := #[] }]
    diagnostics := #[{ range := extent, message := "sample warning", severity? := some .error }]
    queries := #[{ range := extent, hover := .ok (some ⟨"plaintext", "type <info>"⟩), definitions := .ok #[] }] }
  IO.ofExcept snapshot.validate
  let (html, state) := ((snapshotHtml (g := Genre.Manual) snapshot #[("id", "sample")]).run {
    linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
  let rendered := html.render
  for expected in #["id=\"sample\"", "class=\"lsp-panel\"", "lsp-function lsp-error",
      "data-verso-hover=\"0\"", "sample warning (line 10)"] do
    check ((rendered.splitOn expected).length > 1) s!"snapshot panel lost {expected}: {rendered}"
  check (state.dedup.get? 0 |>.any fun hover => (hover.render.splitOn "type &lt;info&gt;").length > 1)
    "snapshot hover did not use Verso's escaped hover table"

def run : IO Unit := IO.FS.withTempDir fun output => do
  let sourceRoot ← IO.FS.realPath "."
  validationChecks
  snapshotHtmlChecks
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
  let original := RosettaWorkflow.document
  let resolveSource ← RosettaWorkflow.exampleSourceResolver original
  let requests ← IO.ofExcept <| collect resolveSource original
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
  for changed in #[{ first with text := first.text.replace "sample" "changed" },
      { first with context := "other" }, { first with kind := .reference }] do
    check (rejects "analysis request changed" (replay.find changed)) "accepted changed request content"
  check (rejects "invalid authored line map" (replay.find { first with origins := #[] }))
    "accepted an invalid live line map"
  check (!(enrich resolveSource { replay with formatRevision := 1 } original).isOk) "accepted old bundle revision"
  let enriched ← IO.ofExcept <| enrich resolveSource replay original
  let mixed := { original with subParts := #[original.subParts[0]!, enriched.subParts[1]!] }
  let alternateUri := "file:///moved/RosettaWorkflow.lean"
  let alternate : SourceResolver := fun _ => .ok alternateUri
  let moved ← IO.ofExcept <| collect alternate original
  check (moved != requests && moved.all (fun request => request.origins.all (·.uri == alternateUri)))
    "alternate resolver did not move the compiled requests"
  for part in #[original, enriched, mixed] do
    check ((← IO.ofExcept <| collect resolveSource part) == requests) "enrichment changed authored requests"
    check ((← IO.ofExcept <| collect alternate part) == moved) "collection did not resolve live origins"
    let relocated ← IO.ofExcept <| enrich alternate replay part
    check ((← IO.ofExcept <| collect alternate relocated) == moved) "same bundle did not replay after relocation"
  runWorkflow "replay" escaped (output / "escaped")
  let resolveUnicode ← IO.ofExcept (← (resolveModuleSources #[sourceRoot / "tests"] unicodeDocument.toPart).run)
  let unicodeRequests ← IO.ofExcept <| collect resolveUnicode unicodeDocument.toPart
  let some unicode := unicodeRequests[0]? | throw <| IO.userError "missing Unicode request"
  check (unicode.text == "😀sample <>&\n  βeta\n") "nested code lost Unicode or indentation"
  checkOrigins (sourceRoot / "tests/VersoRosettaTests.lean") unicode
  let unicodeBundle : Bundle := {
    contexts := #[{
      key := "unicode", languageId := "mock", diagnosticCoverage := "fixture"
      completion := .null, generatedDiagnostics := #[] }]
    requests := #[{
      request := unicode, languageId := "mock", queries := #[]
      diagnostics := #[{ range := ⟨⟨0, 2⟩, ⟨0, 8⟩⟩, message := "sample warning" }]
      tokens := .ok #[
        { range := ⟨⟨0, 0⟩, ⟨0, 2⟩⟩, tokenType := "namespace", modifiers := #[] },
        { range := ⟨⟨0, 2⟩, ⟨0, 8⟩⟩, tokenType := "macro", modifiers := #[] },
        { range := ⟨⟨0, 9⟩, ⟨0, 12⟩⟩, tokenType := "operator", modifiers := #[] },
        { range := ⟨⟨1, 2⟩, ⟨1, 6⟩⟩, tokenType := "variable", modifiers := #[] }] }] }
  let unicodePart ← IO.ofExcept <| enrich resolveUnicode unicodeBundle unicodeDocument.toPart
  let code ← manualMain unicodePart (options := []) (config := {
    destination := output / "unicode", emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "Unicode HTML generation failed"
  let shiftedUri := "file:///moved/VersoRosettaTests.lean"
  let resolveShifted : SourceResolver := fun _ => .ok shiftedUri
  let shiftedReplay ← IO.ofExcept (Bundle.parseJson (← IO.ofExcept unicodeBundle.toJsonString))
  let #[shifted] ← IO.ofExcept (collect resolveShifted shiftedUnicodeDocument.toPart)
    | throw (IO.userError "missing prose-shifted request")
  check (unicode.sameContent shifted && unicode.origins[0]!.line != shifted.origins[0]!.line)
    "prose edit did not shift the origin of the same request"
  let shiftedManual := shiftedUnicodeDocument.toPart
  let conflicting := { shiftedManual with subParts := #[unicodeDocument.toPart] }
  check (rejects "conflicting request identity" (enrich resolveShifted shiftedReplay conflicting))
    "enrichment accepted two separately authored blocks with the same logical key"
  let repeated := { shiftedManual with subParts := #[shiftedManual] }
  let repeated ← IO.ofExcept (enrich resolveShifted shiftedReplay repeated)
  check ((← IO.ofExcept (collect resolveShifted repeated)) == #[shifted, shifted])
    "enrichment rejected repeated inclusion after relocating and shifting the authored block"
  let rebound ← IO.ofExcept (shiftedReplay.find shifted)
  let #[location] ← IO.ofExcept (rebound.request.authoredLocations rebound.diagnostics[0]!.range)
    | throw (IO.userError "missing rebound diagnostic location")
  let origin := shifted.origins[0]!
  check (location.uri == shiftedUri && location.range ==
    ⟨⟨origin.line, origin.character + 2⟩, ⟨origin.line, origin.character + 8⟩⟩)
    "diagnostic did not rebind to the new URI and prose-shifted UTF-16 range"
  let shiftedPart ← IO.ofExcept (enrich resolveShifted shiftedReplay shiftedUnicodeDocument.toPart)
  let shiftedOutput := output / "shifted"
  let code ← manualMain shiftedPart (options := []) (config := {
    destination := shiftedOutput, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "prose-shifted HTML generation failed"
  let html ← IO.FS.readFile (shiftedOutput / "html-single/index.html")
  check ((html.splitOn s!"sample warning (source line {origin.line + 1})").length > 1)
    "rendered diagnostic kept the previous authored line number"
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
