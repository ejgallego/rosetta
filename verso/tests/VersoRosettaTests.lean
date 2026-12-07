/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import RosettaWorkflow
import WorkflowSupport

open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace VersoRosettaTests

#docs (Genre.Manual) document "Inert foreign-language requests" :=
:::::::
```lspCode "body" (context := "demo")
foreign code
```

A named reference {lspRef "reference" (context := "demo")}[`foreign`] shares its context.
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

A named reference {lspRef "after" (context := "demo")}[`alpha`].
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

run_cmd do
  let source := r#"open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) keylessFirst "Keyless snippets" :=
:::::::
```lspCode (context := "stable")
step
```
{lspRef (context := "stable")}[`step`]
:::::::

#docs (Genre.Manual) keylessSecond "Additional snippets" :=
:::::::
```lspCode (context := "stable")
step
```
{lspRef (context := "stable")}[step]
{lspRef "auto" (context := "stable")}[`step`]
:::::::

run_cmd do
  let resolveSource : SourceResolver := fun _ => .ok "file:///Stable.lean"
  let first ← IO.ofExcept (collect resolveSource keylessFirst.toPart)
  let second ← IO.ofExcept (collect resolveSource keylessSecond.toPart)
  Lean.logInfo (Lean.toJson ((first ++ second).map (·.key))).compress
"#
  let env := (← Lean.getEnv).setMainModule `Stable
  let options ← Lean.getOptions
  let mut previous? := none
  for (fileName, prose) in #[("/checkout-a/Stable.lean", ""), ("/checkout-b/Stable.lean", "New prose.\n\n")] do
    let content := source.replace ":::::::\n```" (":::::::\n" ++ prose ++ "```")
    let (_, messages) ← Lean.Elab.process content env options (some fileName)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data
    let mut keys := #[]
    for message in messages.toList do
      if message.severity == .information then
        if let .ok (observed : Array String) := Lean.Json.parse (← message.data.toString) >>= Lean.fromJson? then
          keys := observed
    unless keys.size == 5 && keys.toList.Nodup && keys[4]? == some (requestKey "stable" "auto") do
      Lean.throwError m!"expected four distinct automatic keys and one explicit key, got {Lean.toJson keys}"
    for (key, occurrence) in (keys.extract 0 4).zip #[0, 0, 1, 1] do
      let .ok (.arr #[.str "stable", .str "auto", .str tag]) := Lean.Json.parse key
        | Lean.throwError "expected a compact three-element automatic key"
      let [digest, index] := tag.splitOn "-"
        | Lean.throwError m!"expected <digest>-<index> automatic key tag, got {tag}"
      let isHex := fun (c : Char) => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')
      unless digest.length == 16 && digest.all isHex && index == toString occurrence do
        Lean.throwError m!"unexpected automatic key digest or occurrence: {tag}"
      unless !key.contains "step" do
        Lean.throwError m!"automatic key embedded raw snippet text: {key}"
    let digestOf (key : String) :=
      match Lean.Json.parse key with
      | .ok (.arr #[_, _, .str tag]) => (tag.splitOn "-")[0]?.getD ""
      | _ => ""
    unless digestOf keys[0]! == digestOf keys[2]! && digestOf keys[1]! == digestOf keys[3]! &&
        digestOf keys[0]! != digestOf keys[1]! do
      Lean.throwError m!"unexpected automatic key digests: {Lean.toJson keys}"
    if let some previous := previous? then
      unless keys == previous do Lean.throwError "prose or checkout relocation changed automatic keys"
    previous? := some keys
  let virtualSource := r#"open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) virtualDoc "Virtual keyless" :=
:::::::
{lspRef (context := "stable")}[`step`]
:::::::

run_cmd do
  let requests ← IO.ofExcept (collect (fun _ => .error "virtual source resolved a module") virtualDoc.toPart)
  Lean.logInfo (Lean.toJson (requests.map (·.key))).compress
"#
  let mut virtualKeys := #[]
  for (mod, fileName) in #[(`First, "untitled:First"), (`Second, "untitled:Second")] do
    let (_, messages) ← Lean.Elab.process virtualSource (env.setMainModule mod) options (some fileName)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data
    let mut observed := #[]
    for message in messages.toList do
      if message.severity == .information then
        if let .ok (ks : Array String) := Lean.Json.parse (← message.data.toString) >>= Lean.fromJson? then
          observed := ks
    unless observed.size == 1 do
      Lean.throwError m!"expected one virtual automatic key for {mod}, got {Lean.toJson observed}"
    virtualKeys := virtualKeys.push observed[0]!
  unless virtualKeys.size == 2 && virtualKeys[0]! != virtualKeys[1]! do
    Lean.throwError m!"named virtual modules collided on automatic key: {Lean.toJson virtualKeys}"
  for fileName in #["vscode-notebook-cell:/checkout-a/Book.ipynb#cell1",
      "vscode-notebook-cell:/checkout-b/Book.ipynb#cell2"] do
    let (_, messages) ← Lean.Elab.process virtualSource (env.setMainModule `_stdin) options (some fileName)
    unless ← messages.toList.anyM (fun message => do
        return message.severity == .error &&
          (← message.data.toString).contains "keyless Rosetta requests require a named Lean module") do
      Lean.throwError m!"unnamed virtual buffer {fileName} should require an explicit key"
  let keyedNotebook := virtualSource.replace "{lspRef (context := \"stable\")}" "{lspRef \"cell\" (context := \"stable\")}"
  let mut keyed := #[]
  for fileName in #["vscode-notebook-cell:/checkout-a/Book.ipynb#cell",
      "vscode-notebook-cell:/checkout-b/Book.ipynb#cell"] do
    let (_, messages) ← Lean.Elab.process keyedNotebook (env.setMainModule `_stdin) options (some fileName)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data
    let mut observed := #[]
    for message in messages.toList do
      if message.severity == .information then
        if let .ok (ks : Array String) := Lean.Json.parse (← message.data.toString) >>= Lean.fromJson? then
          observed := ks
    unless observed.size == 1 do
      Lean.throwError m!"expected one keyed notebook request for {fileName}, got {Lean.toJson observed}"
    keyed := keyed.push observed[0]!
  unless keyed == #[requestKey "stable" "cell", requestKey "stable" "cell"] do
    Lean.throwError m!"explicitly keyed virtual notebook changed across checkouts: {Lean.toJson keyed}"

run_cmd do
  let env ← Lean.getEnv
  let options ← Lean.getOptions
  for (body, expected) in #[
      ("", "lspRef requires exactly one"),
      ("`first` and `second`", "lspRef requires exactly one"),
      ("`first\nsecond`", "lspRef requires a nonempty single-line"),
      ("step\n", "lspRef requires a nonempty single-line"),
      ("`  `", "lspRef requires a nonempty single-line"),
      ("**bold**", "lspRef expects inline code or plain text"),
      ("escaped\\]text", "lspRef text must match its authored source exactly")] do
    let source := "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta\n" ++
      "#docs (Genre.Manual) badReference \"Invalid reference\" :=\n:::::::\n" ++
      "{lspRef (context := \"demo\")}[" ++ body ++ "]\n:::::::\n"
    let (_, messages) ← Lean.Elab.process source env options
    unless ← messages.toList.anyM (fun message => do
        return message.severity == .error && (← message.data.toString).contains expected) do
      Lean.throwError m!"expected {expected} for {repr body}"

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

#docs (Genre.Manual) referenceOrigins "Exact reference origins" :=
:::::::
😀 {lspRef (context := "isabelle")}[`\<forall> "β"`].
😀 {lspRef "fact" (context := "isabelle")}[`HOL.if_True`].
😀 {lspRef "plain" (context := "isabelle")}[λstep].
😀 {lspRef (context := "isabelle")}[`` β`tail ``].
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
      ("tests/VersoRosettaTests.lean", referenceOrigins.toPart),
      ("examples/RosettaWorkflow.lean", RosettaWorkflow.document)] do
    let dirs := #[sourceRoot / "tests", sourceRoot / "examples"]
    let resolveSource ← IO.ofExcept (← (resolveModuleSources dirs part).run)
    let requests ← IO.ofExcept <| collect resolveSource part
    check (!requests.isEmpty) "compiled Manual should contain requests"
    for request in requests do
      checkOrigins (sourceRoot / relative) request
  IO.println s!"Checked compiled origins under {System.Uri.pathToUri sourceRoot}"

private def referenceOriginChecks (root : System.FilePath) : IO Unit := do
  let part := referenceOrigins.toPart
  let resolveSource ← WorkflowSupport.sourceResolver #[root / "tests"] part
  let requests ← IO.ofExcept (collect resolveSource part)
  check (requests.map (·.text) == #["\\<forall> \"β\"", "HOL.if_True", "λstep", "β`tail"])
    "reference body lost escapes, quotes, Unicode, or a literal backtick"
  for request in requests do
    checkOrigins (root / "tests/VersoRosettaTests.lean") request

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

private def hoverRenderingChecks : IO Unit := do
  let extent : Lsp.Range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩
  let target : DefinitionTarget := {
    uri := "file:///workspace/target.cpp", range := extent, selectionRange := extent }
  let query : QuerySnapshot := {
    range := extent, hover := .ok none, definitions := .ok #[target], localTargets := #["body"] }
  let request : Request := {
    key := "ref", context := "demo", kind := .reference, text := "foo", origins := #[⟨"file:///book", 0, 0⟩] }
  let snapshot (query : QuerySnapshot) : RequestSnapshot := {
    request, languageId := "cpp", tokens := .ok #[], diagnostics := #[], queries := #[query] }
  let source (query : QuerySnapshot) : SourceSnapshot := {
    uri := "file:///workspace/source.cpp", range := extent, text := request.text, languageId := "cpp"
    tokens := .ok #[], diagnostics := #[], queries := #[{ query with localTargets := #[] }] }
  let render (action : Code.HighlightHtmlM Genre.Manual Html) : String × String :=
    let (html, state) := (action.run {
      linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
    (html.render, (state.dedup.get? 0).map Html.render |>.getD "")
  let code (query : QuerySnapshot) := render (codeHtml request.text (some (snapshot query)))
  let reference (query : QuerySnapshot) := render (referenceHtml request.text (some (snapshot query)))
  let markdown := "```cpp\n<script>alert(1)</script>&\n```\n\n---\n\n" ++
    "Docs for `foo` and <script>alert(1)</script>&.\n\n***\n\nUnmatched ` tick."
  let markdownQuery := { query with hover := .ok (some ⟨"markdown", markdown⟩) }
  let (html, tooltip) := code markdownQuery
  check (html.contains "data-verso-hover") "the rendered Markdown hover is unreachable"
  for expected in #[
      "<div class=\"lsp-hover\">",
      "<pre><code>&lt;script&gt;alert(1)&lt;/script&gt;&amp;</code></pre>",
      "<hr/>", "<p>Docs for <code>foo</code>",
      "Docs for <code>foo</code> and &lt;script&gt;alert(1)&lt;/script&gt;&amp;.",
      "Unmatched ` tick."] do
    check (tooltip.contains expected) s!"Markdown hover lost {expected}: {tooltip}"
  check (!tooltip.contains "<script>" && !tooltip.contains "Definition found" &&
      !(reference markdownQuery).2.contains "Definition found")
    "Markdown hover emitted unescaped HTML or an unnecessary definition footer"
  let inlineTriple := (code { query with hover := .ok (some ⟨"markdown", "```foo```"⟩) }).2
  check (inlineTriple.contains "<code>foo</code>" && !inlineTriple.contains "<pre>")
    s!"one-line triple-backtick code span lost content: {inlineTriple}"
  let fourTicks := "````markdown\n```rust\n<script>1</script>\n```\n````\n\ntrailing prose with ``a ` b``"
  let nestedTooltip := (code { query with hover := .ok (some ⟨"markdown", fourTicks⟩) }).2
  for expected in #[
      "<pre><code>```rust\n&lt;script&gt;1&lt;/script&gt;\n```</code></pre>",
      "<p>trailing prose with <code>a ` b</code></p>"] do
    check (nestedTooltip.contains expected) s!"four-backtick Markdown fence lost {expected}: {nestedTooltip}"
  check (!nestedTooltip.contains "<script>") "four-backtick Markdown fence emitted unescaped HTML"
  let indentedFence := "```text\n    ```\n```\n\ntrailing paragraph"
  let indentedTooltip := (code { query with hover := .ok (some ⟨"markdown", indentedFence⟩) }).2
  for expected in #[
      "<pre><code>    ```</code></pre>",
      "<p>trailing paragraph</p>"] do
    check (indentedTooltip.contains expected) s!"indented backtick line broke fenced hover ({expected}): {indentedTooltip}"
  let tabRule := (code { query with hover := .ok (some ⟨"markdown", "\t---"⟩) }).2
  check (tabRule.contains "<pre><code>---</code></pre>" && !tabRule.contains "<hr")
    s!"leading tab turned literal dashes into a horizontal rule: {tabRule}"
  let richMarkdown := "# Heading\n\n- *em* **strong** ~~del~~ &amp;\n- [click](javascript:alert(1)) ![alt](https://evil.invalid/x.png)\n\n3. third\n\n> quoted\n\n~~~rust\nfn f()\n~~~"
  let richTooltip := (code { query with hover := .ok (some ⟨"markdown", richMarkdown⟩) }).2
  for expected in #[
      "<p><strong>Heading</strong></p>",
      "<ul>",
      "<em>em</em> <strong>strong</strong> <del>del</del> &amp;",
      "<li>click alt</li>",
      "<ol start=\"3\"><li>third</li></ol>",
      "<blockquote><p>quoted</p></blockquote>",
      "<pre><code>fn f()</code></pre>"] do
    check (richTooltip.contains expected) s!"CommonMark hover lost {expected}: {richTooltip}"
  for forbidden in #["<h1", "<a ", "<img", "javascript:", "evil.invalid", "&amp;amp;"] do
    check (!richTooltip.contains forbidden) s!"CommonMark hover emitted forbidden markup {forbidden}: {richTooltip}"
  let headerOnlyTable := (code { query with hover := .ok (some ⟨"markdown", "| Col |\n| --- |\n"⟩) }).2
  check (headerOnlyTable.contains "<p>| Col |" && !headerOnlyTable.contains "<table")
    s!"header-only Markdown table did not render safely as text: {headerOnlyTable}"
  let nulHover := "```text\na\x00b\n```\n\ninline `c\x00d` and e\x00f"
  let nulTooltip := (code { query with hover := .ok (some ⟨"markdown", nulHover⟩) }).2
  for expected in #[
      "<pre><code>a\uFFFDb</code></pre>",
      "inline <code>c\uFFFDd</code> and e\uFFFDf"] do
    check (nulTooltip.contains expected) s!"NUL hover did not replace U+0000 with U+FFFD ({expected}): {nulTooltip}"
  for definitions in #[.ok #[target], .ok #[], .unsupported] do
    let query := { query with definitions }
    let (html, tooltip) := code query
    let (standalone, _) := render (snapshotHtml (source query))
    check (!html.contains "data-verso-hover" && tooltip.isEmpty && !standalone.contains "data-verso-hover")
      "code with no useful evidence rendered an empty hover"
  for (definitions, expected, showInCode) in #[
      (.ok #[target], "Definition found", false),
      (.ok #[], "Unresolved reference", false),
      (.unsupported, "Definition lookup unsupported", false),
      (.failed "offline", "Definition lookup failed: offline", true),
      (.ok #[target, { target with uri := "file:///other" }], "Multiple definition targets: 2", true)] do
    let query := { query with definitions }
    check ((reference query).2.contains expected && ((code query).2.contains expected) == showInCode)
      s!"incorrect hover footer for {expected}"
  let external (definition : DefinitionTarget) := if definition.uri == target.uri then some "/external" else none
  let localLink := fun key => if key == "body" then some "#body" else none
  let snapshot := some (snapshot query)
  for fallback in #[sourceHtml request.text snapshot (externalLink := external),
      referenceHtml request.text snapshot (externalLink := external),
      snapshotHtml (source query) (externalLink := external)] do
    check ((render fallback).1.contains "href=\"/external\"") "missing external definition link"
  for linked in #[sourceHtml request.text snapshot localLink external,
      referenceHtml request.text snapshot (localLink := localLink) (externalLink := external)] do
    let (html, _) := render linked
    check (html.contains "href=\"#body\"" && !html.contains "/external")
      "external definition link replaced the resolved local link"

def run : IO Unit := IO.FS.withTempDir fun output => do
  let sourceRoot ← IO.FS.realPath "."
  validationChecks
  referenceOriginChecks sourceRoot
  snapshotHtmlChecks
  hoverRenderingChecks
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
  let resolveSource ← WorkflowSupport.sourceResolver #["examples"] original
  let requests ← IO.ofExcept <| collect resolveSource original
  check (requests.size == 4) "repeated inclusions were not collected"
  let bundle ← WorkflowSupport.loadBundle saved
  check (bundle.requests.size == 2) "identical requests did not share analysis"
  check (bundle.contexts[0]?.any fun context => context.completion.getObjValD "kind" == toJson "full")
    "analysis did not save the mock's diagnostic report"
  check (bundle.requests.all fun snapshot => !snapshot.queries.isEmpty) "analysis did not collect queries"
  check (bundle.requests.all fun snapshot => match snapshot.tokens with
    | .ok spans => !spans.isEmpty | _ => false) "analysis did not produce semantic coloring"
  check (bundle.requests.all fun snapshot => snapshot.queries.all fun query => match query.hover with
    | .ok (some hover) => !hover.text.isEmpty | _ => false) "analysis did not produce successful hovers"
  -- Untrusted hover text must remain text even after saved-data replay.
  let hover : Hover := {
    format := "markdown"
    text := "```text\n<script>alert('hover')</script>&\n```\n\n<script>alert('hover')</script>&" }
  let bundle := { bundle with requests := bundle.requests.map fun snapshot =>
    { snapshot with queries := snapshot.queries.map fun query =>
      { query with hover := .ok (some hover) } } }
  let escaped := output / "escaped.json"
  WorkflowSupport.saveBundle escaped bundle
  let replay ← WorkflowSupport.loadBundle escaped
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
  -- Verify externalLink wired through Manual.enrich (with local links taking precedence).
  let externalTarget : DefinitionTarget := {
    uri := "file:///external/Lib.thy", range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩, selectionRange := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩ }
  let localTarget : DefinitionTarget := {
    uri := "file:///workspace/Local.thy", range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩, selectionRange := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩ }
  let docRequests ← IO.ofExcept (collect resolveUnicode document.toPart)
  let #[docCode, docRef] := docRequests | throw (IO.userError "expected code and reference in document")
  let externalBundle : Bundle := {
    contexts := #[{
      key := "demo", languageId := "mock", diagnosticCoverage := "fixture"
      completion := .null, generatedDiagnostics := #[] }]
    requests := #[
      { request := docCode, languageId := "mock", tokens := .ok #[], diagnostics := #[]
        queries := #[{
          range := ⟨⟨0, 0⟩, ⟨0, 7⟩⟩, hover := .ok none
          definitions := .ok #[externalTarget], localTargets := #[] }] },
      { request := docRef, languageId := "mock", tokens := .ok #[], diagnostics := #[]
        queries := #[{
          range := ⟨⟨0, 0⟩, ⟨0, 7⟩⟩, hover := .ok none
          definitions := .ok #[localTarget], localTargets := #[docCode.key] }] }] }
  let resolveExternal (target : DefinitionTarget) : Option String :=
    if target.uri == externalTarget.uri then some "https://docs.example/Lib#def"
    else if target.uri == localTarget.uri then some "https://docs.example/Local#shadowed"
    else none
  let externalPart ← IO.ofExcept <|
    enrich resolveUnicode externalBundle document.toPart (externalLink := resolveExternal)
  let externalOut := output / "external"
  let code ← manualMain externalPart (options := []) (config := {
    destination := externalOut, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "external-link Manual HTML generation failed"
  let externalHtml ← IO.FS.readFile (externalOut / "html-single/index.html")
  check (externalHtml.contains "href=\"https://docs.example/Lib#def\"")
    "Manual.enrich did not render resolved externalLink URL"
  check (!externalHtml.contains "https://docs.example/Local#shadowed")
    "Manual.enrich let externalLink override a resolved local target"
  let strippedPart ← IO.ofExcept <| enrich resolveUnicode externalBundle externalPart
  let strippedOut := output / "external-stripped"
  let code ← manualMain strippedPart (options := []) (config := {
    destination := strippedOut, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "re-enriched Manual HTML generation failed"
  let strippedHtml ← IO.FS.readFile (strippedOut / "html-single/index.html")
  check (!strippedHtml.contains "https://docs.example/Lib#def")
    "re-enriching without externalLink kept stale external URLs"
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
