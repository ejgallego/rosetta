/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import TestSupport

open Lean Rosetta Verso Verso.Doc Verso.Genre.Manual VersoRosetta
open TestSupport (check)

namespace VersoRosettaTestSuite.RenderSanitize

private def snapshotHtmlChecks : IO Unit := do
  let extent : Lsp.Range := ⟨⟨1, 0⟩, ⟨1, 3⟩⟩
  let snapshot : SourceSnapshot := {
    uri := "file:///workspace/sample.cpp", range := ⟨⟨8, 2⟩, ⟨9, 3⟩⟩, text := "😀\nfoo", languageId := "cpp"
    tokens := .ok #[{ range := extent, tokenType := "function", modifiers := #[] }]
    diagnostics := #[{ range := extent, message := "sample warning in /home/alice/proj/sample.cpp:10", severity? := some .error }]
    queries := #[{ range := extent, hover := .ok (some ⟨"plaintext", "type <info> at /home/alice/proj/sample.cpp:10"⟩), definitions := .ok #[] }] }
  IO.ofExcept snapshot.validate
  let (html, state) := ((snapshotHtml (g := Genre.Manual) snapshot #[("id", "sample")]).run {
    linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
  let rendered := html.render
  for expected in #["id=\"sample\"", "class=\"lsp-panel\"", "lsp-function lsp-error",
      "data-verso-hover=\"0\"", "sample warning in sample.cpp:10 (line 10)"] do
    check ((rendered.splitOn expected).length > 1) s!"snapshot panel lost {expected}: {rendered}"
  check (!rendered.contains "/home/alice/") s!"snapshotHtml leaked host path: {rendered}"
  let hoverRendered := (state.dedup.get? 0).map Html.render |>.getD ""
  check (hoverRendered.contains "type &lt;info&gt; at sample.cpp:10" && !hoverRendered.contains "/home/alice/")
    s!"snapshot hover did not escape and sanitize host path: {hoverRendered}"
  let failedSnapshot : SourceSnapshot := {
    snapshot with
    tokens := .failed "token error in /home/alice/proj/sample.cpp:2"
    queries := #[{
      range := extent
      hover := .failed "hover error in file:///home/alice/proj/sample.cpp"
      definitions := .failed "def error in C:\\Users\\alice\\sample.cpp:4" }] }
  let (failedHtml, failedState) := ((snapshotHtml (g := Genre.Manual) failedSnapshot).run {
    linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
  let failedRendered := failedHtml.render
  let failedHover := (failedState.dedup.get? 0).map Html.render |>.getD ""
  check (failedRendered.contains "Highlighting failed: token error in sample.cpp:2" &&
      !failedRendered.contains "/home/alice/")
    s!"snapshotHtml did not sanitize token failure: {failedRendered}"
  check (failedHover.contains "Hover unavailable: hover error in sample.cpp" &&
      failedHover.contains "Definition lookup failed: def error in sample.cpp:4" &&
      !failedHover.contains "/home/alice/" && !failedHover.contains "Users\\alice")
    s!"snapshotHtml did not sanitize hover/definition failures: {failedHover}"

private def hoverRenderingChecks : IO Unit := do
  let extent : Lsp.Range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩
  let target : DefinitionTarget := {
    uri := "file:///workspace/target.cpp", range := extent, selectionRange := extent }
  let query : QuerySnapshot := {
    range := extent, hover := .ok none, definitions := .ok #[target], localTargets := #["body"] }
  let request : Request := {
    key := "ref", context := "demo", kind := .reference, text := "foo", origins := #[⟨"file:///book", 0, 0⟩] }
  let snapshot (query : QuerySnapshot) : RequestSnapshot := {
    key := request.key, context := request.context, kind := request.kind, text := request.text
    languageId := "cpp", tokens := .ok #[], diagnostics := #[], queries := #[query] }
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
      "<em>em</em> <strong>strong</strong> ~~del~~ &amp;",
      "<li>click alt</li>",
      "<ol start=\"3\"><li>third</li></ol>",
      "<blockquote><p>quoted</p></blockquote>",
      "<pre><code>fn f()</code></pre>"] do
    check (richTooltip.contains expected) s!"CommonMark hover lost {expected}: {richTooltip}"
  for forbidden in #["<h1", "<a ", "<img", "javascript:", "evil.invalid", "&amp;amp;"] do
    check (!richTooltip.contains forbidden) s!"CommonMark hover emitted forbidden markup {forbidden}: {richTooltip}"
  -- Native CommonMark resolves reference definitions and returns literal HTML nodes.
  let refs := "[**label**][id] ![alt][id] &amp; `&amp;`\\*\n\n[id]: https://hidden.invalid/doc\n\n<script>alert(1)</script>"
  let refHtml := (code { query with hover := .ok (some ⟨"markdown", refs⟩) }).2
  check (refHtml.contains "<strong>label</strong> alt &amp; <code>&amp;amp;</code>*" &&
      refHtml.contains "&lt;script&gt;" && !refHtml.contains "<script>" &&
      !refHtml.contains "hidden.invalid" && !refHtml.contains "<img" && !refHtml.contains "<a ")
    s!"unexpected native CommonMark rendering: {refHtml}"
  check ((Internal.sanitizeHoverMarkdown? refs).any fun popup =>
      popup.contains "label alt" && !popup.contains "hidden.invalid" &&
      popup.contains "```text\n<script>alert(1)</script>\n```")
    "editor lost the reference label, retained its destination or emitted raw HTML"
  let headerOnlyTable := (code { query with hover := .ok (some ⟨"markdown", "| Col |\n| --- |\n"⟩) }).2
  check (headerOnlyTable.contains "<p>| Col |" && !headerOnlyTable.contains "<table")
    s!"header-only Markdown table did not render safely as text: {headerOnlyTable}"
  let nulHover := "```text\na\x00b\n```\n\ninline `c\x00d` and e\x00f"
  let nulTooltip := (code { query with hover := .ok (some ⟨"markdown", nulHover⟩) }).2
  for expected in #[
      "<pre><code>a\uFFFDb</code></pre>",
      "inline <code>c\uFFFDd</code> and e\uFFFDf"] do
    check (nulTooltip.contains expected) s!"NUL hover did not replace U+0000 with U+FFFD ({expected}): {nulTooltip}"
  -- Markdown hovers sanitize host paths in text, formatting, links, entities, and code leaves.
  let pathMarkdown :=
    "bold **/home/ana/project/F.lean**, italic */home/ana/G.lean*, under __/home/ana/H.lean__\n\n" ++
    "link [See https://docs.example/api](/home/ana/Secret.lean), entity &#x2f;home&#x2f;ana&#x2f;Ent.lean\n\n" ++
    "tight foo**file:///home/ana/Tight.lean** bar`/home/ana/Tight2.lean`, " ++
    "punct See `/home/ana/Punct.lean`.\n\n" ++
    "inline `in /home/ana/.cache/pkg~v2/src/Book.lean:7` and packages/__tests__/fixtures/example.rs\n\n" ++
    "split /home[/alice](https://docs.example)/Book.lean:12, /home/**alice**/Other.lean:9, and /home/alice/**Keep.lean**:12\n\n" ++
    "encoded file:///home%2Falice%2FBook.lean\n\n" ++
    "```text\nat /home/ana/proj/Code.rs:9:2\n```"
  let pathTooltip := (code { query with hover := .ok (some ⟨"markdown", pathMarkdown⟩) }).2
  for expected in #[
      "bold F.lean, italic G.lean, under H.lean",
      "link See https://docs.example/api, entity Ent.lean",
      "tight fooTight.lean barTight2.lean, punct See Punct.lean.",
      "inline in Book.lean:7 and packages/tests/fixtures/example.rs",
      "<p>split Book.lean:12, Other.lean:9, and Keep.lean:12</p>",
      "<p>encoded Book.lean</p>",
      "<pre><code>at Code.rs:9:2</code></pre>"] do
    check (pathTooltip.contains expected) s!"Markdown hover sanitization lost {expected}: {pathTooltip}"
  check (!pathTooltip.contains "/home/ana/" && !pathTooltip.contains "/home/alice/" &&
      !pathTooltip.contains "home%2Falice" && !pathTooltip.contains "Secret.lean")
    s!"Markdown hover leaked host path: {pathTooltip}"
  -- Image-only / empty-link Markdown hovers produce no empty hover box.
  let emptyImgHover := (code { query with hover := .ok (some ⟨"markdown", "![](https://evil.invalid/x.png)"⟩) })
  check (!emptyImgHover.1.contains "data-verso-hover" && emptyImgHover.2.isEmpty)
    s!"image-only hover emitted empty hover box: {emptyImgHover}"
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

private def sanitizationChecks : IO Unit := do
  for (input, expected) in #[
      ("at file:///home/alice/proj/Foo.thy:1149:3.", "at Foo.thy:1149:3."),
      ("see FILE:///C:/Users/alice/my%20file.rs#L10 and file:///home/alice/Outer.lean#L1:12:4",
       "see my file.rs and Outer.lean:12:4"),
      ("encoded file:///home%2Falice%2FBook.lean:7", "encoded Book.lean:7"),
      ("noncanonical file:%2Fhome%2Falice%2FF.lean and file:%5Chome%5Calice%5CG.lean",
       "noncanonical F.lean and G.lean"),
      ("star-dir /home/alice/one*secret/F.lean and file:///home/alice/one*secret/G.lean",
       "star-dir F.lean and G.lean"),
      ("glob packages/**/fixtures/example.rs and **/fixtures/example.rs and */fixtures/example.rs and **/fixtures/* and **/fixtures/** and **/fixtures/foo*",
       "glob packages/**/fixtures/example.rs and **/fixtures/example.rs and */fixtures/example.rs and **/fixtures/* and **/fixtures/** and **/fixtures/foo*"),
      ("dir file:///tmp/dir/", "dir <path>"),
      ("keep home-relative Open ~/src/F.lean", "keep home-relative Open ~/src/F.lean"),
      ("in /home/alice/proj/Foo.thy:12:4 and /Users/bob/src/lib.rs", "in Foo.thy:12:4 and lib.rs"),
      ("error in \"/home/alice/my project/Foo.thy\":42.", "error in \"Foo.thy\":42."),
      ("from `/Users/bob/my dir/bar.rs:7`", "from `bar.rs:7`"),
      ("curly “/home/ana/my dir/F.lean” and ‘/home/ana/G.lean’ and «/home/ana/H.lean»",
       "curly “F.lean” and ‘G.lean’ and «H.lean»"),
      ("tilde-dir /home/ana/.cache/pkg~v2/src/Book.lean",
       "tilde-dir Book.lean"),
      ("relative packages/__tests__/fixtures/example.rs",
       "relative packages/__tests__/fixtures/example.rs"),
      ("hash \"/tmp/α#β.lean:12:4\" and url https://docs.example/~alice/api?next=/a/b#ref",
       "hash \"α#β.lean:12:4\" and url https://docs.example/~alice/api?next=/a/b#ref"),
      ("semi https://docs.example/api;version=1?next=/a/b#ref; /home/ana/F.lean",
       "semi https://docs.example/api;version=1?next=/a/b#ref; F.lean"),
      ("ipv6 https://[::1]/docs?next=/a/b#ref and comma https://docs.example/api?fields=x,y&next=/a/b#ref, /home/ana/G.lean",
       "ipv6 https://[::1]/docs?next=/a/b#ref and comma https://docs.example/api?fields=x,y&next=/a/b#ref, G.lean"),
      ("win C:\\Users\\alice\\proj\\foo.rs:10 and D:/work/bar.c", "win foo.rs:10 and bar.c"),
      ("unc \\\\fileserver\\share\\dir\\foo.rs, //buildserver/teamshare/private/Project.thy:8, and //buildserver/teamshare",
       "unc foo.rs, Project.thy:8, and teamshare"),
      ("keep \\<forall> \\\\<open> https://example.com/a/b/c src/lib.rs a / b // note //nospace /* x */ </p> 😀😀",
       "keep \\<forall> \\\\<open> https://example.com/a/b/c src/lib.rs a / b // note //nospace /* x */ </p> 😀😀")] do
    let actual := sanitizeDiagnosticText input
    check (actual == expected) s!"sanitizeDiagnosticText mismatch:\n  input:    {repr input}\n  expected: {repr expected}\n  actual:   {repr actual}"
  -- Repeated unclosed curly quotes on one line must run in linear time.
  let manyUnclosed := String.join (List.replicate 4000 "“/home/a/b.rs ")
  let cleanedUnclosed := sanitizeDiagnosticText manyUnclosed
  check (cleanedUnclosed == String.join (List.replicate 4000 "“b.rs "))
    "sanitizeDiagnosticText failed on repeated unclosed curly-quoted paths"
  -- Repeated delimiter-only and delimiter-prefix link labels must sanitize in linear time.
  let manyStarLabels := String.join (List.replicate 4000 "[\\*](x)")
  let starDoc := Internal.sanitizeHoverMarkdown? manyStarLabels
  check (starDoc == some (String.join (List.replicate 4000 "\\*")))
    "sanitizeHoverMarkdown? failed on repeated escaped-star link labels"
  let manyStarPathLabels := String.join (List.replicate 4000 "[\\*/a](x)")
  let starPathDoc := Internal.sanitizeHoverMarkdown? manyStarPathLabels
  check (starPathDoc == some (String.join (List.replicate 4000 "\\*/a")))
    "sanitizeHoverMarkdown? failed on repeated escaped-star-path link labels"
  let extent : Lsp.Range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩
  let source : SourceSnapshot := {
    uri := "file:///home/alice/proj/sample.rs", range := extent, text := "foo", languageId := "rust"
    tokens := .failed "failed at /home/alice/proj/sample.rs:1"
    diagnostics := #[{ range := extent, message := "error in /home/alice/proj/sample.rs:1:2" }]
    queries := #[{
      range := extent
      hover := .ok (some ⟨"markdown", "defined in `/home/alice/proj/sample.rs:1`"⟩)
      definitions := .failed "lookup failed in file:///home/alice/proj/sample.rs" }]
    holes := .ok #[{
      kind := .stub, range := extent, label := "todo!"
      detail := "stub at /home/alice/proj/sample.rs:1" }] }
  check (sourceContentHash "a\r\nb\n" == Rosetta.contentHash "a\nb\n")
    "sourceContentHash diverged from Rosetta.contentHash"
  let cleaned := sanitizeSourceSnapshot source
  check (cleaned.uri == source.uri) "sanitizeSourceSnapshot should preserve structured URI"
  check (cleaned.tokens matches .failed "failed at sample.rs:1") "sanitizeSourceSnapshot missed token failure"
  check (cleaned.diagnostics[0]?.any (·.message == "error in sample.rs:1:2")) "sanitizeSourceSnapshot missed diagnostic"
  check (match cleaned.holes with
    | .ok #[h] => h.kind == .stub && h.label == "todo!" && h.detail == "stub at sample.rs:1"
    | _ => false) "sanitizeSourceSnapshot missed observed hole detail"
  check (cleaned.queries[0]?.any fun q => match q.hover, q.definitions with
    | .ok (some h), .failed defErr => h.format == "plaintext" && h.text == "defined in sample.rs:1" && defErr == "lookup failed in sample.rs"
    | _, _ => false) "sanitizeSourceSnapshot missed query hover or definition error"
  let req : Request := {
    key := "k", context := "demo", kind := .code, text := "foo"
    origins := #[⟨"file:///home/alice/proj/Book.lean", 0, 0⟩] }
  let defTarget : DefinitionTarget := {
    uri := "file:///home/alice/proj/def.rs", range := extent, selectionRange := extent }
  let relatedLoc : Lsp.Location := { uri := "file:///home/alice/B.lean", range := extent }
  let rawBundle : Bundle := {
    contexts := #[{
      key := "demo", languageId := "rust", diagnosticCoverage := "full from /home/alice/proj/Cargo.toml", completion := .null
      generatedDiagnostics := #[{
        range := extent, message := "ctx at /home/alice/proj/env.rs:5"
        relatedInformation? := some #[{ location := relatedLoc, message := "related ctx /home/alice/C.lean:2" }] }] }]
    requests := #[{
      key := req.key, context := req.context, kind := req.kind, text := req.text
      languageId := "rust"
      tokens := .failed "tok at /home/alice/proj/sample.rs:1"
      diagnostics := #[{
        range := extent, message := "diag at /home/alice/proj/sample.rs:2"
        relatedInformation? := some #[{ location := relatedLoc, message := "see /home/alice/B.lean:7" }] }]
      queries := #[{
        range := extent
        hover := .ok (some ⟨"markdown",
          "Opened **/home/alice/Book.lean**, __/home/alice/Under.lean__, */home/alice/Book~v2.lean*, file:///home%2Falice%2FEnc.lean, packages/__tests__/fixtures/example.rs, and [See docs](/home/alice/Secret.lean)\n\n/home[/alice](https://docs.example)/Split.lean:12"⟩)
        definitions := .ok #[defTarget] }] }]
    excerpts := #[{
      key := "ex-sample", context := "demo", target := .file "sample.rs" (some extent)
      snapshot := source }] }
  let cleanBundle := sanitizeBundle rawBundle
  let serialized ← IO.ofExcept cleanBundle.toJsonString
  check (!serialized.contains "origins" && !serialized.contains "file:///home/alice/proj/Book.lean")
    "saved bundle rev 3 should not embed authored origins"
  check (serialized.contains "Split.lean:12" && serialized.contains "Enc.lean" &&
      !serialized.contains "home%2Falice" && !serialized.contains "docs.example" &&
      !serialized.contains "Secret.lean")
    s!"display copy leaked a link destination or lost a location: {serialized}"
  let renderTip (snap? : Option RequestSnapshot) : String :=
    let (_, st) := ((codeHtml (g := Genre.Manual) "foo" snap?).run {
      linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
    (st.dedup.get? 0).map Html.render |>.getD ""
  let parsed ← IO.ofExcept (Bundle.parseJson serialized)
  let tip := renderTip parsed.requests[0]?
  check (tip.contains "Split.lean:12" && tip.contains "Book~v2.lean" &&
      !tip.contains "docs.example" && !tip.contains "/home")
    s!"unexpected display copy after JSON replay: {tip}"
  -- Faithful replay belongs to the original bundle. Display copies deliberately
  -- contain only visible text, even for paragraphs that need no shortening.
  let rich : Bundle := { rawBundle with requests := rawBundle.requests.map fun snap =>
    { snap with queries := #[{
        range := extent, definitions := .ok #[]
        hover := .ok (some ⟨"markdown", "**See** [docs](https://docs.example) and `Nat.add`"⟩) }] } }
  let replay ← IO.ofExcept (rich.toJsonString >>= Bundle.parseJson)
  let html := renderTip replay.requests[0]?
  check (html == renderTip rich.requests[0]? && html.contains "<strong>See</strong>" &&
      html.contains "<code>Nat.add</code>" && !html.contains "docs.example")
    s!"original bundle lost rich hover on replay: {html}"
  let display := sanitizeBundle rich
  check (display.requests[0]?.any fun snap => snap.queries[0]?.any fun q =>
      q.hover matches .ok (some ⟨"plaintext", "See docs and Nat.add"⟩))
    "display copies must not encode Markdown"
  check ((← IO.ofExcept (sanitizeBundle display).toJsonString) == (← IO.ofExcept display.toJsonString))
    "display text changed on repeated sanitization"
  -- One scan of visible prose handles paths spanning multiple inline elements.
  for (md, expected) in #[
      ("**/home/alice**/Book.lean:12", "Book.lean:12"),
      ("[path](x)/home/alice/Book.lean", "pathBook.lean"),
      ("/home[/alice](x)/Split.lean:12", "Split.lean:12"),
      ("file:///home/alice/**Book%20Name.lean**:12", "Book Name.lean:12"),
      ("packages/__tests__/fixtures/example.rs and /home/**alice**/B.lean", "packages/tests/fixtures/example.rs and B.lean"),
      ("[https://docs.example/**v1**/api?next=/a/b](x) and /home/alice/B.lean", "https://docs.example/v1/api?next=/a/b and B.lean"),
      ("`path=/Users/Alice Smith/work/Book.lean:12`", "path=Book.lean:12"),
      ("`C:\\Program Files (x86)\\Vendor\\Book.lean:4`", "Book.lean:4"),
      ("`/Users/O'Neil/private/Book.lean:3`", "Book.lean:3"),
      ("`/Users/Smith, Alice/work/Book.lean:4`", "Book.lean:4"),
      ("`cp file:///tmp/one.rs?v=1 dst=/home/user/Book.lean`", "cp one.rs dst=Book.lean"),
      ("`foo(/home/u/one.rs, /home/v/two.rs)`", "foo(one.rs, two.rs)")] do
    let snap : RequestSnapshot := {
      key := "display", context := "demo", kind := .code, text := "foo", languageId := "lean"
      tokens := .ok #[], diagnostics := #[]
      queries := #[{ range := extent, hover := .ok (some ⟨"markdown", md⟩), definitions := .ok #[] }] }
    let actual := (sanitizeSnapshot snap).queries[0]?.bind (fun q =>
      match q.hover with | .ok h => h.map (·.text) | _ => none)
    let rendered := renderTip (some snap)
    check (actual == some expected && rendered.contains expected)
      s!"unexpected visible path in {md}: {repr actual}, {rendered}"
  -- Local live hover (`redactPaths := false`) preserves local filesystem paths while
  -- still stripping raw HTML and untrusted link/image destinations.
  let localMdHover : Rosetta.Hover := {
    format := "markdown"
    text := "Defined in `/home/alice/proj/Book.lean:12` and [open](javascript:alert(1)) <script>x</script>" }
  let localMdOut := Internal.hoverMarkdown? localMdHover (redactPaths := false)
  check (localMdOut.any fun s =>
      s.contains "/home/alice/proj/Book.lean:12" && s.contains "open" &&
      !s.contains "javascript:" && !s.contains "<script>")
    s!"local live Markdown hover did not preserve path or strip HTML/links: {repr localMdOut}"
  let localPlainHover : Rosetta.Hover := {
    format := "plaintext", text := "at /home/alice/proj/Book.lean:12" }
  let localPlainOut := Internal.hoverMarkdown? localPlainHover (redactPaths := false)
  check (localPlainOut.any (·.contains "/home/alice/proj/Book.lean:12"))
    s!"local live plaintext hover unexpectedly redacted local path: {repr localPlainOut}"
  -- Same hover with default `redactPaths := true` (exported/projected boundary) redacts the path.
  let exportMdOut := Internal.hoverMarkdown? localMdHover
  check (exportMdOut.any fun s =>
      s.contains "Book.lean:12" && !s.contains "/home/alice/" &&
      !s.contains "javascript:" && !s.contains "<script>")
    s!"export Markdown hover leaked path or HTML: {repr exportMdOut}"
  -- Large inputs exercise the scanner and block traversal.
  let manyEncodedUris := String.join (List.replicate 4000 "file:///home/alice/Book%20Name.lean ")
  check (sanitizeDiagnosticText manyEncodedUris == String.join (List.replicate 4000 "Book Name.lean "))
    "sanitizeDiagnosticText failed on repeated percent-encoded file: URIs"
  let manyLinkPaths := String.join (List.replicate 4000 "[/home/alice/Book.lean](x) ")
  check (Internal.sanitizeHoverMarkdown? manyLinkPaths == some (String.join (List.replicate 4000 "Book.lean ") |>.trimAsciiEnd.copy))
    "sanitizeHoverMarkdown? failed on repeated link-wrapped paths"
  let manyBlocks := String.intercalate "\n\n" (List.replicate 4000 "para")
  check (Internal.sanitizeHoverMarkdown? manyBlocks == some manyBlocks)
    "sanitizeHoverMarkdown? failed on many-block input"
  check (cleanBundle.excerpts[0]?.any fun ex =>
      ex.snapshot.uri == source.uri &&
      (ex.snapshot.tokens matches .failed "failed at sample.rs:1") &&
      ex.snapshot.diagnostics[0]?.any (·.message == "error in sample.rs:1:2") &&
      ex.snapshot.queries[0]?.any fun q => match q.hover with
        | .ok (some h) => h.format == "plaintext" && h.text == "defined in sample.rs:1"
        | _ => false)
    "sanitizeBundle did not sanitize bundle.excerpts"
  -- Path-sanitized file: URI / definition location formatters.
  for (uri, line0, expected) in #[
      ("file:///home/alice/work/Nat.thy", 0, some "Nat.thy:1"),
      ("file://localhost/home/alice/Foo.lean", 41, some "Foo.lean:42"),
      ("file:/a/b/Bar.lean", 9, some "Bar.lean:10"),
      ("file:///home/alice/My%20File.lean?v=1#L12", 4, some "My File.lean:5"),
      ("file:///home/alice/dir%2Fsub%5Cevil.lean", 0, some "evil.lean:1"),
      ("file:///home/alice/%C3%A9.lean", 2, some "é.lean:3"),
      ("file:///home/alice/é.lean", 2, some "é.lean:3"),
      ("file:///home/alice/100%25.lean", 0, some "100%.lean:1"),
      ("file:///C:/Users/alice/Foo.lean", 7, some "Foo.lean:8"),
      ("file:///C%3A/Users/alice/Foo.lean", 7, some "Foo.lean:8"),
      ("file:///C:%5CUsers%5Calice%5CHOL.thy", 0, some "HOL.thy:1"),
      ("file://server/share/Foo.thy", 11, some "Foo.thy:12"),
      ("file://例/Foo.lean", 0, some "Foo.lean:1"),
      ("file:///home/alice/dir/", 0, none),
      ("file:///home/alice/foo%2F", 0, none),
      ("file:///home/alice/dir%2F..", 0, none),
      ("file:///home/alice/.", 0, none),
      ("file:///C%3A", 0, none),
      ("file:///C:Foo.lean", 0, none),
      ("file:///home/alice/a:b.lean", 0, none),
      ("file://server", 0, none),
      ("file:///home/alice/%FF.lean", 0, none),
      ("file:///home/alice/bad%00.lean", 0, none),
      ("file:///home/alice/bad%0A.lean", 0, none),
      ("file:///home/alice/bad%C2%85.lean", 0, none),
      ("file:///home/alice/bad\u0085.lean", 0, none),
      ("file:///home/alice/bad\u009f.lean", 0, none),
      ("authored:///<input>", 0, none),
      ("untitled:Scratch.lean", 0, none),
      ("https://example.com/a/b.lean", 0, none),
      ("/home/alice/Lib.lean", 5, none),
      ("C:\\Users\\alice\\Foo.lean", 3, none),
      ("\\\\server\\share\\dir\\Foo.thy", 11, none),
      ("", 0, none)] do
    let actual := formatUriLocation? uri line0
    check (actual == expected)
      s!"formatUriLocation? mismatch for {repr uri}: expected {repr expected}, got {repr actual}"
  let docCommentTarget : DefinitionTarget := {
    uri := "file:///home/alice/proj/Nat.lean"
    range := ⟨⟨10, 0⟩, ⟨15, 5⟩⟩
    selectionRange := ⟨⟨12, 4⟩, ⟨12, 7⟩⟩ }
  check (formatDefinitionTarget? docCommentTarget == some "Nat.lean:13")
    "formatDefinitionTarget? did not use selectionRange.start.line"
  let localSnap : RequestSnapshot := {
    key := "ref-local", context := "demo", kind := .reference, text := "x", languageId := "lean4"
    tokens := .ok #[], diagnostics := #[]
    queries := #[{
      range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, hover := .ok none
      definitions := .ok #[{
        uri := "file:///tmp/scratch/_RosettaOverlay.lean"
        range := ⟨⟨20, 0⟩, ⟨20, 5⟩⟩, selectionRange := ⟨⟨20, 0⟩, ⟨20, 5⟩⟩ }]
      localTargets := #["defs"] }] }
  check (formatSnapshotDefinitionLocation? localSnap == none)
    "formatSnapshotDefinitionLocation? surfaced a synthetic scratch overlay path despite non-empty localTargets"
  let multiExtSnap : RequestSnapshot := {
    localSnap with
    queries := #[
      { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, hover := .ok none
        definitions := .ok #[
          docCommentTarget,
          { docCommentTarget with uri := "file:///home/bob/other/Nat.lean" },
          { uri := "file:///home/alice/proj/Int.lean", range := ⟨⟨3, 0⟩, ⟨3, 4⟩⟩, selectionRange := ⟨⟨3, 0⟩, ⟨3, 4⟩⟩ },
          { uri := "file:///home/alice/proj/List.lean", range := ⟨⟨9, 0⟩, ⟨9, 4⟩⟩, selectionRange := ⟨⟨9, 0⟩, ⟨9, 4⟩⟩ }]
        localTargets := #[] }] }
  check (formatSnapshotDefinitionLocation? multiExtSnap == some "Nat.lean:13 (+2 more)")
    s!"formatSnapshotDefinitionLocation? mismatch: {repr (formatSnapshotDefinitionLocation? multiExtSnap)}"
  check (cleanBundle.requests[0]?.any fun s =>
      s.matchesRequest req &&
      (s.tokens matches .failed "tok at sample.rs:1") &&
      s.diagnostics[0]?.any (fun d =>
        d.message == "diag at sample.rs:2" &&
        d.relatedInformation?.any fun infos =>
          infos.size == 1 && infos[0]!.location == relatedLoc && infos[0]!.message == "see B.lean:7") &&
      s.queries[0]?.any fun q =>
        (q.hover matches .ok (some ⟨"plaintext",
          "Opened Book.lean, Under.lean, Book~v2.lean, Enc.lean, packages/tests/fixtures/example.rs, and See docs\n\nSplit.lean:12"⟩)) &&
        match q.definitions with | .ok defs => defs == #[defTarget] | _ => false)
    "sanitizeBundle did not sanitize Markdown hover or relatedInformation while preserving request identity and structured locations"
  check (cleanBundle.contexts[0]?.any fun c =>
      c.diagnosticCoverage == "full from Cargo.toml" &&
      c.generatedDiagnostics[0]?.any fun d =>
        d.message == "ctx at env.rs:5" &&
        d.relatedInformation?.any fun infos =>
          infos.size == 1 && infos[0]!.location == relatedLoc && infos[0]!.message == "related ctx C.lean:2")
    "sanitizeBundle did not sanitize context diagnosticCoverage, generatedDiagnostics, or relatedInformation"
  check (!serialized.contains "/home/alice/Secret.lean" && !serialized.contains "see /home/alice/" &&
      !serialized.contains "Opened **/home/alice/" && serialized.contains "Opened Book.lean" &&
      serialized.contains "see B.lean:7")
    s!"serialized sanitizeBundle leaked host path or lost sanitized text: {serialized}"


def run : IO Unit := do
  sanitizationChecks
  snapshotHtmlChecks
  hoverRenderingChecks

end VersoRosettaTestSuite.RenderSanitize
