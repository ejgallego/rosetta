/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import RosettaProverProfiles
import RosettaWorkflow
import WorkflowSupport
import TestSupport
import VersoRosettaTestSuite

open Lean Rosetta Verso Verso.Doc Verso.Genre.Manual VersoRosetta
open TestSupport (check checkOrigins rejects)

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

#docs (Genre.Manual) nestedFences "Code blocks after list and blockquote prefixes" :=
:::::::
- ```lspCode "ul" (context := "demo")
  ul1
  ```

1. ```lspCode "ol" (context := "demo")
   ol1
   ```

> ```lspCode "bq" (context := "demo")
  bq1
  ```

>```lspCode "bq-tight" (context := "demo")
 bq2
 ```
:::::::

#docs (Genre.Manual) referenceOrigins "Exact reference origins" :=
:::::::
😀 {lspRef (context := "isabelle")}[`\<forall> "β"`].
😀 {lspRef "fact" (context := "isabelle")}[`HOL.if_True`].
😀 {lspRef "plain" (context := "isabelle")}[λstep].
😀 {lspRef (context := "isabelle")}[`` β`tail ``].
😀 {lspRef "bracketless" (context := "isabelle")}`step`.
:::::::

open TestSupport (check)

def checkCompiledOrigins (sourceRoot : System.FilePath) : IO Unit := do
  for (relative, part) in #[("tests/VersoRosettaTests.lean", document.toPart),
      ("tests/VersoRosettaTests.lean", unicodeDocument.toPart),
      ("tests/VersoRosettaTests.lean", nestedFences.toPart),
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
  check (requests.map (·.text) == #["\\<forall> \"β\"", "HOL.if_True", "λstep", "β`tail", "step"])
    "reference body lost escapes, quotes, Unicode, or a literal backtick"
  for request in requests do
    checkOrigins (root / "tests/VersoRosettaTests.lean") request
  let nestedResolver ← WorkflowSupport.sourceResolver #[root / "tests"] nestedFences.toPart
  let nestedRequests ← IO.ofExcept (collect nestedResolver nestedFences.toPart)
  check (nestedRequests.map (·.text) == #["ul1\n", "ol1\n", "bq1\n", "bq2\n"])
    "nested list/blockquote code blocks did not resolve and verify on disk"


def run : IO Unit := IO.FS.withTempDir fun output => do
  let sourceRoot ← IO.FS.realPath "."
  VersoRosettaTestSuite.Authoring.validationChecks document.toPart
  VersoRosettaTestSuite.RenderSanitize.run
  referenceOriginChecks sourceRoot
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
  for rev in #[1, 2] do
    check (!(enrich resolveSource { replay with formatRevision := rev } original).isOk)
      s!"accepted old bundle revision {rev}"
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
      key := unicode.key, context := unicode.context, kind := unicode.kind, text := unicode.text
      languageId := "mock", queries := #[]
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
  check (unicode.key == shifted.key && unicode.text == shifted.text &&
      unicode.origins[0]!.line != shifted.origins[0]!.line)
    "prose edit did not shift the origin of the same request"
  let shiftedManual := shiftedUnicodeDocument.toPart
  let conflicting := { shiftedManual with subParts := #[unicodeDocument.toPart] }
  check (rejects "conflicting request identity" (enrich resolveShifted shiftedReplay conflicting))
    "enrichment accepted two separately authored blocks with the same logical key"
  let repeated := { shiftedManual with subParts := #[shiftedManual] }
  let repeated ← IO.ofExcept (enrich resolveShifted shiftedReplay repeated)
  check ((← IO.ofExcept (collect resolveShifted repeated)) == #[shifted, shifted])
    "enrichment rejected repeated inclusion after relocating and shifting the authored block"
  let found ← IO.ofExcept (shiftedReplay.find shifted)
  let #[location] ← IO.ofExcept (shifted.authoredLocations found.diagnostics[0]!.range)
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
  let twoLineDiagSnapshot : RequestSnapshot := {
    key := "diag-origins", context := "demo", kind := .code, text := "alpha\nbeta"
    languageId := "mock", tokens := .ok #[], queries := #[]
    diagnostics := #[
      { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, message := "first diag" },
      { range := ⟨⟨1, 0⟩, ⟨1, 4⟩⟩, message := "second diag" }] }
  let validDiagHtml := (diagnosticsHtml twoLineDiagSnapshot
    #[⟨"file:///book", 9, 0⟩, ⟨"file:///book", 10, 0⟩]).render
  check ((validDiagHtml.splitOn "first diag (source line 10)").length > 1 &&
      (validDiagHtml.splitOn "second diag (source line 11)").length > 1)
    "diagnosticsHtml omitted source line labels for a valid origin map"
  for badOrigins in #[#[], #[⟨"file:///book", 9, 0⟩],
      #[⟨"file:///book", 9, 0⟩, ⟨"file:///book", 10, 0⟩, ⟨"file:///book", 11, 0⟩]] do
    let badHtml := (diagnosticsHtml twoLineDiagSnapshot badOrigins).render
    check ((badHtml.splitOn "(source line ").length == 1 &&
        (badHtml.splitOn "first diag").length > 1 && (badHtml.splitOn "second diag").length > 1)
      "diagnosticsHtml emitted source line labels for an incomplete or oversized origin map"
  -- Verify externalLink and host-path sanitization wired through Manual.enrich.
  let externalTarget : DefinitionTarget := {
    uri := "file:///home/alice/external/Lib.thy", range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩, selectionRange := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩ }
  let localTarget : DefinitionTarget := {
    uri := "file:///home/alice/workspace/Local.thy", range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩, selectionRange := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩ }
  let docRequests ← IO.ofExcept (collect resolveUnicode document.toPart)
  let #[docCode, docRef] := docRequests | throw (IO.userError "expected code and reference in document")
  let externalBundle : Bundle := {
    contexts := #[{
      key := "demo", languageId := "mock", diagnosticCoverage := "fixture at /home/alice/env/Profile.thy"
      completion := .null
      generatedDiagnostics := #[
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, message := "generated in /home/alice/env/Setup.thy:4" },
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity? := some .information, message := "SUPPRESSED CHECK INFO" },
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity? := some .hint, message := "SUPPRESSED CHECK HINT" }] }]
    requests := #[
      { key := docCode.key, context := docCode.context, kind := docCode.kind, text := docCode.text
        languageId := "mock", tokens := .ok #[]
        diagnostics := #[{ range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩, message := "code error at /home/alice/proj/Book.thy:9:2" }]
        queries := #[{
          range := ⟨⟨0, 0⟩, ⟨0, 7⟩⟩
          hover := .ok (some ⟨"markdown", "from **/home/alice/external/Lib.thy** and “/home/alice/external/Lib.thy:12”"⟩)
          definitions := .ok #[externalTarget], localTargets := #[] }] },
      { key := docRef.key, context := docRef.context, kind := docRef.kind, text := docRef.text
        languageId := "mock", tokens := .ok #[], diagnostics := #[]
        queries := #[{
          range := ⟨⟨0, 0⟩, ⟨0, 7⟩⟩
          hover := .failed "hover failed in file:///home/alice/workspace/Local.thy"
          definitions := .ok #[localTarget], localTargets := #[docCode.key] }] }] }
  let resolveExternal (target : DefinitionTarget) : Option String :=
    if target.uri == externalTarget.uri then some "https://docs.example/Lib#def"
    else if target.uri == localTarget.uri then some "https://docs.example/Local#shadowed"
    else none
  let externalPart ← IO.ofExcept <|
    enrich resolveUnicode externalBundle document.toPart (externalLink := resolveExternal)
  let externalOut := output / "external"
  let code ← manualMain externalPart (options := []) (config := {
    destination := externalOut, emitTeX := true, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "external-link Manual HTML and TeX generation failed"
  let externalHtml ← IO.FS.readFile (externalOut / "html-single/index.html")
  let externalDocs ← IO.FS.readFile (externalOut / "html-single/-verso-docs.json")
  let externalTex ← IO.FS.readFile (externalOut / "tex/main.tex")
  check (externalHtml.contains "href=\"https://docs.example/Lib#def\"")
    "Manual.enrich did not render resolved externalLink URL"
  check (!externalHtml.contains "https://docs.example/Local#shadowed")
    "Manual.enrich let externalLink override a resolved local target"
  check (externalHtml.contains "code error at Book.thy:9:2" &&
      externalHtml.contains "generated in Setup.thy:4" &&
      !externalHtml.contains "SUPPRESSED CHECK INFO" &&
      !externalHtml.contains "SUPPRESSED CHECK HINT" &&
      externalHtml.contains "fixture at Profile.thy")
    "Manual rendering did not sanitize diagnostic/context coverage or filter info/hint generated diagnostics"
  check (externalDocs.contains "<strong>Lib.thy</strong>" && externalDocs.contains "“Lib.thy:12”" &&
      externalDocs.contains "hover failed in Local.thy")
    "Manual rendering did not sanitize bold, curly-quoted, or feature-failure hover text"
  check (!externalHtml.contains "/home/alice/" && !externalDocs.contains "/home/alice/" &&
      !externalTex.contains "/home/alice/")
    "Manual rendering leaked host filesystem path into HTML, hover table, or TeX"
  check (externalTex.contains "code error at Book.thy:9:2" &&
      externalTex.contains "fixture at Profile.thy")
    "Manual TeX rendering did not emit sanitized diagnostic or coverage basenames"
  let strippedPart ← IO.ofExcept <| enrich resolveUnicode externalBundle externalPart
  let strippedOut := output / "external-stripped"
  let code ← manualMain strippedPart (options := []) (config := {
    destination := strippedOut, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "re-enriched Manual HTML generation failed"
  let strippedHtml ← IO.FS.readFile (strippedOut / "html-single/index.html")
  check (!strippedHtml.contains "https://docs.example/Lib#def")
    "re-enriching without externalLink kept stale external URLs"
  -- Per-context ordered request validation in Manual.enrich.
  let reorderedBundle : Bundle := { externalBundle with requests := externalBundle.requests.reverse }
  check (rejects "analysis request order or membership changed for context 'demo'"
      (enrich resolveUnicode reorderedBundle document.toPart))
    "enrich accepted reordered requests within the same context"
  let extraSnap : RequestSnapshot := {
    key := "extra-in-demo", context := "demo", kind := .code, text := "unused"
    languageId := "mock", tokens := .ok #[], diagnostics := #[], queries := #[] }
  let truncatedDocBundle : Bundle := { externalBundle with requests := #[extraSnap] ++ externalBundle.requests }
  check (rejects "analysis request order or membership changed for context 'demo'"
      (enrich resolveUnicode truncatedDocBundle document.toPart))
    "enrich accepted a bundle containing a dropped preceding request in the same context"
  let repeatedDoc : Part Verso.Genre.Manual := { document.toPart with subParts := #[document.toPart] }
  discard <| IO.ofExcept <| enrich resolveUnicode externalBundle repeatedDoc
  -- Error precedence: missing / changed request errors still fire before order mismatch.
  let [snap0, snap1] := externalBundle.requests.toList
    | throw (IO.userError "expected two snapshots in externalBundle")
  let missingBundle : Bundle := { externalBundle with requests := #[snap0] }
  check (rejects s!"missing analysis for {docRef.key}" (enrich resolveUnicode missingBundle document.toPart))
    "missing analysis did not fire before order check"
  let changedBundle : Bundle := {
    externalBundle with
    requests := #[snap1, { snap0 with text := "mutated" }] }
  check (rejects s!"analysis request changed: {docCode.key}" (enrich resolveUnicode changedBundle document.toPart))
    "changed request did not fire before order check"
  -- Package-aware AuthoredSource JSON validation, resolveModuleSourcesWith, and resolveModuleSources.
  let validPkgSrc : AuthoredSource := {
    module := `Book, contentHash := sourceContentHash "book body\n"
    packageId? := some "my-pkg" }
  check ((fromJson? (α := AuthoredSource) (toJson validPkgSrc)).toOption == some validPkgSrc)
    "AuthoredSource package metadata did not round-trip through JSON"
  for badJson in #[
      Json.mkObj [("module", toJson #["Book"]), ("contentHash", toJson validPkgSrc.contentHash),
        ("packageId", toJson "   ")],
      Json.mkObj [("module", toJson #["Book"]), ("contentHash", toJson validPkgSrc.contentHash),
        ("packageId", toJson "bad\x00pkg")]] do
    check (!(fromJson? (α := AuthoredSource) badJson).isOk)
      s!"AuthoredSource FromJson accepted invalid package metadata: {badJson.compress}"
  IO.FS.withTempDir fun pkgTmp => do
    let pkgADir := pkgTmp / "pkg-a/manual"
    let pkgBDir := pkgTmp / "pkg-b/manual"
    let outsideDir := pkgTmp / "outside"
    IO.FS.createDirAll pkgADir
    IO.FS.createDirAll pkgBDir
    IO.FS.createDirAll outsideDir
    let realContent := "-- real manual\n"
    let realFile := pkgADir / "Book.lean"
    let decoyFile := pkgBDir / "Book.lean"
    let outsideFile := outsideDir / "Book.lean"
    IO.FS.writeFile realFile realContent
    IO.FS.writeFile decoyFile realContent
    IO.FS.writeFile outsideFile realContent
    let mkPkgPart (src : AuthoredSource) : Part Verso.Genre.Manual :=
      let req : PendingRequest := {
        key := "pkg-k", context := "demo", kind := .code, text := "x"
        source? := some src, lineStarts := "0:0" }
      { title := #[], titleString := "pkg", metadata := none
        content := #[.other (Block.lspCode req) #[]], subParts := #[] }
    let pkgSrc : AuthoredSource := {
      module := `Book, contentHash := sourceContentHash realContent
      packageId? := some "pkg-a" }
    let pkgPart := mkPkgPart pkgSrc
    -- srcDirs-only resolution detects ambiguous decoy Book.lean across directories.
    check (rejects "ambiguous authored source"
        (← (resolveModuleSources #[pkgADir, pkgBDir] pkgPart).run))
      "srcDirs-only resolution did not detect ambiguous decoy Book.lean"
    -- Single srcDir resolves cleanly to realFile and rejects symlink escapes.
    let realUri := System.Uri.pathToUri (← IO.FS.realPath realFile)
    let singleResolver ← IO.ofExcept <| ← (resolveModuleSources #[pkgADir] pkgPart).run
    check ((singleResolver `Book).toOption == some realUri)
      "resolveModuleSources did not resolve Book.lean from single srcDir"
    let linkPath := pkgADir / "Escape.lean"
    let ln ← IO.Process.output { cmd := "ln", args := #["-s", outsideFile.toString, linkPath.toString] }
    check (ln.exitCode == 0) "could not create test symlink"
    let escapePart := mkPkgPart {
      module := `Escape, contentHash := sourceContentHash realContent
      packageId? := some "pkg-a" }
    check (rejects "authored source for Escape escapes source directory"
        (← (resolveModuleSources #[pkgADir] escapePart).run))
      "symlink escape outside source directory was not rejected"
    -- Package-aware custom locator via resolveModuleSourcesWith verifies hash, regular file, and absolute path.
    let customResolver ← IO.ofExcept <|
      ← (resolveModuleSourcesWith (fun src => do
        unless src.packageId? == some "pkg-a" do throw "unexpected package"
        return realFile) pkgPart).run
    check ((customResolver `Book).toOption == some realUri)
      "resolveModuleSourcesWith did not resolve via custom locator"
    check (rejects "authored source path for Book is not a regular file:"
        (← (resolveModuleSourcesWith (fun _ => pure pkgADir) pkgPart).run))
      "resolveModuleSourcesWith accepted a directory as an authored source file"
  -- Offline Block.lspSource excerpt replay: collectExcerpts, enrich, externalLink, lspContexts, HTML output.
  let exTarget : SourceTarget := .definition "HOL.Nat.add" 1
  let exReq : SourceExcerptRequest := {
    key := requestKey "ext-only" "nat-add", context := "ext-only", target := exTarget }
  let exDefTarget : DefinitionTarget := {
    uri := "file:///opt/isabelle/src/HOL/Nat.thy"
    range := ⟨⟨41, 0⟩, ⟨41, 10⟩⟩, selectionRange := ⟨⟨41, 0⟩, ⟨41, 10⟩⟩ }
  let exSourceSnap : SourceSnapshot := {
    uri := "file:///opt/isabelle/src/HOL/Nat.thy"
    range := ⟨⟨41, 0⟩, ⟨41, 14⟩⟩
    text := "lemma add_0: x"
    languageId := "isabelle"
    tokens := .ok #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := "keyword", modifiers := #[] }]
    diagnostics := #[{ range := ⟨⟨0, 6⟩, ⟨0, 11⟩⟩, message := "note in /opt/isabelle/src/HOL/Nat.thy:42" }]
    queries := #[{
      range := ⟨⟨0, 6⟩, ⟨0, 11⟩⟩
      hover := .ok (some ⟨"plaintext", "defined in /opt/isabelle/src/HOL/Nat.thy"⟩)
      definitions := .ok #[exDefTarget] }] }
  let exSnap : SourceExcerptSnapshot := {
    key := exReq.key, context := exReq.context, target := exReq.target, snapshot := exSourceSnap }
  let exBundle : Bundle := {
    contexts := #[{
      key := "ext-only", languageId := "isabelle", diagnosticCoverage := "workspace source excerpts"
      completion := .null, generatedDiagnostics := #[] }]
    requests := #[]
    excerpts := #[exSnap] }
  let exPart : Part Verso.Genre.Manual := {
    title := #[], titleString := "Excerpt replay", metadata := none
    content := #[.other (Block.lspSource exReq) #[]], subParts := #[] }
  check ((← IO.ofExcept (collectExcerpts exPart)) == #[exReq])
    "collectExcerpts did not return Block.lspSource request"
  let noResolver : SourceResolver := fun _ => .error "no authored modules"
  check (rejects s!"missing source excerpt for {exReq.key}"
      (enrich noResolver { exBundle with excerpts := #[] } exPart))
    "enrich did not reject missing source excerpt"
  check (rejects s!"source excerpt changed: {exReq.key}"
      (enrich noResolver { exBundle with excerpts := #[{ exSnap with target := .definition "Other" 0 }] } exPart))
    "enrich did not reject changed source excerpt target"
  let conflictingExPart : Part Verso.Genre.Manual := {
    exPart with
    content := #[.other (Block.lspSource exReq) #[],
                 .other (Block.lspSource { exReq with target := .definition "Other" 0 }) #[]] }
  check (rejects s!"conflicting source excerpt identity: {exReq.key}"
      (enrich noResolver exBundle conflictingExPart))
    "enrich did not reject conflicting source excerpt identities"
  -- Removing the last authored request in a context that still has an excerpt must reject stale bundle requests.
  let staleAuthoredBundle : Bundle := {
    exBundle with
    requests := #[{
      key := "removed-authored", context := "ext-only", kind := .code, text := "stale"
      languageId := "isabelle", tokens := .ok #[], diagnostics := #[], queries := #[] }] }
  check (rejects "analysis request order or membership changed for context 'ext-only'"
      (enrich noResolver staleAuthoredBundle exPart))
    "enrich accepted stale authored requests in an excerpt-only context"
  -- Deterministic context validation order in enrich when multiple contexts fail.
  let exReqB : SourceExcerptRequest := {
    key := requestKey "ctx-b" "item", context := "ctx-b", target := .definition "B.item" 0 }
  let exSnapB : SourceExcerptSnapshot := {
    key := exReqB.key, context := exReqB.context, target := exReqB.target, snapshot := exSourceSnap }
  let multiFailBundle : Bundle := {
    contexts := #[
      { key := "ext-only", languageId := "isabelle", diagnosticCoverage := "workspace source excerpts"
        completion := .null, generatedDiagnostics := #[] },
      { key := "ctx-b", languageId := "isabelle", diagnosticCoverage := "workspace source excerpts"
        completion := .null, generatedDiagnostics := #[] }]
    requests := #[
      { key := "stale-a", context := "ext-only", kind := .code, text := "stale"
        languageId := "isabelle", tokens := .ok #[], diagnostics := #[], queries := #[] },
      { key := "stale-b", context := "ctx-b", kind := .code, text := "stale"
        languageId := "isabelle", tokens := .ok #[], diagnostics := #[], queries := #[] }]
    excerpts := #[exSnap, exSnapB] }
  let multiFailPartAB : Part Verso.Genre.Manual := {
    exPart with content := #[.other (Block.lspSource exReq) #[], .other (Block.lspSource exReqB) #[]] }
  let multiFailPartBA : Part Verso.Genre.Manual := {
    exPart with content := #[.other (Block.lspSource exReqB) #[], .other (Block.lspSource exReq) #[]] }
  check (rejects "analysis request order or membership changed for context 'ext-only'"
      (enrich noResolver multiFailBundle multiFailPartAB))
    "enrich did not validate contexts in document order (ext-only first)"
  check (rejects "analysis request order or membership changed for context 'ctx-b'"
      (enrich noResolver multiFailBundle multiFailPartBA))
    "enrich did not validate contexts in document order (ctx-b first)"
  -- Un-enriched Block.lspSource renders with data-rosetta-pending="true".
  let pendingExOut := output / "excerpt-pending"
  let pendingExCode ← manualMain exPart (options := []) (config := {
    destination := pendingExOut, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (pendingExCode == 0) "pending Block.lspSource HTML generation failed"
  let pendingExHtml ← IO.FS.readFile (pendingExOut / "html-single/index.html")
  check (pendingExHtml.contains "data-rosetta-pending=\"true\"" &&
      pendingExHtml.contains "data-rosetta-excerpt=")
    s!"pending Block.lspSource missing pending attribute: {pendingExHtml}"
  let enrichedEx ← IO.ofExcept <| enrich noResolver exBundle exPart fun target =>
    if target == exDefTarget then some "https://docs.example/HOL/Nat#add_0" else none
  let exOut := output / "excerpt-replay"
  let exCode ← manualMain enrichedEx (options := []) (config := {
    destination := exOut, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (exCode == 0) "excerpt replay HTML generation failed"
  let exHtml ← IO.FS.readFile (exOut / "html-single/index.html")
  check (exHtml.contains "data-rosetta-location=\"Nat.thy:42\"" &&
      exHtml.contains "https://docs.example/HOL/Nat#add_0" &&
      exHtml.contains "note in Nat.thy:42 (line 42)" &&
      exHtml.contains "Analysis context: ext-only" &&
      !exHtml.contains "/opt/isabelle/")
    s!"Block.lspSource offline HTML replay mismatch: {exHtml}"
  -- Re-enriching without externalLink strips stale external links on Block.lspSource too.
  let reEnrichedEx ← IO.ofExcept <| enrich noResolver exBundle enrichedEx
  let exStripOut := output / "excerpt-stripped"
  let exStripCode ← manualMain reEnrichedEx (options := []) (config := {
    destination := exStripOut, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (exStripCode == 0) "excerpt re-enrich HTML generation failed"
  let exStripHtml ← IO.FS.readFile (exStripOut / "html-single/index.html")
  check (!exStripHtml.contains "https://docs.example/HOL/Nat#add_0")
    "re-enriching Block.lspSource without externalLink kept stale external URL"
  -- TeX rendering for Block.lspCode and Block.lspSource escapes literal `\end{verbatim}` and
  -- `\end{LeanVerbatim}` via `LeanVerbatim` + `Verso.Doc.TeX.escapeForVerbatim`.
  let evilText := "// \\end{verbatim} and \\end{LeanVerbatim} {braces}\nfn ok() {}"
  let evilCodeReq : PendingRequest := {
    key := requestKey "tex-ctx" "evil-code", context := "tex-ctx", kind := .code
    text := evilText ++ "\n", source? := none, lineStarts := "0:0;1:0;2:0" }
  let evilExReq : SourceExcerptRequest := {
    key := requestKey "tex-ctx" "evil-ex", context := "tex-ctx", target := .fileLines "src/lib.rs" 1 2 }
  let evilExSnap : SourceSnapshot := {
    uri := "file:///ws/src/lib.rs", range := ⟨⟨0, 0⟩, ⟨1, 10⟩⟩, text := evilText, languageId := "rust"
    tokens := .ok #[], diagnostics := #[], queries := #[] }
  let evilBundle : Bundle := {
    contexts := #[{
      key := "tex-ctx", languageId := "rust", diagnosticCoverage := "tex"
      completion := .null, generatedDiagnostics := #[] }]
    requests := #[{
      key := evilCodeReq.key, context := "tex-ctx", kind := .code, text := evilCodeReq.text
      languageId := "rust", tokens := .ok #[], diagnostics := #[], queries := #[] }]
    excerpts := #[{ key := evilExReq.key, context := "tex-ctx", target := evilExReq.target, snapshot := evilExSnap }] }
  let evilPart : Part Verso.Genre.Manual := {
    title := #[], titleString := "TeX escaping", metadata := none
    content := #[.other (Block.lspCode evilCodeReq) #[], .other (Block.lspSource evilExReq) #[]]
    subParts := #[] }
  let enrichedEvil ← IO.ofExcept <| enrich noResolver evilBundle evilPart
  let evilTexOut := output / "tex-escape"
  let evilTexCode ← manualMain enrichedEvil (options := []) (config := {
    destination := evilTexOut, emitTeX := true, emitHtmlSingle := .no, emitHtmlMulti := .no, features := {} })
  check (evilTexCode == 0) "TeX escaping Manual generation failed"
  let evilTex ← IO.FS.readFile (evilTexOut / "tex/main.tex")
  let escapedNeedle := "\\symbol{92}end\\symbol{123}verbatim\\symbol{125}"
  let escapedLeanNeedle := "\\symbol{92}end\\symbol{123}LeanVerbatim\\symbol{125}"
  check (!evilTex.contains "\\end{verbatim}" &&
      (evilTex.splitOn "\\begin{LeanVerbatim}").length == 3 &&
      (evilTex.splitOn "\\end{LeanVerbatim}").length == 3 &&
      (evilTex.splitOn escapedNeedle).length == 3 &&
      (evilTex.splitOn escapedLeanNeedle).length == 3)
    s!"Block.lspCode / Block.lspSource TeX output failed to escape verbatim delimiters:\n{evilTex}"
  VersoRosettaTestSuite.LiveE2E.run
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
