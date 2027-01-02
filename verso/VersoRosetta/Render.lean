/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Document
public import VersoRosetta.Sanitize
import all VersoRosetta.Sanitize
import all VersoRosetta.PathSanitize
import Lean.Data.Markdown
public import Verso.Doc.Html

public section

namespace VersoRosetta
open Lean Verso Rosetta

def css : String := "
.hl.lsp { white-space: pre; font-family: monospace; }
.lsp-panel { margin-block: 1rem; min-width: 0; max-width: 100%; width: 100%; }
.lsp-panel pre { overflow-x: auto; padding: .8rem; background: var(--code-bg, #f3f4f6); }
.lsp-keyword { color: #7c3aed; font-weight: 600; }
.lsp-type { color: #0369a1; }
.lsp-function { color: #9a3412; }
.lsp-variable { color: #1d4ed8; }
.lsp-namespace { color: #0f766e; }
.lsp-operator { color: #9d174d; }
.lsp-literal { color: #166534; }
.lsp-comment { color: #64748b; }
.lsp-error { text-decoration: underline wavy #b91c1c; text-underline-offset: .2em; }
.lsp-status { font-size: .85em; color: var(--text-muted, #6b7280); }
.lsp-diagnostics { border-left: .2em solid #b91c1c; padding-left: 1.5rem; }
.lsp-hover { max-width: 40rem; }
.lsp-hover pre { white-space: pre-wrap; margin: .35rem 0; font-family: monospace; }
.lsp-hover p { margin: .35rem 0; }
.lsp-hover ul, .lsp-hover ol { margin: .35rem 0; padding-left: 1.25rem; }
.lsp-hover blockquote { border-left: .2em solid #d1d5db; margin: .35rem 0; padding-left: .75rem; }
.lsp-hover hr { border: 0; border-top: 1px solid #d1d5db; margin: .45rem 0; }
.tippy-box[data-theme~='verso-rosetta'] { background: #fff; color: #111827; border: 1px solid #9ca3af; }
"

/-- Reuse Verso's generated hover table and Tippy assets, with neutral selectors.
Verso's current Lean binder selects `.hl.lean` and cannot bind these spans. -/
def hoverJs : String := "
window.addEventListener('load', async () => {
  const nodes = document.querySelectorAll('.hl.lsp [data-verso-hover]');
  if (!nodes.length) return;
  try {
    const response = await fetch('-verso-docs.json');
    if (!response.ok) throw new Error('hover table unavailable');
    const docs = await response.json();
    for (const node of nodes) {
      const html = docs[node.dataset.versoHover];
      if (typeof html !== 'string') continue;
      tippy(node, { content: html, allowHTML: true, interactive: true,
        theme: 'verso-rosetta', trigger: 'mouseenter focus', maxWidth: 'none' });
    }
  } catch (error) { console.error('Verso Rosetta hovers:', error); }
});
"

private def tokenClass (kind : String) : String :=
  match kind with
  | "keyword" | "modifier" => "lsp-keyword"
  | "type" | "typeParameter" | "struct" | "class" | "interface" | "enum" => "lsp-type"
  | "function" | "method" | "macro" => "lsp-function"
  | "variable" | "parameter" | "property" | "enumMember" => "lsp-variable"
  | "namespace" => "lsp-namespace"
  | "operator" => "lsp-operator"
  | "string" | "number" | "regexp" => "lsp-literal"
  | "comment" => "lsp-comment"
  | _ => "lsp-token"

variable {s : String.Slice}

private partial def renderMarkdownTexts (xs : Array (Markdown.Inline s)) : Array Html :=
  xs.map fun x => match x with
    | .italic _ ys _ => Html.element "em" #[] (.seq (renderMarkdownTexts ys))
    | .bold _ ys _ => Html.element "strong" #[] (.seq (renderMarkdownTexts ys))
    | .link _ ys .. | .image _ _ ys .. => .seq (renderMarkdownTexts ys)
    | .hardBreak .. => Html.element "br" #[] .empty
    | .code .. | .math .. => Html.element "code" #[] (.text (Internal.inlineLiteral x))
    | _ => .text (Internal.inlineLiteral x)

private def renderParagraph? (xs : Array (Markdown.Inline s)) : Option Html := do
  let input := Internal.visibleInlines xs
  guard (!input.text.trimAscii.isEmpty)
  let clean := input.shortenPaths
  return if clean == input.text then .seq (renderMarkdownTexts xs) else .text clean

private partial def renderMarkdownBlock? (tight : Bool) : Markdown.Block s → Option Html
  | .paragraph xs => do
    let body ← renderParagraph? xs
    return if tight then body else Html.element "p" #[] body
  | .atxHeading _ _ xs _ | .setextHeading _ xs _ => do
    return Html.element "p" #[] (Html.element "strong" #[] (← renderParagraph? xs))
  | .html lines =>
    some (Html.element "p" #[] (.text (sanitizeDiagnosticText (Internal.verbatimText lines))))
  | .fencedCode _ _ _ lines | .indentedCode lines =>
    let body := sanitizeDiagnosticText (Internal.verbatimText lines)
    some (Html.element "pre" #[] (Html.element "code" #[] (.text body)))
  | .thematicBreak _ => some (Html.element "hr" #[] .empty)
  | .list kind isTight items => do
    let children := items.filterMap (renderMarkdownBlock? isTight)
    guard (!children.isEmpty)
    match kind with
    | .bullet _ => return Html.element "ul" #[] (.seq children)
    | .ordered start _ =>
      let attrs := if start == 1 then #[] else #[("start", toString start)]
      return Html.element "ol" attrs (.seq children)
  | .listItem _ bs => do
    let children := bs.filterMap (renderMarkdownBlock? tight)
    guard (!children.isEmpty)
    return Html.element "li" #[] (.seq children)
  | .blockquote _ bs => do
    let children := bs.filterMap (renderMarkdownBlock? false)
    guard (!children.isEmpty)
    return Html.element "blockquote" #[] (.seq children)
  | .linkRefDef _ => none

private def hoverBox (body : Html) : Html :=
  Html.element "div" #[("class", "lsp-hover")] body

private def markdownHover (text : String) : Option Html :=
  let doc := Markdown.parseDocument (Internal.hoverSource text)
  let blocks := doc.filterMap (renderMarkdownBlock? false)
  if blocks.isEmpty then none else some (hoverBox (.seq blocks))

private def hoverContent (query : QuerySnapshot) (isReference : Bool) : Option Html := do
  let content := match query.hover with
    | .ok (some hover) =>
      if hover.format == "markdown" then markdownHover hover.text
      else if hover.text.isEmpty then none
      else some (hoverBox (Html.element "pre" #[] (.text (sanitizeDiagnosticText hover.text))))
    | .ok none | .unsupported => none
    | .failed message =>
      some (Html.element "p" #[] (.text s!"Hover unavailable: {sanitizeDiagnosticText message}"))
  let footer := match query.definitions with
    | .ok targets =>
      if targets.size > 1 then some s!"Multiple definition targets: {targets.size}"
      else if isReference && targets.isEmpty then some "Unresolved reference"
      else if isReference && content.isNone then some "Definition found"
      else none
    | .unsupported => if isReference then some "Definition lookup unsupported" else none
    | .failed message => some s!"Definition lookup failed: {sanitizeDiagnosticText message}"
  if let some footer := footer then
    return content.getD .empty ++ Html.element "p" #[] (.text footer)
  content

private def queryLink (query : QuerySnapshot) (localLink : String → Option String)
    (externalLink : DefinitionTarget → Option String) : Option String := do
  let .ok #[target] := query.definitions | none
  if let #[key] := query.localTargets then
    if let some href := localLink key then return href
  externalLink target

private def rangedSourceHtml {g : Doc.Genre} (text : String) (tokens? : Option (Outcome (Array SemanticSpan)))
    (queries : Array QuerySnapshot) (diagnostics : Array Lsp.Diagnostic)
    (localLink : String → Option String) (externalLink : DefinitionTarget → Option String)
    (isReference : Bool := false) : Code.HighlightHtmlM g Html := do
  let mut boundaries := #[0, text.utf8ByteSize]
  let tokens := match tokens? with | some (.ok spans) => spans | _ => #[]
  let sourceIndex := SourceIndex.ofString text
  -- Convert each overlay exactly once; the sweep below uses only byte ranges.
  let withBytes := fun (range : Lsp.Range) => sourceIndex.byteRange? range
  let tokens := tokens.filterMap fun token => (withBytes token.range).map (token, ·)
  let queries := queries.filterMap fun query => (withBytes query.range).map (query, ·)
  let diagnostics := diagnostics.filterMap fun diagnostic => (withBytes diagnostic.range).map (diagnostic, ·)
  for (_, start, stop) in tokens.map (fun (v, r) => (v.range, r)) ++
      queries.map (fun (v, r) => (v.range, r)) ++ diagnostics.map (fun (v, r) => (v.range, r)) do
    boundaries := boundaries.push start |>.push stop
  let covers := fun (left, right) start stop => left ≤ start && stop ≤ right
  let points := (boundaries.qsort (· < ·)).foldl (fun out item =>
    if out.back? == some item then out else out.push item) (#[] : Array Nat)
  let mut out := Html.empty
  for index in [:points.size - 1] do
    let start := points[index]!
    let stop := points[index + 1]!
    let text := String.Pos.Raw.extract text ⟨start⟩ ⟨stop⟩
    let style := (tokens.find? (fun (_, range) => covers range start stop)).map
      (fun (token, _) => tokenClass token.tokenType) |>.getD "lsp-token"
    let error := diagnostics.any fun (diagnostic, range) =>
      diagnostic.severity? == some .error && covers range start stop
    let mut attrs := #[("class", style ++ if error then " lsp-error" else "")]
    let query? := (queries.find? (fun (_, range) => covers range start stop)).map (·.1)
    if let some content := query?.bind (hoverContent · isReference) then
      let hoverId ← Code.addHover (g := g) content
      attrs := attrs ++ #[("data-verso-hover", toString hoverId), ("tabindex", "0")]
    let span := Html.element "span" attrs (.text text)
    let span := match query?.bind (queryLink · localLink externalLink) with
      | some href => Html.element "a" #[("href", href)] span
      | none => span
    out := out ++ span
  return out

/-- Render source from ranged overlays, escaping hover text in Verso's shared table. -/
@[nospecialize]
def sourceHtml {g : Doc.Genre} (text : String) (snapshot? : Option RequestSnapshot)
    (localLink : String → Option String := fun _ => none)
    (externalLink : DefinitionTarget → Option String := fun _ => none)
    (isReference : Bool := false) : Code.HighlightHtmlM g Html :=
  rangedSourceHtml text (snapshot?.map (·.tokens)) (snapshot?.map (·.queries) |>.getD #[])
    (snapshot?.map (·.diagnostics) |>.getD #[]) localLink externalLink isReference

private def diagnosticList (diagnostics : Array Lsp.Diagnostic) (whereText : Lsp.Diagnostic → String) : Html :=
  if diagnostics.isEmpty then .empty else
    Html.element "ul" #[("class", "lsp-diagnostics")] <| .seq <| diagnostics.map fun diagnostic =>
      Html.element "li" #[] (.text (sanitizeDiagnosticText diagnostic.message ++ whereText diagnostic))

def diagnosticsHtml (snapshot : RequestSnapshot) (origins : Array LineOrigin := #[]) : Html :=
  if snapshot.diagnostics.isEmpty then .empty else
    let request : Request := {
      key := snapshot.key, context := snapshot.context, kind := snapshot.kind
      text := snapshot.text, origins }
    let sourceIndex? := if origins.isEmpty then none else request.checkedSourceIndex.toOption
    diagnosticList snapshot.diagnostics fun diagnostic =>
      let origin := sourceIndex?.bind fun index =>
        (request.authoredLocations diagnostic.range (some index)).toOption.bind (·[0]?)
      origin.map (fun location => s!" (source line {location.range.start.line + 1})") |>.getD ""

private def panelHtml {g : Doc.Genre} (source : Code.HighlightHtmlM g Html)
    (tokens? : Option (Outcome (Array SemanticSpan))) (diagnostics : Html)
    (attrs : Array (String × String)) : Code.HighlightHtmlM g Html := do
  let status := match tokens? with
    | none => "Not analyzed"
    | some (.ok _) => ""
    | some .unsupported => "Highlighting unsupported"
    | some (.failed message) => s!"Highlighting failed: {sanitizeDiagnosticText message}"
  return Html.element "section" (attrs ++ #[("class", "lsp-panel")]) <| .seq #[
    if status.isEmpty then .empty else Html.element "p" #[("class", "lsp-status")] (.text status),
    Html.element "pre" #[] <| Html.element "code" #[("class", "hl lsp")] (← source),
    diagnostics]

@[nospecialize]
def codeHtml {g : Doc.Genre} (text : String) (snapshot? : Option RequestSnapshot)
    (attrs : Array (String × String) := #[]) (localLink : String → Option String := fun _ => none)
    (externalLink : DefinitionTarget → Option String := fun _ => none)
    (origins : Array LineOrigin := #[]) : Code.HighlightHtmlM g Html :=
  panelHtml (sourceHtml text snapshot? localLink externalLink) (snapshot?.map (·.tokens))
    (snapshot?.map (diagnosticsHtml · origins) |>.getD .empty) attrs

@[nospecialize]
def referenceHtml {g : Doc.Genre} (text : String) (snapshot? : Option RequestSnapshot)
    (attrs : Array (String × String) := #[]) (localLink : String → Option String := fun _ => none)
    (externalLink : DefinitionTarget → Option String := fun _ => none) : Code.HighlightHtmlM g Html := do
  return Html.element "code" (attrs ++ #[("class", "hl lsp lsp-reference")])
    (← sourceHtml text snapshot? localLink externalLink (isReference := true))

/-- Render a standalone workspace slice with diagnostics numbered in the original file. -/
@[nospecialize]
def snapshotHtml {g : Doc.Genre} (snapshot : SourceSnapshot) (attrs : Array (String × String) := #[])
    (externalLink : DefinitionTarget → Option String := fun _ => none) : Code.HighlightHtmlM g Html :=
  let tokens? := some snapshot.tokens
  let diagnostics := diagnosticList snapshot.diagnostics fun diagnostic =>
    s!" (line {snapshot.range.start.line + diagnostic.range.start.line + 1})"
  let diagnostics := match snapshot.incompleteReason? with
    | none => diagnostics
    | some reason => Html.seq #[
        Html.element "p" #[("class", "lsp-status")] (.text s!"Analysis incomplete. {sanitizeDiagnosticText reason}"),
        diagnostics]
  panelHtml (rangedSourceHtml snapshot.text tokens? snapshot.queries snapshot.diagnostics
    (fun _ => none) externalLink) tokens? diagnostics attrs

end VersoRosetta
