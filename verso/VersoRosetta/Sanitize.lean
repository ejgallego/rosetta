/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Document
public import VersoRosetta.PathSanitize
import all VersoRosetta.PathSanitize
import Lean.Data.Markdown

namespace VersoRosetta
open Lean Rosetta Internal

private def maxBacktickRun (text : String) : Nat := Id.run do
  let mut best := 0
  let mut current := 0
  for c in text do
    if c == '`' then
      current := current + 1
      if current > best then best := current
    else
      current := 0
  return best

/-- Editor text is always fenced as literal text. The prover cannot choose
the fence language or terminate the fence early. -/
public def Internal.formatFencedCodeBlock (body : String) : String :=
  let body := if body.endsWith "\n" then (body.dropEnd 1).copy else body
  let fence := String.ofList (List.replicate (max 3 (maxBacktickRun body + 1)) '`')
  fence ++ "text\n" ++ body ++ "\n" ++ fence

-- Use the same CommonMark parser as Lean's language server. Normalize the
-- input once, including NUL in verbatim text (CommonMark §2.3).
def Internal.hoverSource (text : String) : String.Slice :=
  (text.replace "\r\n" "\n" |>.replace "\r" "\n" |>.replace "\x00" "\uFFFD").toSlice

variable {s : String.Slice}

def Internal.verbatimText (lines : Array (Markdown.VerbatimLine s)) : String :=
  String.intercalate "\n" (lines.toList.map (·.text))

-- Shared by HTML, editor and display copies. Raw HTML is always literal text.
def Internal.inlineLiteral : Markdown.Inline s → String
  | .text r | .escape _ r | .autolink _ r _ _ => r.copy
  | .entity _ value => value
  | .html lines => lines.text
  | .code _ content _ => content.text
  | .math _ content .. => content.text
  | .hardBreak .. | .softBreak _ => "\n"
  | .italic .. | .bold .. | .link .. | .image .. => ""

private def boundary (stopUri : Bool) : StateM VisibleText Unit :=
  modify fun st =>
    let pos := st.text.utf8ByteSize
    { st with boundaries := st.boundaries.push pos
              uriStops := if stopUri then st.uriStops.push pos else st.uriStops }

private def visible (s : String) : StateM VisibleText Unit :=
  modify fun st => { st with text := st.text ++ s }

-- Flatten the visible text once for path shortening. Link and image targets
-- never enter the text. Rich HTML uses the original tree for unchanged prose.
private partial def collectInlines (xs : Array (Markdown.Inline s)) : StateM VisibleText Unit := do
  for x in xs do
    match x with
    | .italic _ ys _ | .bold _ ys _ =>
      boundary false
      collectInlines ys
    | .link _ ys .. | .image _ _ ys .. =>
      boundary true
      collectInlines ys
      boundary true
    | .code .. | .math .. =>
      boundary true
      let start := (← get).text.utf8ByteSize
      visible (inlineLiteral x)
      modify fun st => { st with codeSpans := st.codeSpans.push (start, st.text.utf8ByteSize) }
      boundary true
    | _ => visible (inlineLiteral x)

def Internal.visibleInlines (xs : Array (Markdown.Inline s)) : VisibleText :=
  ((collectInlines xs).run {}).2

-- Editor popups accept Markdown. Escape prose and fence code, without trying
-- to regenerate the prover's Markdown or preserving any raw markup.
private def escapeProse (s : String) : String :=
  s.foldl (init := "") fun out c =>
    if "\\`*_~[]<>&#!".contains c then (out.push '\\').push c else out.push c

private partial def visibleBlocks (blocks : Array (Markdown.Block s)) (editor redactPaths : Bool) : String :=
  String.intercalate "\n\n" <| blocks.toList.filterMap fun block =>
    let content := match block with
      | .paragraph xs | .atxHeading _ _ xs _ | .setextHeading _ xs _ =>
        let input := visibleInlines xs
        let text := if redactPaths then input.shortenPaths else input.text
        if editor then escapeProse text else text
      | .fencedCode _ _ _ lines | .indentedCode lines | .html lines =>
        let raw := verbatimText lines
        let text := if redactPaths then sanitizeDiagnosticText raw else raw
        if editor then Internal.formatFencedCodeBlock text else text
      | .list _ _ bs | .listItem _ bs | .blockquote _ bs => visibleBlocks bs editor redactPaths
      | .thematicBreak _ => "—"
      | .linkRefDef _ => ""
    if content.trimAscii.isEmpty then none else some content

private def hoverText (text : String) (editor redactPaths : Bool) : String :=
  visibleBlocks (Markdown.parseDocument (hoverSource text)) editor redactPaths

/-- The local on-demand popup can retain paths. All editor hovers discard destinations. -/
public def Internal.sanitizeHoverMarkdown? (text : String) (redactPaths : Bool := true) : Option String :=
  let s := hoverText text (editor := true) (redactPaths := redactPaths)
  if s.isEmpty then none else some s

-- Redacted copies preserve the evidence model, not the original formatting.
private def sanitizeHover (hover : Hover) : Hover :=
  let text := if hover.format == "markdown" then hoverText hover.text (editor := false) (redactPaths := true)
              else sanitizeDiagnosticText hover.text
  ⟨"plaintext", text⟩

private def sanitizeDiagnostic (diagnostic : Lsp.Diagnostic) : Lsp.Diagnostic :=
  { diagnostic with
    message := sanitizeDiagnosticText diagnostic.message
    relatedInformation? := diagnostic.relatedInformation?.map fun infos =>
      infos.map fun info => { info with message := sanitizeDiagnosticText info.message } }

private def sanitizeOutcome (f : α → α) : Outcome α → Outcome α
  | .unsupported => .unsupported
  | .failed message => .failed (sanitizeDiagnosticText message)
  | .ok value => .ok (f value)

private def sanitizeQuery (query : QuerySnapshot) : QuerySnapshot :=
  { query with
    hover := sanitizeOutcome (·.map sanitizeHover) query.hover
    definitions := sanitizeOutcome id query.definitions }

private def sanitizeHole (hole : ObservedHole) : ObservedHole :=
  { hole with detail := sanitizeDiagnosticText hole.detail }

/-- Shorten paths in messages and convert Markdown hovers to visible plaintext.
Preserve request identity and structured locations. -/
public def sanitizeSnapshot (snapshot : RequestSnapshot) : RequestSnapshot :=
  { snapshot with
    tokens := sanitizeOutcome id snapshot.tokens
    diagnostics := snapshot.diagnostics.map sanitizeDiagnostic
    queries := snapshot.queries.map sanitizeQuery
    holes := sanitizeOutcome (·.map sanitizeHole) snapshot.holes }

/-- Apply the same display policy to a source snapshot, retaining its source and URI. -/
public def sanitizeSourceSnapshot (snapshot : SourceSnapshot) : SourceSnapshot :=
  { snapshot with
    tokens := sanitizeOutcome id snapshot.tokens
    diagnostics := snapshot.diagnostics.map sanitizeDiagnostic
    queries := snapshot.queries.map sanitizeQuery
    holes := sanitizeOutcome (·.map sanitizeHole) snapshot.holes }

/-- Shorten paths in coverage text and generated diagnostics, including related messages. -/
public def sanitizeContextObservation (context : ContextObservation) : ContextObservation :=
  { context with
    diagnosticCoverage := sanitizeDiagnosticText context.diagnosticCoverage
    generatedDiagnostics := context.generatedDiagnostics.map sanitizeDiagnostic }

/-- Make a display copy with best-effort path shortening and plaintext hovers.
Source text, structured locations, completion and provenance remain intact.
Keep the original for faithful replay. Neither copy is a confidentiality boundary. -/
public def sanitizeBundle (bundle : Bundle) : Bundle :=
  { bundle with
    requests := bundle.requests.map sanitizeSnapshot
    contexts := bundle.contexts.map sanitizeContextObservation
    excerpts := bundle.excerpts.map fun excerpt =>
      { excerpt with snapshot := sanitizeSourceSnapshot excerpt.snapshot } }

/-- Format a `file:` URI and 0-based LSP line number as a path-sanitized
`<basename>:<1-based line>` display string, returning `none` for non-`file:` URIs
or when no safe basename exists. -/
public def formatUriLocation? (uri : String) (line0 : Nat) : Option String :=
  (Internal.sanitizedFileUriBasename? uri).map fun base => s!"{base}:{line0 + 1}"

/-- Format a `DefinitionTarget` as a path-sanitized `<basename>:<1-based line>` string
using its `selectionRange` start line. -/
public def formatDefinitionTarget? (target : DefinitionTarget) : Option String :=
  formatUriLocation? target.uri target.selectionRange.start.line

/-- Format external definition locations recorded in `snapshot` as a path-sanitized summary
(`"<basename>:<line>"` or `"<basename>:<line> (+N more)"`). Queries with non-empty
`localTargets` are skipped so synthetic scratch overlay paths are never surfaced. -/
public def formatSnapshotDefinitionLocation? (snapshot : RequestSnapshot) : Option String := Id.run do
  let mut locs : Array String := #[]
  for query in snapshot.queries do
    unless query.localTargets.isEmpty do continue
    if let .ok targets := query.definitions then
      for target in targets do
        if let some loc := formatDefinitionTarget? target then
          unless locs.contains loc do
            locs := locs.push loc
  if locs.isEmpty then return none
  if locs.size == 1 then return some locs[0]!
  return some s!"{locs[0]!} (+{locs.size - 1} more)"

end VersoRosetta
