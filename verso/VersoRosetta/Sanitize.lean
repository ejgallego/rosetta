/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Document
public import VersoRosetta.PathSanitize
public import VersoRosetta.MarkdownSanitize
import all VersoRosetta.MarkdownSanitize

namespace VersoRosetta
open Lean Rosetta

private def isAlwaysEscapedMdChar (c : Char) : Bool :=
  c == '\\' || c == '`' || c == '*' || c == '_' || c == '~' ||
  c == '[' || c == ']' || c == '<' || c == '>' || c == '&' || c == '!' || c == '#'

private def escapeMarkdownText (text : String) (atLineStart : Bool) : String × Bool := Id.run do
  let mut out := ""
  let mut copyStart : String.Pos.Raw := 0
  let mut changed := false
  let mut i : String.Pos.Raw := 0
  -- Line-start state: 0 = column 0, 1 = leading digits at column 0, 2 = past line start.
  let mut lineState : Nat := if atLineStart then 0 else 2
  while !i.atEnd text do
    let c := i.get text
    if lineState == 0 && (c == ' ' || c == '\t') then
      -- Encode the first leading whitespace char as a numeric entity so leading `&#32;`
      -- spaces cannot turn a paragraph into an indented code block on replay.
      let entity := if c == ' ' then "&#32;" else "&#9;"
      out := out ++ String.Pos.Raw.extract text copyStart i ++ entity
      i := i.next text
      copyStart := i
      changed := true
      lineState := 2
      continue
    let needEscape :=
      isAlwaysEscapedMdChar c ||
      (lineState == 0 && (c == '-' || c == '+' || c == '=')) ||
      (lineState == 1 && (c == '.' || c == ')'))
    if needEscape then
      out := out ++ String.Pos.Raw.extract text copyStart i ++ "\\"
      copyStart := i
      changed := true
    if c == '\n' then
      lineState := 0
    else if lineState == 0 then
      if c.isDigit then lineState := 1
      else lineState := 2
    else if lineState == 1 then
      if !c.isDigit then lineState := 2
    i := i.next text
  let result := if !changed then text else out ++ String.Pos.Raw.extract text copyStart text.rawEndPos
  return (result, lineState == 0)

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

private def renderMarkdownCodeSpan (code : String) : String :=
  let ticks := String.ofList (List.replicate (maxBacktickRun code + 1) '`')
  -- Per CommonMark §6.1, leading/trailing space stripping applies only when the span
  -- is not entirely spaces.
  let pad := !code.isEmpty &&
    (code.startsWith "`" || code.endsWith "`" ||
      (code.startsWith " " && code.endsWith " " && code.any (· != ' ')))
  if pad then ticks ++ " " ++ code ++ " " ++ ticks else ticks ++ code ++ ticks

/-- Format `body` inside a backtick code fence safely longer than any backtick
run occurring in `body`. -/
public def Internal.formatFencedCodeBlock (info body : String) : String :=
  let body := if body.endsWith "\n" then (body.dropEnd 1).copy else body
  let fence := String.ofList (List.replicate (max 3 (maxBacktickRun body + 1)) '`')
  let info := info.replace "`" "" |>.replace "\n" " " |>.trimAscii.copy
  let header := if info.isEmpty then fence else fence ++ info
  header ++ "\n" ++ body ++ "\n" ++ fence

private def renderMarkdownCodeBlock (info : Array MD4Lean.AttrText) (body : String) : String :=
  Internal.formatFencedCodeBlock (Internal.attrTextString info) body

private def prefixLines (firstPrefix restPrefix text : String) : String :=
  match text.splitOn "\n" with
  | [] => firstPrefix
  | first :: rest =>
    String.intercalate "\n" ((firstPrefix ++ first) :: rest.map (restPrefix ++ ·))

private def isCommonMarkWhitespace (c : Char) : Bool :=
  let n := c.toNat
  c.isWhitespace || n == 0x000C || n == 0x00A0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) ||
  n == 0x202F || n == 0x205F || n == 0x3000

private def encodeCharEntity (c : Char) : String :=
  s!"&#{c.toNat};"

private def encodeEdgeWhitespace (s : String) : String :=
  -- CommonMark Unicode whitespace immediately inside emphasis/strong/strikethrough
  -- delimiters breaks flanking; preserve leading/trailing whitespace as numeric entities.
  let s := if s.isEmpty then s else
    let first := (String.Pos.Raw.get s 0)
    if isCommonMarkWhitespace first then
      encodeCharEntity first ++ String.Pos.Raw.extract s (String.Pos.Raw.next s 0) s.rawEndPos
    else s
  if s.isEmpty then s else
    let lastPos := s.rawEndPos.prev s
    let last := lastPos.get s
    if isCommonMarkWhitespace last then
      String.Pos.Raw.extract s 0 lastPos ++ encodeCharEntity last
    else s

private def encodeTrailingWhitespace (s : String) : String :=
  if s.isEmpty then s else
    let lastPos := s.rawEndPos.prev s
    let last := lastPos.get s
    if last == ' ' || last == '\t' then
      String.Pos.Raw.extract s 0 lastPos ++ encodeCharEntity last
    else s

mutual
  private partial def renderSanitizedInlineMd : MD4Lean.Text → StateM Bool String
    | .normal s => do
      let atStart ← get
      let (escaped, nextAtStart) := escapeMarkdownText s atStart
      set nextAtStart
      return escaped
    | .br _ => do
      set true
      return "  \n"
    | .softbr _ => do
      set true
      return "\n"
    | .em xs => do
      set false
      let inner := encodeEdgeWhitespace (← renderSanitizedInlinesMdM xs)
      set false
      return "*" ++ inner ++ "*"
    | .strong xs => do
      set false
      let inner := encodeEdgeWhitespace (← renderSanitizedInlinesMdM xs)
      set false
      return "**" ++ inner ++ "**"
    | .del xs => do
      set false
      let inner := encodeEdgeWhitespace (← renderSanitizedInlinesMdM xs)
      set false
      return "~~" ++ inner ++ "~~"
    | .code chunks | .latexMath chunks | .latexMathDisplay chunks => do
      set false
      return renderMarkdownCodeSpan (String.join chunks.toList)
    | _ => return ""

  private partial def renderSanitizedInlinesMdM (xs : Array MD4Lean.Text) : StateM Bool String := do
    let mut out := ""
    for x in xs do
      match x with
      | .softbr _ | .br _ =>
        -- Preserve significant trailing spaces before soft or hard breaks as entities.
        out := encodeTrailingWhitespace out
      | _ => pure ()
      out := out ++ (← renderSanitizedInlineMd x)
    return out
end

private def renderSanitizedInlinesMd (xs : Array MD4Lean.Text) : String :=
  encodeTrailingWhitespace ((renderSanitizedInlinesMdM xs).run true).1

mutual
  private partial def renderSanitizedBlockMd : MD4Lean.Block → String
    | .p xs => renderSanitizedInlinesMd xs
    | .header level xs =>
      String.ofList (List.replicate (max 1 (min 6 level)) '#') ++ " " ++ renderSanitizedInlinesMd xs
    | .code info _ _ chunks => renderMarkdownCodeBlock info (String.join chunks.toList)
    | .hr => "---"
    | .ul tight mark items =>
      let sep := if tight then "\n" else "\n\n"
      let bullet := if mark == '+' || mark == '*' || mark == '-' then s!"{mark} " else "- "
      String.intercalate sep <| items.toList.map fun item =>
        prefixLines bullet "  " (renderSanitizedListItemMd tight item)
    | .ol tight start mark items =>
      let sep := if tight then "\n" else "\n\n"
      let delim := if mark == ')' then ')' else '.'
      String.intercalate sep <| (items.toList.zipIdx start).map fun (item, num) =>
        let marker := s!"{num}{delim} "
        let indent := String.ofList (List.replicate marker.length ' ')
        prefixLines marker indent (renderSanitizedListItemMd tight item)
    | .blockquote bs =>
      let inner := String.intercalate "\n\n" <|
        (bs.toList.map renderSanitizedBlockMd).filter (!·.isEmpty)
      prefixLines "> " "> " inner
    | .table .. | .html _ => ""

  private partial def renderSanitizedListItemMd (tight : Bool) (item : MD4Lean.Li MD4Lean.Block) : String :=
    let sep := if tight then "\n" else "\n\n"
    String.intercalate sep <| (item.contents.toList.map renderSanitizedBlockMd).filter (!·.isEmpty)
end

private def renderSanitizedMarkdownDoc (doc : MD4Lean.Document) : String :=
  String.intercalate "\n\n" <| (doc.blocks.toList.map renderSanitizedBlockMd).filter (!·.isEmpty)

private def sanitizeHover (hover : Hover) : Hover :=
  if hover.format == "markdown" then
    let text := match parseSanitizedMarkdown? hover.text with
      | some doc => renderSanitizedMarkdownDoc doc
      | none => sanitizeDiagnosticText (Internal.normalizeHoverText hover.text)
    { hover with text }
  else
    { hover with text := sanitizeDiagnosticText hover.text }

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

/-- Strip host filesystem paths from diagnostic (including `relatedInformation`), hover,
and failure text in a request snapshot, preserving request identity and structured
`DefinitionTarget` coordinates. Markdown hovers are normalized via `MD4Lean` (dropping
untrusted link/image targets) before re-serializing sanitized CommonMark. -/
public def sanitizeSnapshot (snapshot : RequestSnapshot) : RequestSnapshot :=
  { snapshot with
    tokens := sanitizeOutcome id snapshot.tokens
    diagnostics := snapshot.diagnostics.map sanitizeDiagnostic
    queries := snapshot.queries.map sanitizeQuery }

/-- Strip host filesystem paths from diagnostic (including `relatedInformation`), hover,
and failure text in a standalone snapshot. -/
public def sanitizeSourceSnapshot (snapshot : SourceSnapshot) : SourceSnapshot :=
  { snapshot with
    tokens := sanitizeOutcome id snapshot.tokens
    diagnostics := snapshot.diagnostics.map sanitizeDiagnostic
    queries := snapshot.queries.map sanitizeQuery }

/-- Strip host filesystem paths from context coverage text and generated context
diagnostics (including `relatedInformation`). -/
public def sanitizeContextObservation (context : ContextObservation) : ContextObservation :=
  { context with
    diagnosticCoverage := sanitizeDiagnosticText context.diagnosticCoverage
    generatedDiagnostics := context.generatedDiagnostics.map sanitizeDiagnostic }

/-- Strip host filesystem paths from diagnostic, hover, and failure text across a bundle,
preserving request identity, source excerpts, and structured `DefinitionTarget` coordinates. -/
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
