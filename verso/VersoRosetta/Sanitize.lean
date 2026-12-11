/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Document
public import VersoRosetta.PathSanitize
public import MD4Lean
import all VersoRosetta.PathSanitize
import Verso.Output.Html.Entities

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

/-- Format `body` inside a backtick code fence safely longer than any backtick
run occurring in `body`. -/
public def Internal.formatFencedCodeBlock (info body : String) : String :=
  let body := if body.endsWith "\n" then (body.dropEnd 1).copy else body
  let fence := String.ofList (List.replicate (max 3 (maxBacktickRun body + 1)) '`')
  let info := info.replace "`" "" |>.replace "\n" " " |>.trimAscii.copy
  let header := if info.isEmpty then fence else fence ++ info
  header ++ "\n" ++ body ++ "\n" ++ fence

-- Keep raw HTML disabled; omit MD_FLAG_TABLES because pinned MD4Lean aborts on header-only tables.
private def hoverMarkdownFlags : UInt32 :=
  MD4Lean.MD_FLAG_NOHTML ||| MD4Lean.MD_FLAG_STRIKETHROUGH

public def Internal.normalizeHoverText (text : String) : String :=
  -- Replace U+0000 before calling MD4Lean: CommonMark maps NUL to U+FFFD,
  -- and pinned MD4Lean mishandles NUL inside code blocks and code spans.
  text.replace "\r\n" "\n" |>.replace "\r" "\n" |>.replace "\x00" "\uFFFD"

private partial def pushMergedInline (out : Array MD4Lean.Text) (y : MD4Lean.Text) :
    Array MD4Lean.Text :=
  match out.back?, y with
  | some (.normal a), .normal b => out.pop.push (.normal (a ++ b))
  | some (.em a), .em b => out.pop.push (.em (b.foldl pushMergedInline a))
  | some (.strong a), .strong b => out.pop.push (.strong (b.foldl pushMergedInline a))
  | some (.del a), .del b => out.pop.push (.del (b.foldl pushMergedInline a))
  | some (.code a), .code b => out.pop.push (.code #[String.join (a.toList ++ b.toList)])
  | some (.latexMath a), .latexMath b =>
    out.pop.push (.latexMath #[String.join (a.toList ++ b.toList)])
  | some (.latexMathDisplay a), .latexMathDisplay b =>
    out.pop.push (.latexMathDisplay #[String.join (a.toList ++ b.toList)])
  | _, _ => out.push y

mutual
  -- Drop untrusted link/image destinations immediately, wrapping labels in `.u` until
  -- after path detection so adjacent labels (e.g. `[open](url)[/home/a/B.lean](url)`)
  -- retain their start boundary during detection.
  private partial def normalizeInline : MD4Lean.Text → Array MD4Lean.Text
    | .normal s | .html s => if s.isEmpty then #[] else #[.normal s]
    | .nullchar => #[.normal "\uFFFD"]
    | .br s => #[.br s]
    | .softbr s => #[.softbr s]
    | .entity e => #[.normal (Verso.Output.Html.decodeEntity? e |>.getD e)]
    | .em xs =>
      let inner := normalizeInlines xs
      if inner.isEmpty then #[] else #[.em inner]
    | .strong xs =>
      let inner := normalizeInlines xs
      if inner.isEmpty then #[] else #[.strong inner]
    | .del xs =>
      let inner := normalizeInlines xs
      if inner.isEmpty then #[] else #[.del inner]
    | .u xs | .wikiLink _ xs | .a _ _ _ xs | .img _ _ xs =>
      let inner := normalizeInlines xs
      if inner.isEmpty then #[] else #[.u inner]
    | .code chunks =>
      let s := String.join chunks.toList
      if s.isEmpty then #[] else #[.code #[s]]
    | .latexMath chunks =>
      let s := String.join chunks.toList
      if s.isEmpty then #[] else #[.latexMath #[s]]
    | .latexMathDisplay chunks =>
      let s := String.join chunks.toList
      if s.isEmpty then #[] else #[.latexMathDisplay #[s]]

  private partial def normalizeInlines (xs : Array MD4Lean.Text) : Array MD4Lean.Text :=
    xs.foldl (init := #[]) fun acc x => (normalizeInline x).foldl (fun out y =>
      match out.back?, y with
      | some (.normal a), .normal b => out.pop.push (.normal (a ++ b))
      | _, _ => out.push y) acc
end

private def pushPos (xs : Array Nat) (pos : Nat) : Array Nat :=
  if xs.back? == some pos then xs else xs.push pos

private structure VisibleScan where
  text : String := ""
  boundaries : Array Nat := #[]
  uriStops : Array Nat := #[]

mutual
  private partial def collectVisibleInline : MD4Lean.Text → StateM VisibleScan Unit
    | .normal s => modify fun st => { st with text := st.text ++ s }
    | .br _ | .softbr _ => modify fun st => { st with text := st.text ++ "\n" }
    | .u xs => do
      modify fun st =>
        let pos := st.text.utf8ByteSize
        { st with boundaries := pushPos st.boundaries pos, uriStops := pushPos st.uriStops pos }
      for x in xs do collectVisibleInline x
      modify fun st => { st with uriStops := pushPos st.uriStops st.text.utf8ByteSize }
    | .em xs | .strong xs | .del xs => do
      modify fun st => { st with boundaries := pushPos st.boundaries st.text.utf8ByteSize }
      for x in xs do collectVisibleInline x
    | .code chunks | .latexMath chunks | .latexMathDisplay chunks =>
      modify fun st =>
        { st with
          boundaries := pushPos st.boundaries st.text.utf8ByteSize
          text := chunks.foldl (· ++ ·) st.text }
    | _ => pure ()
end

private def projectLeaf (leaf : String) (edits : Array TextEdit) : StateM (Nat × Nat) String := do
  let (leafStart, editIdx0) ← get
  let leafStop := leafStart + leaf.utf8ByteSize
  let mut idx := editIdx0
  while idx < edits.size && edits[idx]!.stop ≤ leafStart do
    idx := idx + 1
  let mut out := ""
  let mut cursor := leafStart
  let mut changed := false
  let mut scan := idx
  while scan < edits.size do
    let edit := edits[scan]!
    if edit.start ≥ leafStop then break
    changed := true
    if edit.start > cursor then
      out := out ++ String.Pos.Raw.extract leaf ⟨cursor - leafStart⟩ ⟨edit.start - leafStart⟩
    if leafStart ≤ edit.start && edit.start < leafStop then
      out := out ++ edit.replacement
    cursor := max cursor (min edit.stop leafStop)
    if edit.stop ≤ leafStop then
      scan := scan + 1
      idx := scan
    else break
  set (leafStop, idx)
  if !changed then return leaf
  if cursor < leafStop then
    out := out ++ String.Pos.Raw.extract leaf ⟨cursor - leafStart⟩ ⟨leaf.utf8ByteSize⟩
  return out

mutual
  private partial def projectInline (edits : Array TextEdit) :
      MD4Lean.Text → StateM (Nat × Nat) (Array MD4Lean.Text)
    | .normal s => do
      let projected ← projectLeaf s edits
      return if projected.isEmpty then #[] else #[.normal projected]
    | .br s => do modify fun (pos, idx) => (pos + 1, idx); return #[.br s]
    | .softbr s => do modify fun (pos, idx) => (pos + 1, idx); return #[.softbr s]
    | .u xs => projectInlines edits xs
    | .em xs => do
      let inner ← projectInlines edits xs
      return if inner.isEmpty then #[] else #[.em inner]
    | .strong xs => do
      let inner ← projectInlines edits xs
      return if inner.isEmpty then #[] else #[.strong inner]
    | .del xs => do
      let inner ← projectInlines edits xs
      return if inner.isEmpty then #[] else #[.del inner]
    | .code chunks => do
      let projected ← projectLeaf (String.join chunks.toList) edits
      return if projected.isEmpty then #[] else #[.code #[projected]]
    | .latexMath chunks => do
      let projected ← projectLeaf (String.join chunks.toList) edits
      return if projected.isEmpty then #[] else #[.latexMath #[projected]]
    | .latexMathDisplay chunks => do
      let projected ← projectLeaf (String.join chunks.toList) edits
      return if projected.isEmpty then #[] else #[.latexMathDisplay #[projected]]
    | _ => return #[]

  private partial def projectInlines (edits : Array TextEdit) (xs : Array MD4Lean.Text) :
      StateM (Nat × Nat) (Array MD4Lean.Text) := do
    let mut out : Array MD4Lean.Text := #[]
    for x in xs do
      for y in (← projectInline edits x) do
        out := pushMergedInline out y
    return out
end

private def sanitizeMarkdownInlines (xs : Array MD4Lean.Text) : Array MD4Lean.Text :=
  let normalized := normalizeInlines xs
  let (_, scan) := (normalized.forM collectVisibleInline).run {}
  let edits := findPathEdits scan.text scan.boundaries scan.uriStops
  ((projectInlines edits normalized).run (0, 0)).1

private def attrTextString (xs : Array MD4Lean.AttrText) : String :=
  xs.foldl (init := "") fun acc x => acc ++ match x with
    | .normal s => s
    | .entity e => Verso.Output.Html.decodeEntity? e |>.getD e
    | .nullchar => "\uFFFD"

mutual
  private partial def sanitizeMarkdownBlock? : MD4Lean.Block → Option MD4Lean.Block
    | .p xs =>
      let inner := sanitizeMarkdownInlines xs
      if inner.isEmpty then none else some (.p inner)
    | .header level xs =>
      let inner := sanitizeMarkdownInlines xs
      if inner.isEmpty then none else some (.header level inner)
    | .code info lang fence chunks =>
      let infoClean := sanitizeDiagnosticText (attrTextString info)
      let langClean := sanitizeDiagnosticText (attrTextString lang)
      let body := sanitizeDiagnosticText (String.join chunks.toList)
      some (.code (if infoClean.isEmpty then #[] else #[.normal infoClean])
        (if langClean.isEmpty then #[] else #[.normal langClean]) fence #[body])
    | .hr => some .hr
    | .ul tight mark items =>
      let cleaned := items.filterMap sanitizeMarkdownListItem?
      if cleaned.isEmpty then none else some (.ul tight mark cleaned)
    | .ol tight start mark items =>
      let cleaned := items.filterMap sanitizeMarkdownListItem?
      if cleaned.isEmpty then none else some (.ol tight start mark cleaned)
    | .blockquote bs =>
      let cleaned := bs.filterMap sanitizeMarkdownBlock?
      if cleaned.isEmpty then none else some (.blockquote cleaned)
    | .table .. | .html _ => none

  private partial def sanitizeMarkdownListItem? (item : MD4Lean.Li MD4Lean.Block) :
      Option (MD4Lean.Li MD4Lean.Block) :=
    let cleaned := item.contents.filterMap sanitizeMarkdownBlock?
    if cleaned.isEmpty then none else some { item with contents := cleaned }
end

/-- Parse untrusted hover Markdown with `MD4Lean` (CommonMark + strikethrough, raw HTML
disabled), drop untrusted link/image destinations and empty blocks, and strip host
filesystem paths across inline formatting, entity, and code boundaries in linear time. -/
public def Internal.parseSanitizedMarkdown? (text : String) : Option MD4Lean.Document :=
  (MD4Lean.parse (Internal.normalizeHoverText text) hoverMarkdownFlags).map fun doc =>
    { blocks := doc.blocks.filterMap sanitizeMarkdownBlock? }

private def escapeEditorMd (text : String) (atLineStart : Bool) : String × Bool := Id.run do
  let mut out := ""
  let mut copyStart : String.Pos.Raw := 0
  let mut changed := false
  let mut i : String.Pos.Raw := 0
  -- 0 = column 0, 1 = leading digits at column 0, 2 = past line start.
  let mut lineState : Nat := if atLineStart then 0 else 2
  while !i.atEnd text do
    let c := i.get text
    if lineState == 0 && (c == ' ' || c == '\t') then
      out := out ++ String.Pos.Raw.extract text copyStart i ++ (if c == ' ' then "&#32;" else "&#9;")
      i := i.next text
      copyStart := i
      changed := true
      lineState := 2
      continue
    let needEscape :=
      c == '\\' || c == '`' || c == '*' || c == '_' || c == '~' ||
      c == '[' || c == ']' || c == '<' || c == '>' || c == '!' || c == '#' || c == '&' ||
      (lineState == 0 && (c == '-' || c == '+' || c == '=')) ||
      (lineState == 1 && (c == '.' || c == ')'))
    if needEscape then
      out := out ++ String.Pos.Raw.extract text copyStart i ++ "\\"
      copyStart := i
      changed := true
    lineState := if c == '\n' then 0
      else if lineState == 0 then (if c.isDigit then 1 else 2)
      else if lineState == 1 && c.isDigit then 1
      else 2
    i := i.next text
  let result := if !changed then text else out ++ String.Pos.Raw.extract text copyStart text.rawEndPos
  return (result, lineState == 0)

private def renderCodeSpan (code : String) : String :=
  let ticks := String.ofList (List.replicate (maxBacktickRun code + 1) '`')
  let pad := !code.isEmpty &&
    (code.startsWith "`" || code.endsWith "`" ||
      (code.startsWith " " && code.endsWith " " && code.any (· != ' ')))
  if pad then ticks ++ " " ++ code ++ " " ++ ticks else ticks ++ code ++ ticks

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
    let first := String.Pos.Raw.get s 0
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

private partial def renderEditorInlinesM (xs : Array MD4Lean.Text) : StateM Bool String := do
  let mut out := ""
  for x in xs do
    match x with
    | .softbr _ | .br _ => out := encodeTrailingWhitespace out
    | _ => pure ()
    out := out ++ (← match x with
      | .normal s => do
        let (escaped, nextAtStart) := escapeEditorMd s (← get)
        set nextAtStart
        pure escaped
      | .br _ => set true; pure "  \n"
      | .softbr _ => set true; pure "\n"
      | .em ys => set false; let inner := encodeEdgeWhitespace (← renderEditorInlinesM ys); set false; pure ("*" ++ inner ++ "*")
      | .strong ys => set false; let inner := encodeEdgeWhitespace (← renderEditorInlinesM ys); set false; pure ("**" ++ inner ++ "**")
      | .del ys => set false; let inner := encodeEdgeWhitespace (← renderEditorInlinesM ys); set false; pure ("~~" ++ inner ++ "~~")
      | .code chunks | .latexMath chunks | .latexMathDisplay chunks =>
        set false; pure (renderCodeSpan (String.join chunks.toList))
      | _ => pure "")
  return out

private def renderEditorInlines (xs : Array MD4Lean.Text) : String :=
  encodeTrailingWhitespace ((renderEditorInlinesM xs).run' true)

private partial def renderEditorBlock : MD4Lean.Block → String
  | .p xs => renderEditorInlines xs
  | .header level xs =>
    String.ofList (List.replicate (min 6 (max 1 level)) '#') ++ " " ++ renderEditorInlines xs
  | .code info _ _ chunks =>
    Internal.formatFencedCodeBlock (attrTextString info) (String.join chunks.toList)
  | .hr => "---"
  | .ul tight mark items =>
    let sep := if tight then "\n" else "\n\n"
    let bullet := if mark == '+' || mark == '*' || mark == '-' then s!"{mark} " else "- "
    String.intercalate sep <| items.toList.map fun item =>
      prefixLines bullet "  " (String.intercalate sep (item.contents.toList.map renderEditorBlock))
  | .ol tight start mark items =>
    let sep := if tight then "\n" else "\n\n"
    let delim := if mark == ')' then ')' else '.'
    String.intercalate sep <| items.toList.mapIdx fun idx item =>
      let lead := s!"{start + idx}{delim} "
      let pad := String.ofList (List.replicate lead.length ' ')
      prefixLines lead pad (String.intercalate sep (item.contents.toList.map renderEditorBlock))
  | .blockquote bs =>
    prefixLines "> " "> " (String.intercalate "\n\n" (bs.toList.map renderEditorBlock))
  | .table .. | .html _ => ""

/-- Sanitize untrusted hover Markdown for live editor popups (stripping raw HTML,
link/image destinations, and cross-inline host paths), returning `none` when no visible
content remains. -/
public def Internal.sanitizeHoverMarkdown? (text : String) : Option String :=
  if text.trimAscii.isEmpty then none
  else match Internal.parseSanitizedMarkdown? text with
    | some doc =>
      if doc.blocks.isEmpty then none
      else some (String.intercalate "\n\n" (doc.blocks.toList.map renderEditorBlock))
    | none =>
      some (Internal.formatFencedCodeBlock "text"
        (sanitizeDiagnosticText (Internal.normalizeHoverText text)))

private def sanitizeHover (hover : Hover) : Hover :=
  if hover.format == "markdown" then
    { hover with text := (Internal.sanitizeHoverMarkdown? hover.text).getD "" }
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
`DefinitionTarget` coordinates. -/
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
