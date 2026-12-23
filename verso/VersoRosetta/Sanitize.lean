/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Document
public import VersoRosetta.PathSanitize
public import MD4Lean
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
  -- after redaction so adjacent link labels keep separate boundaries during scanning.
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

private def lastChar? (s : String) : Option Char :=
  if s.isEmpty then none else some ((s.rawEndPos.prev s).get s)

mutual
  private partial def unwrapAndMergeInline (redactPaths : Bool) :
      MD4Lean.Text → StateM (Option Char) (Array MD4Lean.Text)
    | .normal s => do
      let prev? ← get
      let out := if redactPaths then sanitizePathText s (initialPrev? := prev?) else s
      if let some c := lastChar? s then set (some c)
      return if out.isEmpty then #[] else #[.normal out]
    | .br s => do set (none : Option Char); return #[.br s]
    | .softbr s => do set (none : Option Char); return #[.softbr s]
    | .u xs => do
      set (none : Option Char)
      let inner ← unwrapAndMergeInlines redactPaths xs
      set (none : Option Char)
      return inner
    | .em xs => do
      set (none : Option Char)
      let inner ← unwrapAndMergeInlines redactPaths xs
      return if inner.isEmpty then #[] else #[.em inner]
    | .strong xs => do
      set (none : Option Char)
      let inner ← unwrapAndMergeInlines redactPaths xs
      return if inner.isEmpty then #[] else #[.strong inner]
    | .del xs => do
      set (none : Option Char)
      let inner ← unwrapAndMergeInlines redactPaths xs
      return if inner.isEmpty then #[] else #[.del inner]
    | .code chunks => do
      let raw := String.join chunks.toList
      let out := if redactPaths then sanitizeCodeSpanText raw else raw
      set (none : Option Char)
      return if out.isEmpty then #[] else #[.code #[out]]
    | .latexMath chunks => do
      let raw := String.join chunks.toList
      let out := if redactPaths then sanitizeDiagnosticText raw else raw
      set (none : Option Char)
      return if out.isEmpty then #[] else #[.latexMath #[out]]
    | .latexMathDisplay chunks => do
      let raw := String.join chunks.toList
      let out := if redactPaths then sanitizeDiagnosticText raw else raw
      set (none : Option Char)
      return if out.isEmpty then #[] else #[.latexMathDisplay #[out]]
    | _ => return #[]

  private partial def unwrapAndMergeInlines (redactPaths : Bool) (xs : Array MD4Lean.Text) :
      StateM (Option Char) (Array MD4Lean.Text) := do
    let mut out : Array MD4Lean.Text := #[]
    for x in xs do
      for y in (← unwrapAndMergeInline redactPaths x) do
        out := pushMergedInline out y
    return out
end

private def pushPos (xs : Array Nat) (pos : Nat) : Array Nat :=
  if xs.back? == some pos then xs else xs.push pos

private structure LineScan where
  text : String := ""
  boundaries : Array Nat := #[]
  uriStops : Array Nat := #[]
  codeSpans : Array (Nat × Nat) := #[]
  hasNestedBreak : Bool := false

mutual
  private partial def collectLineScan : MD4Lean.Text → StateM LineScan Unit
    | .normal s => modify fun st => { st with text := st.text ++ s }
    | .br _ | .softbr _ => modify fun st => { st with text := st.text ++ "\n", hasNestedBreak := true }
    | .u xs => do
      modify fun st =>
        let pos := st.text.utf8ByteSize
        { st with boundaries := pushPos st.boundaries pos, uriStops := pushPos st.uriStops pos }
      for x in xs do collectLineScan x
      modify fun st =>
        let pos := st.text.utf8ByteSize
        { st with boundaries := pushPos st.boundaries pos, uriStops := pushPos st.uriStops pos }
    | .em xs | .strong xs | .del xs => do
      modify fun st => { st with boundaries := pushPos st.boundaries st.text.utf8ByteSize }
      for x in xs do collectLineScan x
    | .code chunks =>
      modify fun st =>
        let start := st.text.utf8ByteSize
        let chunkText := chunks.foldl (· ++ ·) ""
        let stop := start + chunkText.utf8ByteSize
        let (csStart, csStop) := trimAsciiSpaceSpan chunkText start
        { st with
          text := st.text ++ chunkText
          boundaries := pushPos (pushPos st.boundaries start) stop
          uriStops := pushPos (pushPos st.uriStops start) stop
          codeSpans := if csStart < csStop then st.codeSpans.push (csStart, csStop) else st.codeSpans }
    | .latexMath chunks | .latexMathDisplay chunks =>
      modify fun st =>
        let start := st.text.utf8ByteSize
        let chunkText := chunks.foldl (· ++ ·) ""
        let stop := start + chunkText.utf8ByteSize
        { st with
          text := st.text ++ chunkText
          boundaries := pushPos (pushPos st.boundaries start) stop
          uriStops := pushPos (pushPos st.uriStops start) stop }
    | _ => pure ()
end

private partial def flattenPlainText (xs : Array MD4Lean.Text) : String :=
  xs.foldl (init := "") fun acc x => acc ++ match x with
    | .normal s => s
    | .br _ | .softbr _ => "\n"
    | .u ys | .em ys | .strong ys | .del ys => flattenPlainText ys
    | .code chunks | .latexMath chunks | .latexMathDisplay chunks => String.join chunks.toList
    | _ => ""

mutual
  /-- Push inline wrappers down across nested `.br`/`.softbr` nodes so break-separated
  segments can be sanitized independently without losing line breaks when one segment
  falls back to flattened plain text. -/
  private partial def splitNestedBreaksInline : MD4Lean.Text → Array MD4Lean.Text
    | .em xs => wrapBreakSegments .em (splitNestedBreaks xs)
    | .strong xs => wrapBreakSegments .strong (splitNestedBreaks xs)
    | .del xs => wrapBreakSegments .del (splitNestedBreaks xs)
    | .u xs => wrapBreakSegments .u (splitNestedBreaks xs)
    | other => #[other]

  private partial def wrapBreakSegments (wrap : Array MD4Lean.Text → MD4Lean.Text)
      (xs : Array MD4Lean.Text) : Array MD4Lean.Text := Id.run do
    let mut out : Array MD4Lean.Text := #[]
    let mut seg : Array MD4Lean.Text := #[]
    for x in xs do
      match x with
      | .br _ | .softbr _ =>
        if !seg.isEmpty then
          out := out.push (wrap seg)
          seg := #[]
        out := out.push x
      | other => seg := seg.push other
    if !seg.isEmpty then
      out := out.push (wrap seg)
    return out

  private partial def splitNestedBreaks (xs : Array MD4Lean.Text) : Array MD4Lean.Text :=
    xs.foldl (init := #[]) fun acc x => acc ++ splitNestedBreaksInline x
end

mutual
  /-- Redact one line of normalized inlines using the flattened scan as the
  authoritative redaction result. Preserves inline formatting iff per-leaf
  redaction produces the exact same visible text as `flatClean`; otherwise
  splits any nested line breaks first (so breaks and unaffected lines keep their
  semantics) and falls back to sanitized plain text for affected segments. -/
  private partial def sanitizeMarkdownLine (line : Array MD4Lean.Text) (allowBreakSplit : Bool) :
      Array MD4Lean.Text :=
    let (_, scan) := (line.forM collectLineScan).run {}
    let flatClean := sanitizePathText scan.text scan.boundaries scan.uriStops scan.codeSpans
    if flatClean == scan.text then
      (unwrapAndMergeInlines (redactPaths := false) line).run' none
    else
      let redacted := (unwrapAndMergeInlines (redactPaths := true) line).run' none
      if flattenPlainText redacted == flatClean then
        redacted
      else if allowBreakSplit && scan.hasNestedBreak then
        sanitizeMarkdownLines (splitNestedBreaks line) (allowBreakSplit := false)
      else if flatClean.isEmpty then #[]
      else #[.normal flatClean]

  private partial def sanitizeMarkdownLines (xs : Array MD4Lean.Text) (allowBreakSplit : Bool) :
      Array MD4Lean.Text := Id.run do
    -- Split at top-level `.br`/`.softbr` boundaries so a cross-inline path on one
    -- line never flattens formatting on unrelated lines of the same paragraph.
    let mut out : Array MD4Lean.Text := #[]
    let mut line : Array MD4Lean.Text := #[]
    for x in xs do
      match x with
      | .br _ | .softbr _ =>
        for y in sanitizeMarkdownLine line allowBreakSplit do
          out := pushMergedInline out y
        line := #[]
        out := out.push x
      | other => line := line.push other
    for y in sanitizeMarkdownLine line allowBreakSplit do
      out := pushMergedInline out y
    return out
end

private def sanitizeMarkdownInlines (xs : Array MD4Lean.Text) (redactPaths : Bool) :
    Array MD4Lean.Text :=
  let normalized := normalizeInlines xs
  if !redactPaths then
    (unwrapAndMergeInlines (redactPaths := false) normalized).run' none
  else
    sanitizeMarkdownLines normalized (allowBreakSplit := true)

private def attrTextString (xs : Array MD4Lean.AttrText) : String :=
  xs.foldl (init := "") fun acc x => acc ++ match x with
    | .normal s => s
    | .entity e => Verso.Output.Html.decodeEntity? e |>.getD e
    | .nullchar => "\uFFFD"

/-- Whether `block` ends with an open paragraph that would absorb a following plain
line (or non-`1` ordered list marker) via CommonMark lazy continuation without a blank line. -/
private partial def endsWithParagraph : MD4Lean.Block → Bool
  | .p _ => true
  | .blockquote bs => bs.back?.any endsWithParagraph
  | .ul _ _ items | .ol _ _ _ items =>
    items.back?.any fun item => item.contents.back?.any endsWithParagraph
  | _ => false

private def needsBlankSep : MD4Lean.Block → MD4Lean.Block → Bool
  | .blockquote _, .blockquote _ => true
  | prev, .p _ => endsWithParagraph prev
  | prev, .ol _ start _ _ => start != 1 && endsWithParagraph prev
  | _, _ => false

private def itemNeedsBlankSep (item : MD4Lean.Li MD4Lean.Block) : Bool := Id.run do
  for idx in [:item.contents.size] do
    if h : idx + 1 < item.contents.size then
      if needsBlankSep item.contents[idx]! item.contents[idx + 1] then
        return true
  return false

private def normalizeListTight (tight : Bool) (items : Array (MD4Lean.Li MD4Lean.Block)) : Bool :=
  if items.any itemNeedsBlankSep then false
  else tight || (items.size < 2 && items.all (·.contents.size < 2))

mutual
  private partial def sanitizeMarkdownBlock? (redactPaths : Bool) :
      MD4Lean.Block → Option MD4Lean.Block
    | .p xs =>
      let inner := sanitizeMarkdownInlines xs redactPaths
      if inner.isEmpty then none else some (.p inner)
    | .header level xs =>
      let inner := sanitizeMarkdownInlines xs redactPaths
      if inner.isEmpty then none else some (.header level inner)
    | .code info lang fence chunks =>
      let rawInfo := attrTextString info
      let rawLang := attrTextString lang
      let rawBody := String.join chunks.toList
      let infoClean := if redactPaths then sanitizeDiagnosticText rawInfo else rawInfo
      let langClean := if redactPaths then sanitizeDiagnosticText rawLang else rawLang
      let body := if redactPaths then sanitizeDiagnosticText rawBody else rawBody
      some (.code (if infoClean.isEmpty then #[] else #[.normal infoClean])
        (if langClean.isEmpty then #[] else #[.normal langClean]) fence #[body])
    | .hr => some .hr
    | .ul tight mark items =>
      let cleaned := items.filterMap (sanitizeMarkdownListItem? redactPaths)
      if cleaned.isEmpty then none
      else some (.ul (normalizeListTight tight cleaned) mark cleaned)
    | .ol tight start mark items =>
      let cleaned := items.filterMap (sanitizeMarkdownListItem? redactPaths)
      if cleaned.isEmpty then none
      else some (.ol (normalizeListTight tight cleaned) start mark cleaned)
    | .blockquote bs =>
      let cleaned := bs.filterMap (sanitizeMarkdownBlock? redactPaths)
      if cleaned.isEmpty then none else some (.blockquote cleaned)
    | .table .. | .html _ => none

  private partial def sanitizeMarkdownListItem? (redactPaths : Bool)
      (item : MD4Lean.Li MD4Lean.Block) : Option (MD4Lean.Li MD4Lean.Block) :=
    let cleaned := item.contents.filterMap (sanitizeMarkdownBlock? redactPaths)
    if cleaned.isEmpty then none else some { item with contents := cleaned }
end

/-- Parse untrusted hover Markdown with `MD4Lean` (CommonMark + strikethrough, raw HTML
disabled) and drop untrusted link/image destinations and empty blocks. When
`redactPaths` is `true` (default, for published exports and projected snapshots), also
strips host filesystem paths (flattening only inline lines where a path crosses an inline
boundary); when `false` (trusted local live hover), preserves local filesystem paths while
retaining HTML/link/entity safety. -/
public def Internal.parseSanitizedMarkdown? (text : String) (redactPaths : Bool := true) :
    Option MD4Lean.Document :=
  (MD4Lean.parse (Internal.normalizeHoverText text) hoverMarkdownFlags).map fun doc =>
    { blocks := doc.blocks.filterMap (sanitizeMarkdownBlock? redactPaths) }

private def escapeEditorMd (text : String) (atLineStart : Bool) : String × Bool := Id.run do
  let mut out := ""
  let mut copyStart : String.Pos.Raw := 0
  let mut changed := false
  let mut i : String.Pos.Raw := 0
  -- 0 = column 0, 1 = leading digits at column 0, 2 = past line start.
  let mut lineState : Nat := if atLineStart then 0 else 2
  while !i.atEnd text do
    let c := i.get text
    if c == '\n' || c == '\r' then
      out := out ++ String.Pos.Raw.extract text copyStart i ++ (if c == '\n' then "&#10;" else "&#13;")
      i := i.next text
      copyStart := i
      changed := true
      lineState := 2
      continue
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

private def isAsciiPunct (c : Char) : Bool :=
  let n := c.toNat
  (0x21 ≤ n && n ≤ 0x2F) || (0x3A ≤ n && n ≤ 0x40) ||
  (0x5B ≤ n && n ≤ 0x60) || (0x7B ≤ n && n ≤ 0x7E)

private def isSafeFlankChar (c : Char) : Bool :=
  isCommonMarkWhitespace c || isAsciiPunct c

private def isNonAlnumEdge (c : Char) : Bool :=
  !(c.isAlpha || c.isDigit)

private def encodeTrailingNonFlank (s : String) : String :=
  if s.isEmpty then s else
    let lastPos := s.rawEndPos.prev s
    let last := lastPos.get s
    if isSafeFlankChar last then s
    else String.Pos.Raw.extract s 0 lastPos ++ encodeCharEntity last

private def encodeLeadingNonFlank (s : String) : String :=
  if s.isEmpty then s else
    let first := String.Pos.Raw.get s 0
    if isSafeFlankChar first then s
    else encodeCharEntity first ++ String.Pos.Raw.extract s (String.Pos.Raw.next s 0) s.rawEndPos

private structure InlineRenderState where
  atLineStart : Bool := true
  needPunctNext : Bool := false

private partial def renderEditorInlinesM (xs : Array MD4Lean.Text) :
    StateM InlineRenderState String := do
  let mut out := ""
  for x in xs do
    match x with
    | .softbr _ | .br _ => out := encodeTrailingWhitespace out
    | _ => pure ()
    match x with
    | .normal s =>
      let st ← get
      let (escaped, nextAtStart) := escapeEditorMd s st.atLineStart
      let piece := if st.needPunctNext then encodeLeadingNonFlank escaped else escaped
      set (InlineRenderState.mk nextAtStart (if piece.isEmpty then st.needPunctNext else false))
      out := out ++ piece
    | .br _ =>
      set (InlineRenderState.mk true false)
      out := out ++ "  \n"
    | .softbr _ =>
      set (InlineRenderState.mk true false)
      out := out ++ "\n"
    | .em ys | .strong ys | .del ys =>
      let delim := match x with | .em _ => "*" | .strong _ => "**" | _ => "~~"
      let isDel := x matches .del _
      set (InlineRenderState.mk false false)
      let inner := encodeEdgeWhitespace (← renderEditorInlinesM ys)
      let startsNonAlnum := isDel || (!inner.isEmpty && isNonAlnumEdge (String.Pos.Raw.get inner 0))
      let endsNonAlnum := isDel || (!inner.isEmpty && isNonAlnumEdge ((inner.rawEndPos.prev inner).get inner))
      if startsNonAlnum then
        out := encodeTrailingNonFlank out
      set (InlineRenderState.mk false endsNonAlnum)
      out := out ++ delim ++ inner ++ delim
    | .code chunks | .latexMath chunks | .latexMathDisplay chunks =>
      set (InlineRenderState.mk false false)
      out := out ++ renderCodeSpan (String.join chunks.toList)
    | _ => pure ()
  return out

private def renderEditorInlines (xs : Array MD4Lean.Text) : String :=
  encodeTrailingWhitespace ((renderEditorInlinesM xs).run' {})

private def chooseUlMark (mark : Char) (prevListMark? : Option Char) : Char :=
  let preferred := if mark == '+' || mark == '*' || mark == '-' then mark else '-'
  if prevListMark? == some preferred then
    if preferred == '-' then '*' else '-'
  else preferred

private def chooseOlDelim (mark : Char) (prevListMark? : Option Char) : Char :=
  let preferred := if mark == ')' then ')' else '.'
  if prevListMark? == some preferred then
    if preferred == '.' then ')' else '.'
  else preferred

mutual
  private partial def renderEditorBlocks (blocks : Array MD4Lean.Block) (sep : String := "\n\n") : String := Id.run do
    let mut parts : Array String := #[]
    let mut prevListMark? : Option Char := none
    for block in blocks do
      match block with
      | .ul tight mark items =>
        let bulletChar := chooseUlMark mark prevListMark?
        prevListMark? := some bulletChar
        let itemSep := if tight then "\n" else "\n\n"
        let rendered := String.intercalate itemSep <| items.toList.map fun item =>
          prefixLines s!"{bulletChar} " "  " (renderEditorBlocks item.contents itemSep)
        parts := parts.push rendered
      | .ol tight start mark items =>
        let delim := chooseOlDelim mark prevListMark?
        prevListMark? := some delim
        let itemSep := if tight then "\n" else "\n\n"
        let rendered := String.intercalate itemSep <| items.toList.mapIdx fun idx item =>
          let lead := s!"{min (start + idx) 999999999}{delim} "
          let pad := String.ofList (List.replicate lead.length ' ')
          prefixLines lead pad (renderEditorBlocks item.contents itemSep)
        parts := parts.push rendered
      | other =>
        prevListMark? := none
        let rendered := renderEditorBlock other
        unless rendered.isEmpty do
          parts := parts.push rendered
    return String.intercalate sep parts.toList

  private partial def renderEditorBlock : MD4Lean.Block → String
    | .p xs => renderEditorInlines xs
    | .header level xs =>
      String.ofList (List.replicate (min 6 (max 1 level)) '#') ++ " " ++ renderEditorInlines xs
    | .code info _ _ chunks =>
      Internal.formatFencedCodeBlock (attrTextString info) (String.join chunks.toList)
    | .hr => "***"
    | .ul .. | .ol .. => ""
    | .blockquote bs =>
      prefixLines "> " "> " (renderEditorBlocks bs)
    | .table .. | .html _ => ""
end

/-- Sanitize untrusted hover Markdown for editor popups and bundle export (stripping
raw HTML and link/image destinations, and stripping host filesystem paths when
`redactPaths` is `true`), returning `none` when no visible content remains. -/
public def Internal.sanitizeHoverMarkdown? (text : String) (redactPaths : Bool := true) :
    Option String :=
  if text.trimAscii.isEmpty then none
  else match Internal.parseSanitizedMarkdown? text redactPaths with
    | some doc =>
      if doc.blocks.isEmpty then none
      else some (renderEditorBlocks doc.blocks)
    | none =>
      let normalized := Internal.normalizeHoverText text
      let body := if redactPaths then sanitizeDiagnosticText normalized else normalized
      some (Internal.formatFencedCodeBlock "text" body)

private def sanitizeHover (hover : Hover) : Hover :=
  if hover.format == "markdown" then
    { hover with text := (Internal.sanitizeHoverMarkdown? hover.text (redactPaths := true)).getD "" }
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
