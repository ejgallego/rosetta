/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import Rosetta.Document
import MD4Lean
import Verso.Output.Html.Entities

namespace VersoRosetta
open Lean Rosetta

private def isPathBoundaryBefore : Option Char → Bool
  | none => true
  | some c =>
    c.isWhitespace || c == '"' || c == '\'' || c == '`' || c == '(' || c == '[' || c == '{' ||
    c == '<' || c == '=' || c == ',' || c == ';' || c == ':' || c == '“' || c == '‘' || c == '«'

private def isUriStop (c : Char) : Bool :=
  c.isWhitespace || c == '"' || c == '`' || c == '<' || c == '>' || c == '{' || c == '}' ||
  c == '”' || c == '’' || c == '»'

private def isUnquotedTokenStop (c : Char) : Bool :=
  isUriStop c || c == '\'' || c == ')' || c == ']' || c == ',' || c == ';'

private def isTrailingPunct (c : Char) : Bool :=
  c == ':' || c == '.' || c == ',' || c == ';'

private def peelTrailingPunct (raw : String) : String × String := Id.run do
  let mut stop := raw.rawEndPos
  while stop.byteIdx > 0 do
    let prev := stop.prev raw
    if isTrailingPunct (prev.get raw) then stop := prev
    else break
  return (String.Pos.Raw.extract raw 0 stop, String.Pos.Raw.extract raw stop raw.rawEndPos)

private def peelLineColSuffix (raw : String) : String × String := Id.run do
  let mut stop := raw.rawEndPos
  -- Peel up to two trailing `:<digits>` segments (e.g. `:1149:3` or `:1149`).
  for _ in [:2] do
    let mut p := stop
    while p.byteIdx > 0 do
      let prev := p.prev raw
      if (prev.get raw).isDigit then p := prev
      else break
    if p.byteIdx < stop.byteIdx && p.byteIdx > 0 then
      let colon := p.prev raw
      if colon.get raw == ':' && colon.byteIdx > 0 then
        stop := colon
      else break
    else break
  return (String.Pos.Raw.extract raw 0 stop, String.Pos.Raw.extract raw stop raw.rawEndPos)

private def hasAtLeastChar (text : String) (start stop : String.Pos.Raw) (target : Char)
    (needed : Nat) : Bool := Id.run do
  let mut count := 0
  let mut p := start
  while p < stop do
    if p.get text == target then
      count := count + 1
      if count ≥ needed then return true
    p := p.next text
  return false

private def peek? (text : String) (pos : String.Pos.Raw) : Option (Char × String.Pos.Raw) :=
  if pos.atEnd text then none else some (pos.get text, pos.next text)

private def isFileScheme (text : String) (start stop : String.Pos.Raw) : Bool :=
  stop.byteIdx - start.byteIdx == 4 &&
    (do
      let (c0, p) ← peek? text start; guard (c0.toLower == 'f')
      let (c1, p) ← peek? text p; guard (c1.toLower == 'i')
      let (c2, p) ← peek? text p; guard (c2.toLower == 'l')
      let (c3, _) ← peek? text p; guard (c3.toLower == 'e')).isSome

private def startsWithNonFileUriAt (text : String) (start : String.Pos.Raw)
    (limitByte? : Option Nat := none) : Bool := Id.run do
  let some (first, next) := peek? text start | return false
  if !first.isAlpha then return false
  let mut j := next
  let mut schemeLen := 1
  while !j.atEnd text do
    if limitByte?.any (fun limit => j.byteIdx ≥ limit) then return false
    let c := j.get text
    if c.isAlpha || c.isDigit || c == '+' || c == '.' || c == '-' then
      j := j.next text
      schemeLen := schemeLen + 1
    else break
  if schemeLen < 2 then return false
  if limitByte?.any (fun limit => j.byteIdx + 3 > limit) then return false
  return (do
    let (c0, p) ← peek? text j; guard (c0 == ':')
    let (c1, p) ← peek? text p; guard (c1 == '/')
    let (c2, _) ← peek? text p; guard (c2 == '/')).isSome &&
    !isFileScheme text start j

private def startsWithFileUriAt (text : String) (start : String.Pos.Raw) : Bool :=
  (do
    let (c0, p) ← peek? text start; guard (c0.toLower == 'f')
    let (c1, p) ← peek? text p; guard (c1.toLower == 'i')
    let (c2, p) ← peek? text p; guard (c2.toLower == 'l')
    let (c3, p) ← peek? text p; guard (c3.toLower == 'e')
    let (c4, p) ← peek? text p; guard (c4 == ':')
    let (c5, _) ← peek? text p; guard (c5 == '/')).isSome

private def startsWithWindowsPathAt (text : String) (start : String.Pos.Raw) : Bool :=
  (do
    let (c0, p) ← peek? text start; guard c0.isAlpha
    let (c1, p) ← peek? text p; guard (c1 == ':')
    let (c2, _) ← peek? text p; guard (c2 == '\\' || c2 == '/')).isSome

private def startsWithUncPathAt (text : String) (start : String.Pos.Raw) : Bool :=
  (do
    let (c0, p) ← peek? text start; guard (c0 == '\\')
    let (c1, p) ← peek? text p; guard (c1 == '\\')
    let (c2, _) ← peek? text p; guard (c2 != '\\' && !isUnquotedTokenStop c2)).isSome

private def startsWithSlashUncPathAt (text : String) (start : String.Pos.Raw) : Bool :=
  (do
    let (c0, p) ← peek? text start; guard (c0 == '/')
    let (c1, p) ← peek? text p; guard (c1 == '/')
    let (c2, _) ← peek? text p; guard (c2 != '/' && !isUnquotedTokenStop c2)).isSome

private def startsWithUnixPathAt (text : String) (start : String.Pos.Raw) : Bool :=
  (do
    let (c0, p) ← peek? text start; guard (c0 == '/')
    let (c1, _) ← peek? text p; guard (c1 != '/' && !isUnquotedTokenStop c1)).isSome

private def scanUriEnd (text : String) (start : String.Pos.Raw) (prev? : Option Char)
    (uriStopByte? : Option Nat := none) : String.Pos.Raw := Id.run do
  let mut j := start
  let mut parenDepth := 0
  let mut bracketDepth := 0
  while !j.atEnd text do
    if uriStopByte?.any (fun limit => j.byteIdx ≥ limit) then break
    let c := j.get text
    if isUriStop c then break
    if c == '(' then parenDepth := parenDepth + 1
    else if c == ')' then
      if parenDepth > 0 then parenDepth := parenDepth - 1
      else break
    else if c == '[' then bracketDepth := bracketDepth + 1
    else if c == ']' then
      if bracketDepth > 0 then bracketDepth := bracketDepth - 1
      else break
    else if c == '\'' && prev? == some '\'' then break
    j := j.next text
  return j

private def isQuoteMissCached (misses : Array (Char × Nat)) (q : Char) (pos : Nat) : Bool :=
  misses.any fun (ch, lineEnd) => ch == q && pos < lineEnd

private def cacheQuoteMiss (misses : Array (Char × Nat)) (q : Char) (lineEnd : Nat) :
    Array (Char × Nat) :=
  match misses.findIdx? (fun (ch, _) => ch == q) with
  | some idx => misses.set! idx (q, lineEnd)
  | none => misses.push (q, lineEnd)

private def scanTokenEnd (text : String) (start : String.Pos.Raw) (quotedWith : Option Char)
    (quoteMisses : Array (Char × Nat)) : String.Pos.Raw × Array (Char × Nat) := Id.run do
  let mut misses := quoteMisses
  if let some q := quotedWith then
    -- If a matching quote appears on the same line, treat the quoted span as one token
    -- so host paths containing spaces are sanitized cleanly. Cache failed line scans per
    -- quote character so repeated unclosed quotes on one line remain O(n).
    if !isQuoteMissCached misses q start.byteIdx then
      let mut k := start
      while !k.atEnd text do
        let c := k.get text
        if c == '\n' || c == '\r' then break
        if c == q then return (k, misses)
        k := k.next text
      misses := cacheQuoteMiss misses q k.byteIdx
  let mut j := start
  while !j.atEnd text && !isUnquotedTokenStop (j.get text) do
    j := j.next text
  return (j, misses)

private structure TextEdit where
  start : Nat
  stop : Nat
  replacement : String
deriving Inhabited

private def addPathEdits (edits : Array TextEdit) (tokenStart tokenStop : Nat)
    (token : String) (isUri : Bool) : Array TextEdit := Id.run do
  let (withoutPunct, trailingPunct) := peelTrailingPunct token
  let (core, lineCol) := peelLineColSuffix withoutPunct
  let editStop := tokenStop - trailingPunct.utf8ByteSize
  -- Strip query/fragment only for URIs; `#` and `?` are valid filename characters on disk.
  let mut coreEnd := core.rawEndPos
  if isUri then
    let mut p : String.Pos.Raw := 0
    while !p.atEnd core do
      let c := p.get core
      if c == '#' || c == '?' then
        coreEnd := p
        break
      p := p.next core
  if coreEnd.byteIdx == 0 ||
      (let last := (coreEnd.prev core).get core; last == '/' || last == '\\') then
    return edits.push { start := tokenStart, stop := editStop, replacement := "<path>" ++ lineCol }
  -- Delete only the directory prefix (and any URI query/fragment) so inline formatting
  -- on the retained basename (e.g. `/home/alice/**Book.lean**:12`) is preserved.
  let mut basePos := coreEnd
  while basePos.byteIdx > 0 do
    let prev := basePos.prev core
    let c := prev.get core
    if c == '/' || c == '\\' then break
    basePos := prev
  let mut out := edits
  if basePos.byteIdx > 0 then
    out := out.push { start := tokenStart, stop := tokenStart + basePos.byteIdx, replacement := "" }
  if coreEnd.byteIdx < core.utf8ByteSize then
    out := out.push {
      start := tokenStart + coreEnd.byteIdx
      stop := tokenStart + core.utf8ByteSize
      replacement := "" }
  return out

private def findPathEdits (text : String) (extraBoundaries : Array Nat := #[])
    (uriStops : Array Nat := #[]) : Array TextEdit := Id.run do
  let mut edits : Array TextEdit := #[]
  let mut quoteMisses : Array (Char × Nat) := #[]
  let mut i : String.Pos.Raw := 0
  let mut prev? : Option Char := none
  let mut bIdx := 0
  let mut uIdx := 0
  while !i.atEnd text do
    while bIdx < extraBoundaries.size && extraBoundaries[bIdx]! < i.byteIdx do
      bIdx := bIdx + 1
    while uIdx < uriStops.size && uriStops[uIdx]! ≤ i.byteIdx do
      uIdx := uIdx + 1
    let atExtraBoundary := bIdx < extraBoundaries.size && extraBoundaries[bIdx]! == i.byteIdx
    let nextBoundary? :=
      let nextIdx := if atExtraBoundary then bIdx + 1 else bIdx
      extraBoundaries[nextIdx]?
    let nextUriStop? := uriStops[uIdx]?
    if atExtraBoundary || isPathBoundaryBefore prev? then
      if startsWithNonFileUriAt text i nextBoundary? then
        let stop := scanUriEnd text i prev? nextUriStop?
        let stoppedAtLabelEdge := nextUriStop?.any (fun limit => stop.byteIdx == limit)
        prev? := if stoppedAtLabelEdge then none
          else if stop > i then some ((stop.prev text).get text) else prev?
        i := stop
        continue
      let quoted? := match prev? with
        | some '"' => some '"'
        | some '\'' => some '\''
        | some '`' => some '`'
        | some '“' => some '”'
        | some '‘' => some '’'
        | some '«' => some '»'
        | _ => none
      let (matched?, nextMisses) :=
        if startsWithFileUriAt text i then
          let (stop, misses) := scanTokenEnd text i quoted? quoteMisses
          (some (stop, true), misses)
        else if startsWithWindowsPathAt text i then
          let (stop, misses) := scanTokenEnd text i quoted? quoteMisses
          (some (stop, false), misses)
        else if startsWithUncPathAt text i then
          let (stop, misses) := scanTokenEnd text i quoted? quoteMisses
          (if hasAtLeastChar text i stop '\\' 3 then some (stop, false) else none, misses)
        else if startsWithSlashUncPathAt text i then
          let (stop, misses) := scanTokenEnd text i quoted? quoteMisses
          (if hasAtLeastChar text i stop '/' 3 then some (stop, false) else none, misses)
        else if startsWithUnixPathAt text i then
          let (stop, misses) := scanTokenEnd text i quoted? quoteMisses
          (if hasAtLeastChar text i stop '/' 2 then some (stop, false) else none, misses)
        else (none, quoteMisses)
      quoteMisses := nextMisses
      if let some (stop, isUri) := matched? then
        let token := String.Pos.Raw.extract text i stop
        edits := addPathEdits edits i.byteIdx stop.byteIdx token isUri
        prev? := if stop > i then some ((stop.prev text).get text) else prev?
        i := stop
        continue
    prev? := some (i.get text)
    i := i.next text
  return edits

private def applyTextEdits (text : String) (edits : Array TextEdit) : String := Id.run do
  if edits.isEmpty then return text
  let mut out := ""
  let mut copyStart := 0
  for edit in edits do
    out := out ++ String.Pos.Raw.extract text ⟨copyStart⟩ ⟨edit.start⟩ ++ edit.replacement
    copyStart := edit.stop
  return out ++ String.Pos.Raw.extract text ⟨copyStart⟩ text.rawEndPos

/-- Strip host filesystem paths (`file:` URIs, multi-segment Unix absolute paths,
Windows drive paths, and Windows UNC paths, including quoted or backtick-quoted spans)
from plain-text diagnostics, hovers, and feature-failure messages, preserving basenames
and `:line[:col]` suffixes. -/
def sanitizeDiagnosticText (text : String) : String :=
  applyTextEdits text (findPathEdits text)

-- Keep raw HTML disabled; also omit MD_FLAG_TABLES because pinned MD4Lean aborts on header-only tables.
private def hoverMarkdownFlags : UInt32 :=
  MD4Lean.MD_FLAG_NOHTML ||| MD4Lean.MD_FLAG_STRIKETHROUGH

private def pushMergedNormal (out : Array MD4Lean.Text) (y : MD4Lean.Text) :
    Array MD4Lean.Text :=
  match out.back?, y with
  | some (.normal a), .normal b => out.pop.push (.normal (a ++ b))
  | _, _ => out.push y

-- Coalesce adjacent identical inline wrappers (e.g. `_one_*two*`, adjacent code spans after
-- empty-link stripping) after path detection so CommonMark serialization never collides
-- neighboring delimiters while original span boundaries remain visible during detection.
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

private partial def mergeFormattedInlines (xs : Array MD4Lean.Text) : Array MD4Lean.Text :=
  xs.foldl (init := #[]) fun acc x =>
    match x with
    | .u ys => (mergeFormattedInlines ys).foldl pushMergedInline acc
    | .em ys => pushMergedInline acc (.em (mergeFormattedInlines ys))
    | .strong ys => pushMergedInline acc (.strong (mergeFormattedInlines ys))
    | .del ys => pushMergedInline acc (.del (mergeFormattedInlines ys))
    | other => pushMergedInline acc other

mutual
  -- Drop untrusted link/image destinations immediately, wrapping labels in `.u` until
  -- after path detection so adjacent labels (e.g. `[open](url)[/home/a/B.lean](url)`)
  -- retain their start boundary during detection.
  private partial def normalizeInline : MD4Lean.Text → Array MD4Lean.Text
    | .normal s => if s.isEmpty then #[] else #[.normal s]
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
    xs.foldl (init := #[]) fun acc x =>
      (normalizeInline x).foldl pushMergedNormal acc
end

private def pushBoundary (boundaries : Array Nat) (offset : Nat) : Array Nat :=
  if boundaries.back? == some offset then boundaries else boundaries.push offset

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
        { st with
          boundaries := pushBoundary st.boundaries pos
          uriStops := pushBoundary st.uriStops pos }
      collectVisibleInlines xs
      modify fun st => { st with uriStops := pushBoundary st.uriStops st.text.utf8ByteSize }
    | .em xs | .strong xs | .del xs => do
      modify fun st => { st with boundaries := pushBoundary st.boundaries st.text.utf8ByteSize }
      collectVisibleInlines xs
    | .code chunks | .latexMath chunks | .latexMathDisplay chunks =>
      modify fun st =>
        { st with
          boundaries := pushBoundary st.boundaries st.text.utf8ByteSize
          text := chunks.foldl (· ++ ·) st.text }
    | _ => pure ()

  private partial def collectVisibleInlines (xs : Array MD4Lean.Text) :
      StateM VisibleScan Unit :=
    for x in xs do collectVisibleInline x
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
  -- Project all edits computed from one linear pass over the visible inline text onto
  -- each leaf in a single traversal of the AST, flattening temporary `.u` label wrappers.
  private partial def projectInline (edits : Array TextEdit) :
      MD4Lean.Text → StateM (Nat × Nat) (Array MD4Lean.Text)
    | .normal s => do
      let projected ← projectLeaf s edits
      return if projected.isEmpty then #[] else #[.normal projected]
    | .br s => do
      modify fun (pos, idx) => (pos + 1, idx)
      return #[.br s]
    | .softbr s => do
      modify fun (pos, idx) => (pos + 1, idx)
      return #[.softbr s]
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
  let (_, scan) := (collectVisibleInlines normalized).run {}
  let edits := findPathEdits scan.text scan.boundaries scan.uriStops
  if edits.isEmpty then mergeFormattedInlines normalized
  else ((projectInlines edits normalized).run (0, 0)).1

private def attrTextString (xs : Array MD4Lean.AttrText) : String :=
  xs.foldl (init := "") fun acc x => acc ++ match x with
    | .normal s => s
    | .entity e => Verso.Output.Html.decodeEntity? e |>.getD e
    | .nullchar => "\uFFFD"

private def sanitizeAttrTexts (xs : Array MD4Lean.AttrText) : Array MD4Lean.AttrText :=
  let cleaned := sanitizeDiagnosticText (attrTextString xs)
  if cleaned.isEmpty then #[] else #[.normal cleaned]

mutual
  private partial def sanitizeMarkdownBlock : MD4Lean.Block → MD4Lean.Block
    | .p xs => .p (sanitizeMarkdownInlines xs)
    | .header level xs => .header level (sanitizeMarkdownInlines xs)
    | .code info lang fence chunks =>
      .code (sanitizeAttrTexts info) (sanitizeAttrTexts lang) fence
        #[sanitizeDiagnosticText (String.join chunks.toList)]
    | .hr => .hr
    | .ul tight mark items => .ul tight mark (items.map sanitizeMarkdownListItem)
    | .ol tight start mark items => .ol tight start mark (items.map sanitizeMarkdownListItem)
    | .blockquote bs => .blockquote (bs.map sanitizeMarkdownBlock)
    | .table .. | .html _ => .html #[]

  private partial def sanitizeMarkdownListItem (item : MD4Lean.Li MD4Lean.Block) :
      MD4Lean.Li MD4Lean.Block :=
    { item with contents := item.contents.map sanitizeMarkdownBlock }
end

private def normalizeHoverText (text : String) : String :=
  -- Replace U+0000 before calling MD4Lean: CommonMark maps NUL to U+FFFD,
  -- and pinned MD4Lean mishandles NUL inside code blocks and code spans.
  text.replace "\r\n" "\n" |>.replace "\r" "\n" |>.replace "\x00" "\uFFFD"

/-- Parse untrusted hover Markdown with `MD4Lean` (CommonMark + strikethrough, raw HTML
disabled), drop untrusted link/image targets, and strip host filesystem paths across
inline formatting, entity, and code boundaries in linear time. Shared by HTML rendering
and bundle sanitization. -/
def parseSanitizedMarkdown? (text : String) : Option MD4Lean.Document :=
  (MD4Lean.parse (normalizeHoverText text) hoverMarkdownFlags).map fun doc =>
    { blocks := doc.blocks.map sanitizeMarkdownBlock }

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

private def renderMarkdownCodeBlock (info : Array MD4Lean.AttrText) (body : String) : String :=
  let body := if body.endsWith "\n" then (body.dropEnd 1).copy else body
  let fence := String.ofList (List.replicate (max 3 (maxBacktickRun body + 1)) '`')
  let info := (attrTextString info).replace "`" "" |>.replace "\n" " " |>.trimAscii.copy
  let header := if info.isEmpty then fence else fence ++ info
  header ++ "\n" ++ body ++ "\n" ++ fence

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
      | none => sanitizeDiagnosticText (normalizeHoverText hover.text)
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
and failure text in a request snapshot, preserving `request` and structured
`DefinitionTarget` coordinates. Markdown hovers are normalized via `MD4Lean` (dropping
untrusted link/image targets) before re-serializing sanitized CommonMark. -/
def sanitizeSnapshot (snapshot : RequestSnapshot) : RequestSnapshot :=
  { snapshot with
    tokens := sanitizeOutcome id snapshot.tokens
    diagnostics := snapshot.diagnostics.map sanitizeDiagnostic
    queries := snapshot.queries.map sanitizeQuery }

/-- Strip host filesystem paths from diagnostic (including `relatedInformation`), hover,
and failure text in a standalone snapshot. -/
def sanitizeSourceSnapshot (snapshot : SourceSnapshot) : SourceSnapshot :=
  { snapshot with
    tokens := sanitizeOutcome id snapshot.tokens
    diagnostics := snapshot.diagnostics.map sanitizeDiagnostic
    queries := snapshot.queries.map sanitizeQuery }

/-- Strip host filesystem paths from context coverage text and generated context
diagnostics (including `relatedInformation`). -/
def sanitizeContextObservation (context : ContextObservation) : ContextObservation :=
  { context with
    diagnosticCoverage := sanitizeDiagnosticText context.diagnosticCoverage
    generatedDiagnostics := context.generatedDiagnostics.map sanitizeDiagnostic }

/-- Strip host filesystem paths from diagnostic, hover, and failure text across a bundle,
preserving request identity, source origins, and structured `DefinitionTarget` coordinates. -/
def sanitizeBundle (bundle : Bundle) : Bundle :=
  { bundle with
    requests := bundle.requests.map sanitizeSnapshot
    contexts := bundle.contexts.map sanitizeContextObservation }

end VersoRosetta
