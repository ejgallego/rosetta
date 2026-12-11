/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import VersoRosetta.PathSanitize
public import MD4Lean
import all VersoRosetta.PathSanitize
import Verso.Output.Html.Entities

namespace VersoRosetta
open Internal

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

private def Internal.attrTextString (xs : Array MD4Lean.AttrText) : String :=
  xs.foldl (init := "") fun acc x => acc ++ match x with
    | .normal s => s
    | .entity e => Verso.Output.Html.decodeEntity? e |>.getD e
    | .nullchar => "\uFFFD"

private def sanitizeAttrTexts (xs : Array MD4Lean.AttrText) : Array MD4Lean.AttrText :=
  let cleaned := sanitizeDiagnosticText (Internal.attrTextString xs)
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

private def Internal.normalizeHoverText (text : String) : String :=
  -- Replace U+0000 before calling MD4Lean: CommonMark maps NUL to U+FFFD,
  -- and pinned MD4Lean mishandles NUL inside code blocks and code spans.
  text.replace "\r\n" "\n" |>.replace "\r" "\n" |>.replace "\x00" "\uFFFD"

/-- Parse untrusted hover Markdown with `MD4Lean` (CommonMark + strikethrough, raw HTML
disabled), drop untrusted link/image targets, and strip host filesystem paths across
inline formatting, entity, and code boundaries in linear time. Shared by HTML rendering
and bundle sanitization. -/
public def parseSanitizedMarkdown? (text : String) : Option MD4Lean.Document :=
  (MD4Lean.parse (Internal.normalizeHoverText text) hoverMarkdownFlags).map fun doc =>
    { blocks := doc.blocks.map sanitizeMarkdownBlock }

end VersoRosetta
