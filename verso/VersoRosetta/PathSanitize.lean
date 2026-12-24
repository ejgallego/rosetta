/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

import Std.Data.HashMap

namespace VersoRosetta

namespace Internal

private def isPathBoundaryBefore : Option Char → Bool
  | none => true
  | some c =>
    c.isWhitespace || c == '"' || c == '\'' || c == '`' ||
    c == '(' || c == '[' || c == '{' || c == '<' || c == '=' ||
    c == ',' || c == ';' || c == ':' || c == '“' || c == '‘' || c == '«'

private def isUriStop (c : Char) : Bool :=
  c.isWhitespace || c == '"' || c == '`' || c == '<' || c == '>' || c == '{' || c == '}' ||
  c == '”' || c == '’' || c == '»'

private def isUnquotedTokenStop (c : Char) : Bool :=
  isUriStop c || c == '\'' || c == ')' || c == ']' || c == ',' || c == ';'

private def isSeparator (c : Char) : Bool := c == '/' || c == '\\'

private def pathBasename (text : String) : String :=
  (text.takeEndWhile (!isSeparator ·)).copy

private def stripUriQueryFragment (text : String) : String :=
  (text.takeWhile fun c => c != '?' && c != '#').copy

-- Display accepts raw Unicode and non-local authorities. Rosetta.localFileUriPath?
-- intentionally has a stricter contract for opening files.
private def hexNibble? (b : UInt8) : Option UInt8 :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b - 0x30)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b - 0x41 + 10)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b - 0x61 + 10)
  else none

private def percentDecodeUtf8? (text : String) : Option String := Id.run do
  let bytes := text.toUTF8
  let mut out := ByteArray.emptyWithCapacity bytes.size
  let mut i := 0
  while i < bytes.size do
    let b := bytes[i]!
    if b == 0x25 && i + 2 < bytes.size then
      if let (some hi, some lo) := (hexNibble? bytes[i + 1]!, hexNibble? bytes[i + 2]!) then
        out := out.push ((hi <<< 4) ||| lo)
        i := i + 3
        continue
    out := out.push b
    i := i + 1
  return String.fromUTF8? out

/-- Extract a safe, path-sanitized filename from a `file:` URI (ignoring non-`file:`
schemes and raw non-URI strings). Strips query/fragment and authority (`//host`),
UTF-8 percent-decodes `%XX` sequences *before* splitting on `/` and `\` so encoded
separators (including Windows `%5C` paths on Linux) cannot smuggle host directory
segments, and rejects empty, `.`, `..`, `:`-containing basenames, invalid UTF-8, and
C0/DEL/C1 control characters. -/
def sanitizedFileUriBasename? (raw : String) : Option String := do
  guard ((raw.take 5).copy.toLower == "file:")
  let rest := stripUriQueryFragment (raw.drop 5).copy
  let uriPath ← if let some afterSlashes := rest.dropPrefix? "//" then
      let tail := afterSlashes.dropWhile (fun c => c != '/' && c != '\\')
      guard (!tail.isEmpty)
      pure tail.copy
    else pure rest
  let decoded ← percentDecodeUtf8? uriPath
  let base := pathBasename decoded
  guard (!base.isEmpty && base != "." && base != ".." && !base.contains ':')
  guard (!base.any fun c => c.toNat < 0x20 || (0x7f ≤ c.toNat && c.toNat ≤ 0x9f))
  return base

private def peelLineColSuffix (text : String) : String × String := Id.run do
  let mut path := text.toSlice
  for _ in [:2] do
    let rest := path.dropEndWhile Char.isDigit
    if rest.utf8ByteSize == path.utf8ByteSize || !rest.endsWith ':' then break
    path := rest.dropEnd 1
  return (path.copy, String.Pos.Raw.extract text ⟨path.utf8ByteSize⟩ text.rawEndPos)

private def isFileUri (s : String.Slice) : Bool :=
  s.front.toLower == 'f' && (s.take 5).copy.toLower == "file:" &&
    ((s.drop 5).startsWith '/' || (s.drop 5).startsWith '\\' || (s.drop 5).startsWith '%')

private def isDrivePath (s : String.Slice) : Bool :=
  s.front.isAlpha && ((s.drop 1).startsWith ":/" || (s.drop 1).startsWith ":\\")

private def startsPath (s : String.Slice) : Bool :=
  s.startsWith '/' || s.startsWith "\\\\" || isDrivePath s || isFileUri s

private def isOtherUri (s : String.Slice) : Bool :=
  s.front.isAlpha && !isDrivePath s && !isFileUri s &&
    (s.dropWhile fun c => c.isAlphanum || c == '+' || c == '.' || c == '-').startsWith "://"

-- Only shorten recognizable absolute paths. In particular, keep division,
-- single-segment names, Isabelle escapes and relative paths verbatim.
private def shorten (token : String) : String := Id.run do
  let core := token.dropEndWhile fun (c : Char) => ".:,;!?".contains c
  let suffix := String.Pos.Raw.extract token ⟨core.utf8ByteSize⟩ token.rawEndPos
  let (path, loc) := peelLineColSuffix core.copy
  if isFileUri path.toSlice then
    let (uri, innerLoc) := peelLineColSuffix (stripUriQueryFragment path)
    return (sanitizedFileUriBasename? uri).getD "<path>" ++ innerLoc ++ loc ++ suffix
  unless isDrivePath path.toSlice do
    let rest := path.dropWhile isSeparator
    if rest.isEmpty || isUnquotedTokenStop rest.front || !rest.any isSeparator then return token
  let base := pathBasename path
  return (if base.isEmpty then "<path>" else base) ++ loc ++ suffix

private def closingQuote? : Option Char → Option Char
  | some '“' => some '”'
  | some '‘' => some '’'
  | some '«' => some '»'
  | some c => if c == '"' || c == '\'' || c == '`' then some c else none
  | none => none

/-- Visible text from Lean Markdown. Byte offsets identify formatting edges and
code spans for path shortening. No Markdown syntax is parsed here. -/
structure VisibleText where
  text : String := ""
  boundaries : Array Nat := #[]
  uriStops : Array Nat := #[]
  codeSpans : Array (Nat × Nat) := #[]

-- Inline code can contain spaces in a filename or several separate arguments.
-- A new absolute path or URL starts another argument.
private def pathEnd (input : VisibleText) (start : String.Pos.Raw) (spanIdx : Nat) :
    String.Pos.Raw := Id.run do
  let s := input.text
  let uri := isFileUri (s.sliceFrom (s.pos! start))
  let mut query := false
  let mut idx := spanIdx
  let mut p := start
  while !p.atEnd s do
    while idx < input.codeSpans.size && input.codeSpans[idx]!.2 ≤ p.byteIdx do
      idx := idx + 1
    let c := p.get s
    if c == '\n' || c == '\r' then break
    if idx < input.codeSpans.size && input.codeSpans[idx]!.1 ≤ p.byteIdx then
      if uri && (c == '?' || c == '#') then query := true
      if query && c.isWhitespace then break
      if !query && c != ':' && isPathBoundaryBefore (some c) then
        let rest := (s.sliceFrom (s.pos! (p.next s))).dropWhile fun c => c == ' ' || c == '\t'
        if !rest.isEmpty && (startsPath rest || isOtherUri rest) then break
        p := ⟨s.utf8ByteSize - rest.utf8ByteSize⟩
        continue
    else if isUnquotedTokenStop c then break
    p := p.next s
  return p

/-- Best-effort display shortening, shared by plain text and visible Markdown.
All cursors advance in UTF-8 bytes. Never interpret markup in a diagnostic. -/
def VisibleText.shortenPaths (input : VisibleText) : String := Id.run do
  let s := input.text
  let mut out := ""
  let mut copied : String.Pos.Raw := 0
  let mut p : String.Pos.Raw := 0
  let mut boundary := 0
  let mut stop := 0
  let mut span := 0
  -- An unmatched quote only needs one lookahead per quote kind per line.
  let mut misses : Std.HashMap Char Nat := {}
  while !p.atEnd s do
    while boundary < input.boundaries.size && input.boundaries[boundary]! < p.byteIdx do
      boundary := boundary + 1
    let prev := if p == 0 then none else some ((p.prev s).get s)
    if isPathBoundaryBefore prev || input.boundaries[boundary]? == some p.byteIdx then
      let rest := s.sliceFrom (s.pos! p)
      if startsPath rest then
        while span < input.codeSpans.size && input.codeSpans[span]!.2 ≤ p.byteIdx do
          span := span + 1
        let mut last := p
        if let some quote := closingQuote? prev then
          if misses.getD quote 0 ≤ p.byteIdx then
            let body := rest.takeWhile fun c => c != quote && c != '\n' && c != '\r'
            let endPos := p.offsetBy ⟨body.utf8ByteSize⟩
            if endPos.get? s == some quote then last := endPos
            else misses := misses.insert quote endPos.byteIdx
        if last == p then last := pathEnd input p span
        let token := String.Pos.Raw.extract s p last
        let replacement := shorten token
        if replacement != token then
          out := out ++ String.Pos.Raw.extract s copied p ++ replacement
          copied := last
        p := last
        continue
      -- Never join the preceding word to a scheme across a formatting edge.
      while boundary < input.boundaries.size && input.boundaries[boundary]! ≤ p.byteIdx do
        boundary := boundary + 1
      let next := input.boundaries[boundary]?.getD s.utf8ByteSize
      if isOtherUri (s.slice! (s.pos! p) (s.pos! ⟨next⟩)) then
        while stop < input.uriStops.size && input.uriStops[stop]! ≤ p.byteIdx do
          stop := stop + 1
        let limit := input.uriStops[stop]?.getD s.utf8ByteSize
        while p.byteIdx < limit && !isUriStop (p.get s) do p := p.next s
        continue
    p := p.next s
  return if copied == 0 then s else out ++ String.Pos.Raw.extract s copied s.rawEndPos

end Internal

/-- Shorten recognizable filesystem paths in human-readable text for display.
This heuristic does not remove secrets or make arbitrary text safe to publish. -/
public def sanitizeDiagnosticText (text : String) : String :=
  Internal.VisibleText.shortenPaths { text }

end VersoRosetta
