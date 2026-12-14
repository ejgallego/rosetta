/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

namespace VersoRosetta

namespace Internal

public structure TextEdit where
  start : Nat
  stop : Nat
  replacement : String
deriving Inhabited, Repr, BEq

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

private def isTrailingPunct (c : Char) : Bool :=
  c == ':' || c == '.' || c == ',' || c == ';' || c == '!' || c == '?'

private def peelTrailingPunct (raw : String) : String × String := Id.run do
  let mut stop := raw.rawEndPos
  while stop.byteIdx > 0 do
    let prev := stop.prev raw
    if isTrailingPunct (prev.get raw) then stop := prev
    else break
  return (String.Pos.Raw.extract raw 0 stop, String.Pos.Raw.extract raw stop raw.rawEndPos)

private def peelLineColPos (text : String) (floor stop : String.Pos.Raw) : String.Pos.Raw := Id.run do
  let mut p := stop
  -- Peel up to two trailing `:<digits>` segments (e.g. `:1149:3` or `:1149`) above `floor`.
  for _ in [:2] do
    let mut q := p
    while q > floor do
      let prev := q.prev text
      if (prev.get text).isDigit then q := prev
      else break
    if q < p && q > floor then
      let colon := q.prev text
      if colon.get text == ':' && colon > floor then
        p := colon
      else break
    else break
  return p

private def peelLineColSuffix (raw : String) : String × String :=
  let stop := peelLineColPos raw 0 raw.rawEndPos
  (String.Pos.Raw.extract raw 0 stop, String.Pos.Raw.extract raw stop raw.rawEndPos)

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
    let (c5, p) ← peek? text p
    if c5 == '/' || c5 == '\\' then pure ()
    else do
      -- Also match percent-encoded leading separators (`file:%2F...`, `file:%5C...`).
      guard (c5 == '%')
      let (h1, p) ← peek? text p
      let (h2, _) ← peek? text p
      guard ((h1 == '2' && h2.toLower == 'f') || (h1 == '5' && h2.toLower == 'c'))).isSome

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

private def startsWithAnyPathAt (text : String) (start : String.Pos.Raw) : Bool :=
  startsWithFileUriAt text start || startsWithWindowsPathAt text start ||
  startsWithUncPathAt text start || startsWithSlashUncPathAt text start ||
  startsWithUnixPathAt text start

private def scanUriEnd (text : String) (start : String.Pos.Raw) (prev? : Option Char)
    (limitByte? : Option Nat := none) : String.Pos.Raw := Id.run do
  let mut j := start
  let mut parenDepth := 0
  let mut bracketDepth := 0
  while !j.atEnd text do
    if let some limit := limitByte? then
      if j.byteIdx ≥ limit then break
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

private def stripUriQueryFragment (text : String) : String := Id.run do
  let mut p : String.Pos.Raw := 0
  while !p.atEnd text do
    let c := p.get text
    if c == '?' || c == '#' then
      return String.Pos.Raw.extract text 0 p
    p := p.next text
  return text

private def pathBasename (text : String) : String := Id.run do
  let mut basePos := text.rawEndPos
  while basePos.byteIdx > 0 do
    let prev := basePos.prev text
    let c := prev.get text
    if c == '/' || c == '\\' then break
    basePos := prev
  return String.Pos.Raw.extract text basePos text.rawEndPos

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
public def sanitizedFileUriBasename? (raw : String) : Option String := do
  guard ((raw.take 5).copy.toLower == "file:")
  let rest := stripUriQueryFragment (raw.drop 5).copy
  let uriPath ← if let some afterSlashes := rest.dropPrefix? "//" then
      -- Skip authority (`//host/path` or `///path`); an authority with no path yields none.
      let tail := afterSlashes.dropWhile (fun c => c != '/' && c != '\\')
      guard (!tail.isEmpty)
      pure tail.copy
    else pure rest
  let decoded ← percentDecodeUtf8? uriPath
  let base := pathBasename decoded
  guard (!base.isEmpty && base != "." && base != ".." && !base.contains ':')
  guard (!base.any fun c => c.toNat < 0x20 || (0x7f ≤ c.toNat && c.toNat ≤ 0x9f))
  return base

/-- Return the byte offset in `core` immediately after the last path separator (raw `/`
or `\`, or percent-encoded `%2F`/`%5C`) in the URI path of a `file:` URI, matching
`sanitizedFileUriBasename?`. -/
private def rawFileUriBasenameStart (core : String) : Nat := Id.run do
  let bytes := core.toUTF8
  let mut j := min 5 bytes.size
  -- Skip authority (`//host`) up to the first raw `/` or `\`, matching `sanitizedFileUriBasename?`.
  if j + 1 < bytes.size && bytes[j]! == 0x2f && bytes[j + 1]! == 0x2f then
    j := j + 2
    while j < bytes.size && bytes[j]! != 0x2f && bytes[j]! != 0x5c do
      j := j + 1
  let mut baseStart := j
  while j < bytes.size do
    let b := bytes[j]!
    if b == 0x2f || b == 0x5c then
      j := j + 1
      baseStart := j
    else if b == 0x25 && j + 2 < bytes.size then
      if let (some hi, some lo) := (hexNibble? bytes[j + 1]!, hexNibble? bytes[j + 2]!) then
        let decoded := (hi <<< 4) ||| lo
        if decoded == 0x2f || decoded == 0x5c then
          j := j + 3
          baseStart := j
          continue
      j := j + 1
    else
      j := j + 1
  return baseStart

private def utf8SeqLen (lead : UInt8) : Nat :=
  if lead < 0x80 then 1
  else if 0xC2 ≤ lead && lead ≤ 0xDF then 2
  else if 0xE0 ≤ lead && lead ≤ 0xEF then 3
  else if 0xF0 ≤ lead && lead ≤ 0xF4 then 4
  else 0

/-- Compute per-UTF-8-character decode edits for `%XX` sequences inside `rawBase` (starting at
`baseOffset`) so adjacent percent escapes across inline boundaries (e.g.
``file:///home/alice/Book%20`%4Eame.lean`:12``) keep each decoded character in its own span.
Returns a fresh local array so callers' accumulated edits stay uniquely owned (O(n)). -/
private def computePercentDecodeEdits (baseOffset : Nat) (rawBase base : String) :
    Array TextEdit := Id.run do
  let bytes := rawBase.toUTF8
  let mut localEdits : Array TextEdit := #[]
  let mut j := 0
  while j < bytes.size do
    if bytes[j]! == 0x25 && j + 2 < bytes.size then
      if let (some hi0, some lo0) := (hexNibble? bytes[j + 1]!, hexNibble? bytes[j + 2]!) then
        let b0 := (hi0 <<< 4) ||| lo0
        let need := utf8SeqLen b0
        if need == 0 then
          return #[{ start := baseOffset, stop := baseOffset + rawBase.utf8ByteSize, replacement := base }]
        let runStart := j
        let mut decoded := ByteArray.emptyWithCapacity need |>.push b0
        j := j + 3
        while decoded.size < need && j + 2 < bytes.size && bytes[j]! == 0x25 do
          if let (some hi, some lo) := (hexNibble? bytes[j + 1]!, hexNibble? bytes[j + 2]!) then
            decoded := decoded.push ((hi <<< 4) ||| lo)
            j := j + 3
          else break
        if decoded.size == need then
          if let some s := String.fromUTF8? decoded then
            localEdits := localEdits.push { start := baseOffset + runStart, stop := baseOffset + j, replacement := s }
            continue
        return #[{ start := baseOffset, stop := baseOffset + rawBase.utf8ByteSize, replacement := base }]
    j := j + 1
  return localEdits

/-- Append minimal non-overlapping redaction edits relative to `tokenStart`. Deletes
the directory/scheme prefix (and any URI query/fragment) separately from per-character
basename percent-decoding so inline formatting on retained basenames (including partially
styled percent-encoded ones like ``file:///home/alice/Book%20`%4Eame.lean`:12``) is preserved.
When `delimMatch?` is `some (closeEnd, outerQueryStart?)`, reuses the exact closing-delimiter
and outer-metadata offsets identified by `findPathEdits`. -/
private def addPathEdits (edits : Array TextEdit) (tokenStart : Nat) (token : String)
    (isUri : Bool) (delimMatch? : Option (Nat × Option Nat) := none) : Array TextEdit := Id.run do
  let (withoutPunct, _) := peelTrailingPunct token
  let (withoutClose, outerQueryStart?) := match delimMatch? with
    | some (closeEnd, outerQ?) =>
      (String.Pos.Raw.extract token 0 ⟨min closeEnd token.utf8ByteSize⟩, outerQ?)
    | none => (withoutPunct, none)
  let mut out := edits
  if isUri then
    let (beforeLineCol, _) := peelLineColSuffix withoutClose
    let stripped := stripUriQueryFragment beforeLineCol
    let (core, _) := peelLineColSuffix stripped
    match sanitizedFileUriBasename? core with
    | some base =>
      let rawBaseStart := rawFileUriBasenameStart core
      if rawBaseStart > 0 && rawBaseStart < core.utf8ByteSize then
        out := out.push { start := tokenStart, stop := tokenStart + rawBaseStart, replacement := "" }
        let rawBase := String.Pos.Raw.extract core ⟨rawBaseStart⟩ core.rawEndPos
        if rawBase != base then
          for edit in computePercentDecodeEdits (tokenStart + rawBaseStart) rawBase base do
            out := out.push edit
      else
        out := out.push { start := tokenStart, stop := tokenStart + core.utf8ByteSize, replacement := base }
    | none =>
      out := out.push { start := tokenStart, stop := tokenStart + core.utf8ByteSize, replacement := "<path>" }
    if stripped.utf8ByteSize < beforeLineCol.utf8ByteSize then
      out := out.push {
        start := tokenStart + stripped.utf8ByteSize
        stop := tokenStart + beforeLineCol.utf8ByteSize
        replacement := "" }
    if let some qStart := outerQueryStart? then
      let (outerBeforeLineCol, _) := peelLineColSuffix withoutPunct
      if qStart < outerBeforeLineCol.utf8ByteSize then
        out := out.push {
          start := tokenStart + qStart
          stop := tokenStart + outerBeforeLineCol.utf8ByteSize
          replacement := "" }
    return out
  else
    let (core, _) := peelLineColSuffix withoutClose
    let base := pathBasename core
    if base.isEmpty then
      return out.push { start := tokenStart, stop := tokenStart + core.utf8ByteSize, replacement := "<path>" }
    else
      let prefixLen := core.utf8ByteSize - base.utf8ByteSize
      if prefixLen == 0 then return out
      else return out.push { start := tokenStart, stop := tokenStart + prefixLen, replacement := "" }

private def classifyPathSpan? (text : String) (start stop : String.Pos.Raw) : Option Bool :=
  if startsWithFileUriAt text start then some true
  else if startsWithWindowsPathAt text start then some false
  else if startsWithUncPathAt text start then
    if hasAtLeastChar text start stop '\\' 3 then some false else none
  else if startsWithSlashUncPathAt text start then
    if hasAtLeastChar text start stop '/' 3 then some false else none
  else if startsWithUnixPathAt text start then
    if hasAtLeastChar text start stop '/' 2 then some false else none
  else none

private def scanSpanEnd (text : String) (start : String.Pos.Raw) (spanEnd : Nat) : String.Pos.Raw := Id.run do
  let limit := min spanEnd text.utf8ByteSize
  let mut k := start
  while k.byteIdx < limit do
    let c := k.get text
    if c == '\n' || c == '\r' then return k
    k := k.next text
  -- If the path continues past the closing code-span boundary without a token stop
  -- (e.g. `` `/tmp`/Book.lean:12 `` or `` `/home/alice`/Book.lean ``), keep scanning
  -- unquoted path components across inline boundaries.
  while !k.atEnd text && !isUnquotedTokenStop (k.get text) do
    k := k.next text
  return k

private def matchPathAt (text : String) (start : String.Pos.Raw) (quoted? : Option Char)
    (quotedSpanEnd? : Option Nat) (quoteMisses : Array (Char × Nat)) :
    Option (String.Pos.Raw × Bool) × Array (Char × Nat) :=
  if startsWithAnyPathAt text start then
    let (stop, misses) := match quotedSpanEnd? with
      | some spanEnd => (scanSpanEnd text start spanEnd, quoteMisses)
      | none => scanTokenEnd text start quoted? quoteMisses
    ((classifyPathSpan? text start stop).map (stop, ·), misses)
  else (none, quoteMisses)

private structure TrailDelim where
  char : Char := '\x00'
  count : Nat := 0
  before? : Option Char := none
  closePos : String.Pos.Raw := 0

private def trailDelimInfo (text : String) (floor stop : String.Pos.Raw) : TrailDelim := Id.run do
  let mut p := stop
  while p > floor do
    let prev := p.prev text
    if isTrailingPunct (prev.get text) then p := prev else break
  p := peelLineColPos text floor p
  if p > floor then
    let tc := (p.prev text).get text
    if tc == '*' || tc == '_' || tc == '~' then
      let mut q := p
      let mut cnt := 0
      while q > floor do
        let prev := q.prev text
        if prev.get text == tc then
          q := prev
          cnt := cnt + 1
        else break
      return {
        char := tc
        count := cnt
        before? := if q > floor then some ((q.prev text).get text) else none
        closePos := q }
  return {}

/-- Compute sorted, non-overlapping path redaction edits in one linear pass over `text`.
Optional sorted `extraBoundaries` mark additional byte offsets (such as Markdown inline
span openings) where path tokens may begin, `uriStops` bound non-`file:` URIs from
swallowing adjacent inline spans, and sorted disjoint `quotedSpans` mark delimited spans
(such as Markdown inline code spans whose backticks were stripped by parsing) that behave
like single-line quoted path tokens when a path starts at the span opening. -/
public def findPathEdits (text : String) (extraBoundaries : Array Nat := #[])
    (uriStops : Array Nat := #[]) (quotedSpans : Array (Nat × Nat) := #[]) : Array TextEdit := Id.run do
  let mut edits : Array TextEdit := #[]
  let mut quoteMisses : Array (Char × Nat) := #[]
  let mut delimRunChar : Char := '\x00'
  let mut delimRunEnd : String.Pos.Raw := 0
  let mut unquotedCacheEnd : String.Pos.Raw := 0
  let mut unquotedTrail : TrailDelim := {}
  let mut uriHashCacheEnd : String.Pos.Raw := 0
  let mut uriHashHasMatch : Bool := false
  let mut uriHashTrail : TrailDelim := {}
  let mut uriQueryCacheEnd : String.Pos.Raw := 0
  let mut uriQueryHasMatch : Bool := false
  let mut uriQueryTrail : TrailDelim := {}
  let mut boundaryIdx := 0
  let mut stopIdx := 0
  let mut quotedSpanIdx := 0
  let mut i : String.Pos.Raw := 0
  let mut prev? : Option Char := none
  while !i.atEnd text do
    while boundaryIdx < extraBoundaries.size && extraBoundaries[boundaryIdx]! < i.byteIdx do
      boundaryIdx := boundaryIdx + 1
    while quotedSpanIdx < quotedSpans.size && quotedSpans[quotedSpanIdx]!.1 < i.byteIdx do
      quotedSpanIdx := quotedSpanIdx + 1
    let atExtraBoundary :=
      boundaryIdx < extraBoundaries.size && extraBoundaries[boundaryIdx]! == i.byteIdx
    let quotedSpanEnd? : Option Nat :=
      if quotedSpanIdx < quotedSpans.size && quotedSpans[quotedSpanIdx]!.1 == i.byteIdx then
        some quotedSpans[quotedSpanIdx]!.2
      else none
    let nextBoundary? :=
      let nextIdx := if atExtraBoundary then boundaryIdx + 1 else boundaryIdx
      extraBoundaries[nextIdx]?
    if isPathBoundaryBefore prev? || atExtraBoundary then
      -- Recognize Markdown emphasis/strikethrough openers (`*path*`, `**path**`, `_path_`,
      -- `__path__`, `~~path~~`) only when the opener starts at a boundary, the scanned path
      -- token ends with a matching closer of the same length (optionally followed by
      -- `:line[:col]` and, for `file:` URIs, `?query`/`#fragment`), and a `*` closer is not
      -- a trailing glob segment (`**/fixtures/*`, `**/fixtures/**`). Cache delimiter runs
      -- and unquoted token endings so repeated inline boundaries remain strictly O(n).
      let ch := i.get text
      if ch == '*' || ch == '_' || ch == '~' then
        let u : String.Pos.Raw := if ch == delimRunChar && i < delimRunEnd then
            delimRunEnd
          else Id.run do
            let mut k := i
            while !k.atEnd text && k.get text == ch do
              k := k.next text
            return k
        if !(ch == delimRunChar && i < delimRunEnd) then
          delimRunChar := ch
          delimRunEnd := u
        let openCount := u.byteIdx - i.byteIdx
        let minCount := if ch == '~' then 2 else 1
        if openCount ≥ minCount && !u.atEnd text && startsWithAnyPathAt text u then
          if u ≥ unquotedCacheEnd then
            let mut stop := u
            while !stop.atEnd text && !isUnquotedTokenStop (stop.get text) do
              stop := stop.next text
            unquotedCacheEnd := stop
            unquotedTrail := trailDelimInfo text u stop
          let isFileUri := startsWithFileUriAt text u
          let matchTrail (t : TrailDelim) (outerQ? : Option Nat) : Option (Nat × Option Nat) :=
            -- Only raw paths (not explicit `file:` URIs) can end with a `*` glob segment.
            let isGlobTail := ch == '*' && !isFileUri && (t.before? == some '/' || t.before? == some '\\')
            if ch == t.char && openCount == t.count && !isGlobTail && t.closePos ≥ u then
              some (t.closePos.byteIdx - u.byteIdx, outerQ?)
            else none
          let mut delimMatch? : Option (Nat × Option Nat) := none
          if isFileUri then
            -- Match the earliest valid closing delimiter first (CommonMark leftmost rule):
            -- before `?query`, then before `#fragment`, and only then at the token end.
            if u ≥ uriQueryCacheEnd then
              let mut q := u
              while q < unquotedCacheEnd do
                let c := q.get text
                if c == '?' || c == '#' then break
                q := q.next text
              uriQueryCacheEnd := q
              if q < unquotedCacheEnd then
                uriQueryHasMatch := true
                uriQueryTrail := trailDelimInfo text u q
              else
                uriQueryHasMatch := false
                uriQueryTrail := {}
            if uriQueryHasMatch then
              delimMatch? := matchTrail uriQueryTrail (some (uriQueryCacheEnd.byteIdx - u.byteIdx))
            if delimMatch?.isNone then
              if u ≥ uriHashCacheEnd then
                let mut q := u
                while q < unquotedCacheEnd && q.get text != '#' do
                  q := q.next text
                uriHashCacheEnd := q
                if q < unquotedCacheEnd then
                  uriHashHasMatch := true
                  uriHashTrail := trailDelimInfo text u q
                else
                  uriHashHasMatch := false
                  uriHashTrail := {}
              if uriHashHasMatch then
                delimMatch? := matchTrail uriHashTrail (some (uriHashCacheEnd.byteIdx - u.byteIdx))
          if delimMatch?.isNone then
            delimMatch? := matchTrail unquotedTrail none
          if let some dm := delimMatch? then
            let stop := unquotedCacheEnd
            if let some isUri := classifyPathSpan? text u stop then
              let token := String.Pos.Raw.extract text u stop
              edits := addPathEdits edits u.byteIdx token isUri (some dm)
              prev? := if stop > u then some ((stop.prev text).get text) else prev?
              i := stop
              continue
      if startsWithNonFileUriAt text i nextBoundary? then
        while stopIdx < uriStops.size && uriStops[stopIdx]! ≤ i.byteIdx do
          stopIdx := stopIdx + 1
        let limit? := uriStops[stopIdx]?
        let stop := scanUriEnd text i prev? limit?
        let stoppedAtEdge := limit?.any (fun limit => stop.byteIdx == limit)
        prev? := if stoppedAtEdge then none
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
      let (matched?, nextMisses) := matchPathAt text i quoted? quotedSpanEnd? quoteMisses
      quoteMisses := nextMisses
      if let some (stop, isUri) := matched? then
        let token := String.Pos.Raw.extract text i stop
        edits := addPathEdits edits i.byteIdx token isUri
        prev? := if stop > i then some ((stop.prev text).get text) else prev?
        i := stop
        continue
    prev? := some (i.get text)
    i := i.next text
  return edits

private def applyTextEdits (text : String) (edits : Array TextEdit) : String := Id.run do
  if edits.isEmpty then return text
  let mut out := ""
  let mut copyStart : String.Pos.Raw := 0
  for edit in edits do
    out := out ++ String.Pos.Raw.extract text copyStart ⟨edit.start⟩ ++ edit.replacement
    copyStart := ⟨edit.stop⟩
  return out ++ String.Pos.Raw.extract text copyStart text.rawEndPos

end Internal

/-- Strip host filesystem paths (`file:` URIs, multi-segment Unix absolute paths,
Windows drive paths, and Windows UNC paths, including quoted, backtick-quoted, and
Markdown-emphasized spans) from plain-text diagnostics, hovers, and feature-failure
messages, preserving basenames and `:line[:col]` suffixes. -/
public def sanitizeDiagnosticText (text : String) : String :=
  Internal.applyTextEdits text (Internal.findPathEdits text)

end VersoRosetta
