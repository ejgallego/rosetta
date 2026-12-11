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
    c.isWhitespace || c == '"' || c == '\'' || c == '`' || c == '*' ||
    c == '(' || c == '[' || c == '{' || c == '<' || c == '=' ||
    c == ',' || c == ';' || c == ':' || c == '“' || c == '‘' || c == '«'

private def isUriStop (c : Char) : Bool :=
  c.isWhitespace || c == '"' || c == '`' || c == '<' || c == '>' || c == '{' || c == '}' ||
  c == '”' || c == '’' || c == '»'

private def isUnquotedTokenStop (c : Char) : Bool :=
  isUriStop c || c == '\'' || c == '*' || c == ')' || c == ']' || c == ',' || c == ';'

private def isTrailingPunct (c : Char) : Bool :=
  c == ':' || c == '.' || c == ',' || c == ';'

private def peelTrailingPunct (raw : String) : String × String := Id.run do
  let mut stop := raw.rawEndPos
  while stop.byteIdx > 0 do
    let prev := stop.prev raw
    if isTrailingPunct (prev.get raw) then stop := prev
    else break
  return (String.Pos.Raw.extract raw 0 stop, String.Pos.Raw.extract raw stop raw.rawEndPos)

private def peelClosingDelim (raw : String) (delim : Char) (maxCount : Nat) : String × String := Id.run do
  if maxCount == 0 then return (raw, "")
  let mut stop := raw.rawEndPos
  let mut peeled := 0
  while peeled < maxCount && stop.byteIdx > 0 do
    let prev := stop.prev raw
    if prev.get raw == delim then
      stop := prev
      peeled := peeled + 1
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

/-- Compute the minimal redaction edit `(stopOffset, replacement)` relative to the token
start. For non-URI paths with a non-empty basename, deletes only the directory prefix
in place so inline formatting on the retained basename (e.g. `/home/alice/**Book.lean**:12`)
is preserved. -/
private def sanitizePathEdit? (token : String) (isUri : Bool)
    (openDelim? : Option (Char × Nat) := none) : Option (Nat × String) :=
  let (withoutPunct, trailingPunct) := peelTrailingPunct token
  let (withoutClose, closingDelim) := match openDelim? with
    | some (delim, count) => peelClosingDelim withoutPunct delim count
    | none => (withoutPunct, "")
  let suffixLen := closingDelim.utf8ByteSize + trailingPunct.utf8ByteSize
  if isUri then
    -- Strip query/fragment first so `:digits` inside fragments are not treated as `:line:col`,
    -- then decode percent-encoded separators (`%2F`, `%5C`) via `sanitizedFileUriBasename?`.
    let (core, lineCol) := peelLineColSuffix (stripUriQueryFragment withoutClose)
    let base := (sanitizedFileUriBasename? core).getD "<path>"
    let editStop := token.utf8ByteSize - suffixLen
    let repl := base ++ lineCol
    if repl == String.Pos.Raw.extract token 0 ⟨editStop⟩ then none else some (editStop, repl)
  else
    let (core, _) := peelLineColSuffix withoutClose
    let base := pathBasename core
    if base.isEmpty then
      some (core.utf8ByteSize, "<path>")
    else
      let prefixLen := core.utf8ByteSize - base.utf8ByteSize
      if prefixLen == 0 then none else some (prefixLen, "")

/-- Compute sorted, non-overlapping path redaction edits in one linear pass over `text`.
Optional sorted `extraBoundaries` mark additional byte offsets (such as Markdown inline
span openings) where path tokens may begin, and `uriStops` bound non-`file:` URIs from
swallowing adjacent inline spans. -/
public def findPathEdits (text : String) (extraBoundaries : Array Nat := #[])
    (uriStops : Array Nat := #[]) : Array TextEdit := Id.run do
  let mut edits : Array TextEdit := #[]
  let mut quoteMisses : Array (Char × Nat) := #[]
  let mut boundaryIdx := 0
  let mut stopIdx := 0
  let mut i : String.Pos.Raw := 0
  let mut prev? : Option Char := none
  while !i.atEnd text do
    while boundaryIdx < extraBoundaries.size && extraBoundaries[boundaryIdx]! < i.byteIdx do
      boundaryIdx := boundaryIdx + 1
    let atExtraBoundary :=
      boundaryIdx < extraBoundaries.size && extraBoundaries[boundaryIdx]! == i.byteIdx
    let nextBoundary? :=
      let nextIdx := if atExtraBoundary then boundaryIdx + 1 else boundaryIdx
      extraBoundaries[nextIdx]?
    if isPathBoundaryBefore prev? || atExtraBoundary then
      -- Recognize Markdown emphasis/strikethrough openers (`_path_`, `__path__`, `~~path~~`)
      -- only when the opener itself starts at a boundary (requiring at least `~~` for tilde
      -- so home-relative `~/src/F.lean` stays intact, and keeping `packages/__tests__/fixtures`
      -- and ordinary `~` inside filenames/directories intact).
      let mut openDelim? : Option (Char × Nat) := none
      let ch := i.get text
      if ch == '_' || ch == '~' then
        let mut u := i
        let mut count := 0
        while !u.atEnd text && u.get text == ch do
          u := u.next text
          count := count + 1
        let validOpener := ch == '_' || count ≥ 2
        if validOpener && !u.atEnd text && startsWithAnyPathAt text u then
          prev? := some ch
          i := u
          openDelim? := some (ch, count)
      if openDelim?.isNone && startsWithNonFileUriAt text i nextBoundary? then
        while stopIdx < uriStops.size && uriStops[stopIdx]! ≤ i.byteIdx do
          stopIdx := stopIdx + 1
        let limit? := uriStops[stopIdx]?
        let stop := scanUriEnd text i prev? limit?
        let stoppedAtEdge := limit?.any (fun limit => stop.byteIdx == limit)
        prev? := if stoppedAtEdge then none
          else if stop > i then some ((stop.prev text).get text) else prev?
        i := stop
        continue
      let quoted? :=
        if openDelim?.isSome then none
        else match prev? with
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
        if let some (stopOffset, replacement) := sanitizePathEdit? token isUri openDelim? then
          edits := edits.push { start := i.byteIdx, stop := i.byteIdx + stopOffset, replacement }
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
