/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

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

private def isTrailingPunct (c : Char) : Bool :=
  c == ':' || c == '.' || c == ',' || c == ';' || c == '!' || c == '?'

private def peelTrailingPunctPos (text : String) (floor stop : String.Pos.Raw) : String.Pos.Raw := Id.run do
  let mut p := stop
  while p > floor do
    let prev := p.prev text
    if isTrailingPunct (prev.get text) then p := prev else break
  return p

private def peelLineColPos (text : String) (floor stop : String.Pos.Raw) : String.Pos.Raw := Id.run do
  let mut p := stop
  -- Peel up to two trailing `:<digits>` segments (e.g. `:1149:3` or `:1149`) above `floor`.
  for _ in [:2] do
    let mut q := p
    while q > floor do
      let prev := q.prev text
      if (prev.get text).isDigit then q := prev else break
    if q < p && q > floor then
      let colon := q.prev text
      if colon.get text == ':' && colon > floor then p := colon else break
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
      if parenDepth > 0 then parenDepth := parenDepth - 1 else break
    else if c == '[' then bracketDepth := bracketDepth + 1
    else if c == ']' then
      if bracketDepth > 0 then bracketDepth := bracketDepth - 1 else break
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

private def startsWithEmphPathAt (text : String) (pos : String.Pos.Raw)
    (limitByte? : Option Nat := none) : Bool :=
  match peek? text pos with
  | some (ch, _) =>
    if ch == '*' || ch == '_' || ch == '~' then Id.run do
      let mut k := pos
      while !k.atEnd text && k.get text == ch do
        if limitByte?.any (fun limit => k.byteIdx ≥ limit) then return false
        k := k.next text
      let minCount := if ch == '~' then 2 else 1
      return k.byteIdx - pos.byteIdx ≥ minCount && !k.atEnd text &&
        limitByte?.all (fun limit => k.byteIdx < limit) &&
        startsWithAnyPathAt text k
    else false
  | none => false

private def scanTokenEnd (text : String) (start : String.Pos.Raw) (isFileUri : Bool)
    (quotedWith : Option Char) (quoteMisses : Array (Char × Nat))
    (codeSpans : Array (Nat × Nat)) (spanIdx0 : Nat) :
    String.Pos.Raw × Array (Char × Nat) × Nat := Id.run do
  let mut misses := quoteMisses
  if let some q := quotedWith then
    if !isQuoteMissCached misses q start.byteIdx then
      let mut k := start
      while !k.atEnd text do
        let c := k.get text
        if c == '\n' || c == '\r' then break
        if c == q then return (k, misses, spanIdx0)
        k := k.next text
      misses := cacheQuoteMiss misses q k.byteIdx
  let mut j := start
  let mut spanIdx := spanIdx0
  let mut inUriQuery := false
  while !j.atEnd text do
    -- Inside a Markdown inline code span, keep spaces and internal punctuation
    -- (e.g. `C:\Program Files (x86)\...`, `/Users/O'Neil/...`, `/Users/Smith, Alice/...`)
    -- while stopping before subsequent independent paths, URIs, or emphasized paths.
    while spanIdx < codeSpans.size && codeSpans[spanIdx]!.2 ≤ j.byteIdx do
      spanIdx := spanIdx + 1
    if spanIdx < codeSpans.size && codeSpans[spanIdx]!.1 ≤ j.byteIdx && j.byteIdx < codeSpans[spanIdx]!.2 then
      let c := j.get text
      if c == '\n' || c == '\r' then break
      let spanEnd := codeSpans[spanIdx]!.2
      if isFileUri && (c == '?' || c == '#') then
        inUriQuery := true
        j := j.next text
      else if c == ' ' || c == '\t' then
        if inUriQuery then break
        let mut next := j.next text
        while !next.atEnd text && next.byteIdx < spanEnd &&
            (next.get text == ' ' || next.get text == '\t') do
          next := next.next text
        if next.byteIdx < spanEnd &&
            (startsWithAnyPathAt text next || startsWithNonFileUriAt text next (some spanEnd) ||
              startsWithEmphPathAt text next (some spanEnd)) then
          break
        j := next
      else if !inUriQuery && c != ':' && isPathBoundaryBefore (some c) then
        let mut next := j.next text
        while !next.atEnd text && next.byteIdx < spanEnd &&
            (next.get text == ' ' || next.get text == '\t') do
          next := next.next text
        if next.byteIdx < spanEnd &&
            (startsWithAnyPathAt text next || startsWithNonFileUriAt text next (some spanEnd) ||
              startsWithEmphPathAt text next (some spanEnd)) then
          break
        j := next
      else
        j := j.next text
    else if isUnquotedTokenStop (j.get text) then
      break
    else
      j := j.next text
  return (j, misses, spanIdx)

private def stripUriQueryFragment (text : String) : String := Id.run do
  let mut p : String.Pos.Raw := 0
  while !p.atEnd text do
    let c := p.get text
    if c == '?' || c == '#' then return String.Pos.Raw.extract text 0 p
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
      let tail := afterSlashes.dropWhile (fun c => c != '/' && c != '\\')
      guard (!tail.isEmpty)
      pure tail.copy
    else pure rest
  let decoded ← percentDecodeUtf8? uriPath
  let base := pathBasename decoded
  guard (!base.isEmpty && base != "." && base != ".." && !base.contains ':')
  guard (!base.any fun c => c.toNat < 0x20 || (0x7f ≤ c.toNat && c.toNat ≤ 0x9f))
  return base

private def redactPathCore (core : String) (isUri : Bool) : String :=
  if isUri then
    let (beforeLineCol, lineCol) := peelLineColSuffix core
    let stripped := stripUriQueryFragment beforeLineCol
    let (pathPart, innerLineCol) := peelLineColSuffix stripped
    let base := (sanitizedFileUriBasename? pathPart).getD "<path>"
    base ++ innerLineCol ++ lineCol
  else
    let (pathPart, lineCol) := peelLineColSuffix core
    let base := pathBasename pathPart
    (if base.isEmpty then "<path>" else base) ++ lineCol

private def redactPathToken (token : String) (isUri : Bool) : String :=
  let punctPos := peelTrailingPunctPos token 0 token.rawEndPos
  let core := String.Pos.Raw.extract token 0 punctPos
  let punct := String.Pos.Raw.extract token punctPos token.rawEndPos
  redactPathCore core isUri ++ punct

/-- Precomputed trailing delimiter info at the end of a cached unquoted token,
allowing O(1) closing-delimiter matching across repeated emphasis attempts. -/
private structure CachedEnd where
  trimmed : String.Pos.Raw := 0
  runChar : Char := '\x00'
  runStart : String.Pos.Raw := 0

private def CachedEnd.compute (text : String) (floor limit : String.Pos.Raw) : CachedEnd := Id.run do
  let trimmed := peelLineColPos text floor (peelTrailingPunctPos text floor limit)
  if trimmed ≤ floor then
    return { trimmed, runChar := '\x00', runStart := trimmed }
  let ch := (trimmed.prev text).get text
  if ch != '*' && ch != '_' && ch != '~' then
    return { trimmed, runChar := '\x00', runStart := trimmed }
  let mut q := trimmed
  while q > floor && (q.prev text).get text == ch do
    q := q.prev text
  return { trimmed, runChar := ch, runStart := q }

/-- Match a closing emphasis/strikethrough run (`ch` repeated `openCount` times) at a
cached boundary `ce`, rejecting raw-path glob tails such as `**/fixtures/*`. -/
private def matchCachedClosingDelim? (text : String) (ce : CachedEnd) (floor : String.Pos.Raw)
    (ch : Char) (openCount : Nat) (isFileUri : Bool) : Option String.Pos.Raw :=
  if ce.trimmed ≤ floor || ce.runChar != ch then none
  else
    let q := if ce.runStart < floor then floor else ce.runStart
    if ce.trimmed.byteIdx - q.byteIdx != openCount then none
    else
      let before? := if q > floor then some ((q.prev text).get text) else none
      if ch == '*' && !isFileUri && (before? == some '/' || before? == some '\\') then none
      else some q

/-- Find a closing emphasis/strikethrough delimiter (`ch` repeated `openCount` times)
inside a `file:` URI token `[u, stop)` before any `?` or `#` (stopping at `#`) in a
single O(stop - u) pass, skipping contiguous trailing-punctuation runs in O(1). -/
private def findFileUriClosingDelim? (text : String) (u stop : String.Pos.Raw)
    (ch : Char) (openCount : Nat) : Option (String.Pos.Raw × String.Pos.Raw) := Id.run do
  let mut p := u
  let mut nonPunctEnd := u
  let mut lastCheckedNonPunctEnd := u
  let mut lastCheckedFloor := u
  while p < stop do
    let c := p.get text
    if (c == '?' || c == '#') && nonPunctEnd > lastCheckedNonPunctEnd then
      lastCheckedNonPunctEnd := nonPunctEnd
      let trimmed := peelLineColPos text lastCheckedFloor nonPunctEnd
      if trimmed > lastCheckedFloor && (trimmed.prev text).get text == ch then
        let mut q := trimmed
        while q > lastCheckedFloor && (q.prev text).get text == ch do
          q := q.prev text
        if trimmed.byteIdx - q.byteIdx == openCount then
          return some (q, p)
      lastCheckedFloor := p
      if c == '#' then break
    else if c == '#' then
      break
    if !isTrailingPunct c then
      nonPunctEnd := p.next text
    p := p.next text
  return none

/-- Trim leading/trailing ASCII spaces and tabs from `text`, returning byte bounds
shifted by `base`. Used for inline code span ranges. -/
public def trimAsciiSpaceSpan (text : String) (base : Nat := 0) : Nat × Nat := Id.run do
  let mut start : String.Pos.Raw := 0
  while !start.atEnd text && (start.get text == ' ' || start.get text == '\t') do
    start := start.next text
  let mut stop := text.rawEndPos
  while stop > start do
    let prev := stop.prev text
    if prev.get text == ' ' || prev.get text == '\t' then stop := prev else break
  return (base + start.byteIdx, base + stop.byteIdx)

/-- Strip host filesystem paths in one linear pass over `text`.
Optional sorted `extraBoundaries` mark inline boundaries where paths may begin,
`uriStops` bound non-`file:` URIs from swallowing adjacent inline spans, and
`codeSpans` allow spaces inside inline code spans. -/
public def sanitizePathText (text : String) (extraBoundaries : Array Nat := #[])
    (uriStops : Array Nat := #[]) (codeSpans : Array (Nat × Nat) := #[])
    (initialPrev? : Option Char := none) : String := Id.run do
  let mut out := ""
  let mut copyStart : String.Pos.Raw := 0
  let mut changed := false
  let mut quoteMisses : Array (Char × Nat) := #[]
  let mut delimRunChar : Char := '\x00'
  let mut delimRunEnd : String.Pos.Raw := 0
  let mut unquotedCacheEnd : String.Pos.Raw := 0
  let mut unquotedStopEnd : CachedEnd := {}
  let mut boundaryIdx := 0
  let mut stopIdx := 0
  let mut codeSpanIdx := 0
  let mut i : String.Pos.Raw := 0
  let mut prev? : Option Char := initialPrev?
  while !i.atEnd text do
    while boundaryIdx < extraBoundaries.size && extraBoundaries[boundaryIdx]! < i.byteIdx do
      boundaryIdx := boundaryIdx + 1
    while codeSpanIdx < codeSpans.size && codeSpans[codeSpanIdx]!.2 ≤ i.byteIdx do
      codeSpanIdx := codeSpanIdx + 1
    let atExtraBoundary :=
      boundaryIdx < extraBoundaries.size && extraBoundaries[boundaryIdx]! == i.byteIdx
    let nextBoundary? :=
      let nextIdx := if atExtraBoundary then boundaryIdx + 1 else boundaryIdx
      extraBoundaries[nextIdx]?
    if isPathBoundaryBefore prev? || atExtraBoundary then
      -- Handle paired Markdown emphasis/strikethrough delimiters around plain-text paths
      -- (e.g. `**/home/alice/Book.lean**:12`, `~~/home/alice/F.lean~~`) without matching
      -- literal glob tails such as `**/fixtures/*`.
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
            let mut k := u
            while !k.atEnd text && !isUnquotedTokenStop (k.get text) do
              k := k.next text
            unquotedCacheEnd := k
            unquotedStopEnd := CachedEnd.compute text u k
          let stop := unquotedCacheEnd
          let isFileUri := startsWithFileUriAt text u
          -- For `file:` URIs, scan `[u, stop)` once for a closing delimiter before any `?`/`#`,
          -- then check token end, and conservatively redact `[u, stop)` if unclosed so explicit
          -- `file:` URIs are never exposed and `[u, stop)` is never rescanned.
          let delimMatch? : Option (String.Pos.Raw × Option String.Pos.Raw) :=
            let qMatch? := if isFileUri then
                (findFileUriClosingDelim? text u stop ch openCount).map fun (cp, qPos) => (cp, some qPos)
              else none
            qMatch? <|> (matchCachedClosingDelim? text unquotedStopEnd u ch openCount isFileUri).map (·, none)
          if let some (closePos, outerQ?) := delimMatch? then
            if let some isUri := classifyPathSpan? text u closePos then
              let inner := String.Pos.Raw.extract text u closePos
              let replacement := redactPathCore inner isUri
              let tail := match outerQ? with
                | some qPos =>
                  let punctPos := peelTrailingPunctPos text qPos stop
                  let lineColPos := peelLineColPos text qPos punctPos
                  String.Pos.Raw.extract text closePos qPos ++
                    String.Pos.Raw.extract text lineColPos stop
                | none => String.Pos.Raw.extract text closePos stop
              out := out ++ String.Pos.Raw.extract text copyStart u ++ replacement ++ tail
              copyStart := stop
              changed := true
              prev? := if stop > u then some ((stop.prev text).get text) else prev?
              i := stop
              continue
          else if isFileUri then
            let token := String.Pos.Raw.extract text u stop
            let replacement := redactPathToken token true
            out := out ++ String.Pos.Raw.extract text copyStart u ++ replacement
            copyStart := stop
            changed := true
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
      if startsWithAnyPathAt text i then
        let isFileUri := startsWithFileUriAt text i
        let (stop, nextMisses, nextSpanIdx) :=
          scanTokenEnd text i isFileUri quoted? quoteMisses codeSpans codeSpanIdx
        quoteMisses := nextMisses
        if let some isUri := classifyPathSpan? text i stop then
          codeSpanIdx := nextSpanIdx
          let token := String.Pos.Raw.extract text i stop
          let replacement := redactPathToken token isUri
          if replacement != token then
            out := out ++ String.Pos.Raw.extract text copyStart i ++ replacement
            copyStart := stop
            changed := true
          prev? := if stop > i then some ((stop.prev text).get text) else prev?
          i := stop
          continue
    prev? := some (i.get text)
    i := i.next text
  return if !changed then text else out ++ String.Pos.Raw.extract text copyStart text.rawEndPos

/-- Sanitize an inline Markdown code span whose surrounding backticks were already
removed by `MD4Lean`, allowing spaces inside the trimmed single-line span so both
bare and prefixed space-containing paths (e.g. `` `/Users/bob/my dir/bar.rs:7` `` and
`` `path=/Users/Alice Smith/work/Book.lean:12` ``) redact to their basenames while
preserving outer padding. -/
public def sanitizeCodeSpanText (text : String) : String :=
  let (start, stop) := trimAsciiSpaceSpan text
  let spans := if start < stop then #[(start, stop)] else #[]
  sanitizePathText text (codeSpans := spans)

end Internal

/-- Strip host filesystem paths (`file:` URIs, multi-segment Unix absolute paths,
Windows drive paths, and Windows UNC paths, including quoted, backtick-quoted, and
Markdown-emphasized spans) from plain-text diagnostics, hovers, and feature-failure
messages, preserving basenames and `:line[:col]` suffixes. -/
public def sanitizeDiagnosticText (text : String) : String :=
  Internal.sanitizePathText text

end VersoRosetta
