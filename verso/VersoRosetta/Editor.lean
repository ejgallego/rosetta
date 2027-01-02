/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Document
public import VersoRosetta.Sanitize
public import Verso.Hover
public import Verso.Doc.SemanticTokens
public import Verso.Doc.Lsp

public section

namespace VersoRosetta
open Lean Lean.Elab Rosetta

/-- Locate the first `'\r'` byte surviving in `FileMap.source`.
Lean's `FileMap` splits lines only on LF, so any surviving `'\r'` causes Lean's
diagnostic and hover coordinates to diverge from LSP clients. (Note: in Lean's
live LSP server, `Watchdog` and `FileWorker` each normalize `\r\n`, reducing
raw `\r\r\n` to `\n` upstream before Rosetta receives `FileMap.source`.) -/
private def firstCRByte? (text : String) : Option Nat := Id.run do
  let mut i : String.Pos.Raw := 0
  while !i.atEnd text do
    if i.get text == '\r' then
      return some i.byteIdx
    i := i.next text
  return none

/-- Precomputed buffer index for repeated `projectSnapshotToEditor` calls over
the same Lean `FileMap.source`, avoiding rescanning the file for line offsets or
surviving bare CR bytes. -/
structure EditorSourceIndex where
  private mk ::
  index : SourceIndex
  firstCR? : Option Nat

/-- Index a Lean `FileMap.source` once for editor projection. -/
def EditorSourceIndex.ofString (text : String) : EditorSourceIndex :=
  { index := SourceIndex.ofString text, firstCR? := firstCRByte? text }

/-- Format a `Rosetta.Hover` payload for Lean/Verso editor display, sanitizing
Markdown via `Lean.Markdown` and showing escaped prose and fenced code.
Link and image destinations are discarded. Set `redactPaths := false` for trusted local live hover
popups that preserve local filesystem paths while keeping HTML/link safety.
Returns `none` for blank hovers. -/
def Internal.hoverMarkdown? (hover : Rosetta.Hover) (redactPaths : Bool := true) : Option String :=
  if hover.text.trimAscii.isEmpty then none
  else if hover.format == "markdown" then Internal.sanitizeHoverMarkdown? hover.text redactPaths
  else
    let body := if redactPaths then sanitizeDiagnosticText hover.text else hover.text
    some (Internal.formatFencedCodeBlock body)

private def editorHoverMarkdown? (query : QuerySnapshot) : Option String := do
  let .ok (some hover) := query.hover | none
  Internal.hoverMarkdown? hover

private def toLeanSeverity : Option Lsp.DiagnosticSeverity → MessageSeverity
  | some .error => .error
  | some .warning => .warning
  | some .information | some .hint | none => .information

private def formatEditorDiagnostic (context : String) (diagnostic : Lsp.Diagnostic)
    (location? : Option String := none) : String :=
  let locPrefix := match location? with
    | some loc => s!"{loc}: "
    | none => ""
  let base := s!"[rosetta:{context}] {locPrefix}{sanitizeDiagnosticText diagnostic.message}"
  let notes := match diagnostic.relatedInformation? with
    | none => []
    | some infos =>
      infos.toList.filterMap fun info =>
        let msg := sanitizeDiagnosticText info.message
        if msg.trimAscii.isEmpty then none
        else some s!"Note: {msg}"
  if notes.isEmpty then base
  else base ++ "\n" ++ String.intercalate "\n" notes

private def formatInlineCodeSpan (text : String) : String :=
  let maxTicks := Id.run do
    let mut best := 0
    let mut cur := 0
    for c in text do
      if c == '`' then
        cur := cur + 1
        if cur > best then best := cur
      else cur := 0
    return best
  let delim := String.ofList (List.replicate (maxTicks + 1) '`')
  let needsSpace := text.isEmpty || text.startsWith "`" || text.endsWith "`" ||
    (text.startsWith " " && text.endsWith " ")
  if needsSpace then s!"{delim} {text} {delim}" else s!"{delim}{text}{delim}"

private def truncateHoverExcerpt (text : String) (maxLines : Nat := 40) (maxBytes : Nat := 4096) : String := Id.run do
  let normalized := text.replace "\r\n" "\n" |>.replace "\r" "\n"
  let body := if normalized.endsWith "\n" then (normalized.dropEnd 1).copy else normalized
  let mut p : String.Pos.Raw := 0
  let mut lines := 1
  while !p.atEnd body do
    let nextP := p.next body
    if nextP.byteIdx > maxBytes then
      return String.Pos.Raw.extract body 0 p ++ "\n…"
    if p.get body == '\n' then
      if lines ≥ maxLines then
        return String.Pos.Raw.extract body 0 p ++ "\n…"
      lines := lines + 1
    p := nextP
  return body

private def sourceSnapshotHoverMarkdown (context : String) (snapshot : SourceSnapshot) : String :=
  let label := (formatUriLocation? snapshot.uri snapshot.range.start.line).getD context
  let header := formatInlineCodeSpan label
  let body := truncateHoverExcerpt snapshot.text
  if body.trimAscii.isEmpty then header
  else header ++ "\n\n" ++ Internal.formatFencedCodeBlock body

private def syntheticSpanStx (startByte stopByte : Nat) : Syntax :=
  Syntax.atom (.synthetic ⟨startByte⟩ ⟨stopByte⟩ true) ""

private def isAfterCR (firstCR? : Option Nat) (limitByte : Nat) : Bool :=
  firstCR?.any (· < limitByte)

/-- Map a valid request-relative range directly through its start and end line
origins so spans covering only a newline (e.g. `(0, len)..(1, 0)`) still resolve
to exact authored UTF-8 byte offsets instead of falling back to the block fence. -/
private def authoredEndpointByteRange? (request : Request) (reqIndex fileIndex : SourceIndex)
    (range : Lsp.Range) : Option (Nat × Nat) := do
  let _ ← reqIndex.byteRange? range
  let startOrigin ← request.origins[range.start.line]?
  let endOrigin ← request.origins[range.end.line]?
  let authoredRange : Lsp.Range := {
    start := ⟨startOrigin.line, startOrigin.character + range.start.character⟩
    «end» := ⟨endOrigin.line, endOrigin.character + range.end.character⟩ }
  let (startByte, stopByte) ← fileIndex.byteRange? authoredRange
  guard (startByte ≤ stopByte)
  return (startByte, stopByte)

private def semanticTokenTypeMap : Std.HashMap String Lsp.SemanticTokenType :=
  Lsp.SemanticTokenType.names.foldl (init := {}) fun acc name =>
    match (fromJson? (α := Lsp.SemanticTokenType) (toJson name)).toOption with
    | some kind => acc.insert name kind
    | none => acc

private def semanticTokenModifierMap : Std.HashMap String Lsp.SemanticTokenModifier :=
  Lsp.SemanticTokenModifier.names.foldl (init := {}) fun acc name =>
    match (fromJson? (α := Lsp.SemanticTokenModifier) (toJson name)).toOption with
    | some mod => acc.insert name mod
    | none => acc

private def toLeanSemanticTokenType? (name : String) : Option Lsp.SemanticTokenType :=
  semanticTokenTypeMap[name]?

private def toLeanSemanticTokenModifiers (names : Array String) : Lsp.SemanticTokenModifiers :=
  names.foldl (init := {}) fun acc name =>
    match semanticTokenModifierMap[name]? with
    | some mod => acc ∪ {mod}
    | none => acc

private initialize editorSemanticTokensExt :
    EnvExtension (PersistentArray Lean.Server.FileWorker.LeanSemanticToken) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Projected Rosetta semantic tokens recorded in `env` for the current buffer
(non-persistent; never written to `.olean` files). -/
def Internal.editorSemanticTokens (env : Environment) :
    Array Lean.Server.FileWorker.LeanSemanticToken :=
  (editorSemanticTokensExt.getState env).toArray

private def rosettaSemanticTokensInRange (beginPos : String.Pos.Raw)
    (endPos? : Option String.Pos.Raw) (env : Environment) :
    Array Lean.Server.FileWorker.LeanSemanticToken :=
  (editorSemanticTokensExt.getState env).foldl (init := #[]) fun acc tok =>
    if beginPos ≤ tok.range.start && endPos?.all (tok.range.start < ·) then
      acc.push tok
    else acc

private def filterSemanticTokensIntersecting (beginLsp endLsp : Lsp.Position)
    (response : Lsp.SemanticTokens) : Lsp.SemanticTokens := Id.run do
  let data := response.data
  let mut out := Array.mkEmpty data.size
  let mut inLine := 0
  let mut inCol := 0
  let mut outLine := 0
  let mut outCol := 0
  let mut i := 0
  while h : i + 4 < data.size do
    let dl := data[i]
    let ds := data[i + 1]
    let len := data[i + 2]
    let ty := data[i + 3]
    let mods := data[i + 4]
    inLine := inLine + dl
    inCol := if dl == 0 then inCol + ds else ds
    let tokStart : Lsp.Position := ⟨inLine, inCol⟩
    let tokEnd : Lsp.Position := ⟨inLine, inCol + len⟩
    -- Single-line token `[tokStart, tokEnd)` intersects `[beginLsp, endLsp)` iff
    -- `tokStart < endLsp` and `beginLsp < tokEnd`, preserving whole boundary tokens.
    if compare tokStart endLsp == .lt && compare beginLsp tokEnd == .lt then
      let outDl := inLine - outLine
      let outDs := if outDl == 0 then inCol - outCol else inCol
      out := out.push outDl |>.push outDs |>.push len |>.push ty |>.push mods
      outLine := inLine
      outCol := inCol
    i := i + 5
  return { response with data := out }

private def lineContentBounds (text : FileMap) (line : Nat) : String.Pos.Raw × String.Pos.Raw :=
  let lineCount := max 1 (text.positions.size - 1)
  let l := min line (lineCount - 1)
  let start := text.positions[l]?.getD 0
  let rawEnd := text.positions[l + 1]?.getD text.source.rawEndPos
  let contentEnd :=
    if rawEnd > start && (rawEnd.prev text.source).get text.source == '\n' then
      rawEnd.prev text.source
    else rawEnd
  (start, contentEnd)

private def lineUtf16Length (text : FileMap) (line : Nat) : Nat := Id.run do
  let (start, contentEnd) := lineContentBounds text line
  let mut p := start
  let mut utf16 := 0
  while p < contentEnd do
    let c := p.get text.source
    utf16 := utf16 + (if c.toNat ≥ 0x10000 then 2 else 1)
    p := p.next text.source
  return utf16

/-- Return `true` if a bare `'\r'` byte appears in `text` before (or at, when
`inclusive` is `true`) `limitByte`. -/
private def hasCRInPrefix (text : String) (limitByte : Nat) (inclusive : Bool) : Bool := Id.run do
  let mut p : String.Pos.Raw := 0
  while !p.atEnd text && (if inclusive then p.byteIdx ≤ limitByte else p.byteIdx < limitByte) do
    if p.get text == '\r' then return true
    p := p.next text
  return false

/-- Return `true` if a bare `'\r'` byte appears in `text` at or before `limitByte`. -/
def Internal.hasCRUpTo (text : String) (limitByte : Nat) : Bool :=
  hasCRInPrefix text limitByte true

/-- Resolve an exact authored LSP position to its UTF-8 byte offset in `text`,
rejecting out-of-bounds lines, columns beyond the line's UTF-16 length, and
positions inside a UTF-16 surrogate pair. -/
def Internal.authoredPositionByteOffset? (text : FileMap) (pos : Lsp.Position) : Option Nat := Id.run do
  let lineCount := max 1 (text.positions.size - 1)
  if pos.line ≥ lineCount then return none
  let (start, contentEnd) := lineContentBounds text pos.line
  let mut p := start
  let mut utf16 := 0
  while p < contentEnd && utf16 < pos.character do
    let c := p.get text.source
    utf16 := utf16 + (if c.toNat ≥ 0x10000 then 2 else 1)
    p := p.next text.source
  if utf16 == pos.character then some p.byteIdx else none

/-- Map a pre-validated authored LSP cursor position into a request-local LSP
position for `request`, rejecting lines outside `request.origins`, leading
indentation before `origin.character`, empty/closing-fence lines, columns at or
beyond the line's UTF-16 length, and surrogate-interior offsets. Callers must
have already validated `authoredPos` against `FileMap` and bare-CR bounds (or
use `Internal.authoredToRequestPosition?` directly). -/
def Internal.authoredToRequestPositionChecked? (request : Request)
    (authoredPos : Lsp.Position) : Option Lsp.Position := do
  let reqLine ← request.origins.findIdx? (·.line == authoredPos.line)
  let origin ← request.origins[reqLine]?
  guard (authoredPos.character ≥ origin.character)
  let reqCol := authoredPos.character - origin.character
  let reqIndex := SourceIndex.ofString request.text
  guard (request.origins.size == reqIndex.lineCount)
  let lineLen ← reqIndex.lineLength? reqLine
  guard (reqCol < lineLen)
  let reqPos : Lsp.Position := ⟨reqLine, reqCol⟩
  let _ ← reqIndex.byteOffset? reqPos
  return reqPos

/-- Map an authored LSP cursor position into a request-local LSP position for
`request`, rejecting out-of-bounds/surrogate-interior positions, regions at or
after a surviving bare CR, lines outside `request.origins`, leading indentation
before `origin.character`, empty/closing-fence lines, and columns at or beyond
the line's UTF-16 length (such as closing `{lspRef}` delimiters). -/
def Internal.authoredToRequestPosition? (text : FileMap) (request : Request)
    (authoredPos : Lsp.Position) : Option Lsp.Position := do
  let cursorByte ← Internal.authoredPositionByteOffset? text authoredPos
  guard (!Internal.hasCRUpTo text.source cursorByte)
  Internal.authoredToRequestPositionChecked? request authoredPos

private def normalizeLspPos (text : FileMap) (pos : Lsp.Position) : Lsp.Position :=
  let lineCount := max 1 (text.positions.size - 1)
  if pos.line ≥ lineCount then
    let last := lineCount - 1
    ⟨last, lineUtf16Length text last⟩
  else
    ⟨pos.line, min pos.character (lineUtf16Length text pos.line)⟩

private structure NormalizedSemanticRange where
  beginLsp : Lsp.Position
  endLsp : Lsp.Position
  lineBeginPos : String.Pos.Raw
  lineEndPos? : Option String.Pos.Raw
  widenedRange : Lsp.Range
  needsWiden : Bool
  waitPos : String.Pos.Raw

private def normalizeSemanticRange? (text : FileMap) (range : Lsp.Range) :
    Option NormalizedSemanticRange :=
  let beginLsp := normalizeLspPos text range.start
  let endLsp := normalizeLspPos text range.end
  if compare beginLsp endLsp != .lt then none
  else
    let lineCount := max 1 (text.positions.size - 1)
    let lastLine :=
      if endLsp.character == 0 && endLsp.line > beginLsp.line then endLsp.line - 1
      else endLsp.line
    let lineBeginPos := text.positions[beginLsp.line]?.getD 0
    let lastLineLen := lineUtf16Length text lastLine
    let (lineEndPos?, widenedEndLsp, waitPos) :=
      if lastLine + 1 < lineCount then
        let pos := text.positions[lastLine + 1]?.getD text.source.rawEndPos
        (some pos, (⟨lastLine + 1, 0⟩ : Lsp.Position), pos)
      else
        (none, (⟨lastLine, lastLineLen⟩ : Lsp.Position), text.source.rawEndPos)
    let widenedRange : Lsp.Range := { start := ⟨beginLsp.line, 0⟩, «end» := widenedEndLsp }
    -- Widen whenever the original request does not already span the complete
    -- affected lines (mid-line start, mid-line end, or oversized/past-EOF
    -- coordinates) so the preceding Lean/Verso handler computes complete
    -- overlapping tokens before Rosetta merges and filters.
    let needsWiden := range != widenedRange
    some { beginLsp, endLsp, lineBeginPos, lineEndPos?, widenedRange, needsWiden, waitPos }

private def finalizeSemanticTokensRange (text : FileMap) (norm : NormalizedSemanticRange)
    (toks : Array Lean.Server.FileWorker.LeanSemanticToken)
    (lineWideResponse : Lsp.SemanticTokens) : Lsp.SemanticTokens :=
  let merged :=
    if toks.isEmpty then lineWideResponse
    else Verso.Doc.addSemanticTokens text norm.lineBeginPos norm.lineEndPos? toks lineWideResponse
  filterSemanticTokensIntersecting norm.beginLsp norm.endLsp merged

/-- Merge projected Rosetta semantic tokens from `env` into a Lean/Verso LSP
`SemanticTokens` response for a full document (`range? = none`) or a requested
LSP range (`range? = some range`, where `response` covers the complete affected
lines). Normalizes oversized/past-EOF UTF-16 coordinates against line bounds
without rounding surrogate-interior columns, returns an empty response for
empty or reversed normalized ranges, and returns `response` unchanged in O(1)
when no Rosetta semantic tokens were recorded in `env` and the range did not
require clamping/filtering. -/
def Internal.addRosettaSemanticTokens (text : FileMap) (range? : Option Lsp.Range)
    (env : Environment) (response : Lsp.SemanticTokens) : Lsp.SemanticTokens :=
  match range? with
  | none =>
    if (editorSemanticTokensExt.getState env).isEmpty then response
    else
      let toks := (editorSemanticTokensExt.getState env).toArray
      if toks.isEmpty then response
      else Verso.Doc.addSemanticTokens text 0 none toks response
  | some range =>
    match normalizeSemanticRange? text range with
    | none => { data := #[] }
    | some norm =>
      let toks :=
        if (editorSemanticTokensExt.getState env).isEmpty then #[]
        else rosettaSemanticTokensInRange norm.lineBeginPos norm.lineEndPos? env
      if toks.isEmpty && !norm.needsWiden then response
      else finalizeSemanticTokensRange text norm toks response

/-- Project a sanitized `RequestSnapshot`'s diagnostics, hover queries, and
semantic tokens onto Lean's `MessageLog`, Verso's `CustomHover` `InfoTree`, and
the chained LSP semantic-token handler at exact authored source spans.

Preconditions: `request.origins` must refer to the current `FileMap` buffer,
and any supplied `sourceIndex?` must have been constructed from the same
`FileMap.source`. Silently returns without projecting if `snapshot` does not
match `request` (`snapshot.matchesRequest request`). Falls back to `fallbackRef`
if a diagnostic range cannot be mapped into the current buffer. Suppresses
spans affected by a bare CR surviving in `FileMap.source` (where Lean's LF-only
`FileMap` disagrees with LSP clients). Semantic tokens are stored in a
non-persistent, branch-local `EnvExtension` (`asyncMode := .local`). Pass a
reusable `EditorSourceIndex` when projecting multiple snapshots in the same
buffer to avoid rescanning the file. -/
@[nospecialize]
def projectSnapshotToEditor {m : Type → Type} [Monad m] [MonadEnv m] [MonadFileMap m]
    [MonadInfoTree m] [MonadLog m] [AddMessageContext m] [MonadOptions m] [MonadLiftT BaseIO m]
    (request : Request) (snapshot : RequestSnapshot) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none) : m Unit := do
  unless snapshot.matchesRequest request do return ()
  let { index := fileIndex, firstCR? } ← match sourceIndex? with
    | some idx => pure idx
    | none =>
      let fileMap ← getFileMap
      pure (EditorSourceIndex.ofString fileMap.source)
  let fallbackStop := (fallbackRef.getTailPos?).map (·.byteIdx) |>.getD fileIndex.text.utf8ByteSize
  match request.checkedSourceIndex with
  | .error _ =>
    if isAfterCR firstCR? fallbackStop then return ()
    for diagnostic in snapshot.diagnostics do
      let text := formatEditorDiagnostic snapshot.context diagnostic
      Lean.logAt fallbackRef (MessageData.ofFormat (.text text)) (toLeanSeverity diagnostic.severity?)
  | .ok reqIndex =>
    for diagnostic in snapshot.diagnostics do
      let safeRange (r : Lsp.Range) : Option (Nat × Nat) := do
        let (startByte, stopByte) ← authoredEndpointByteRange? request reqIndex fileIndex r
        guard (!isAfterCR firstCR? stopByte)
        return (startByte, stopByte)
      let (stx, stopByte) := match diagnostic.fullRange?.bind safeRange with
        | some (startByte, stopByte) => (syntheticSpanStx startByte stopByte, stopByte)
        | none =>
          match authoredEndpointByteRange? request reqIndex fileIndex diagnostic.range with
          | some (startByte, stopByte) => (syntheticSpanStx startByte stopByte, stopByte)
          | none => (fallbackRef, fallbackStop)
      if isAfterCR firstCR? stopByte then continue
      let text := formatEditorDiagnostic snapshot.context diagnostic
      Lean.logAt stx (MessageData.ofFormat (.text text)) (toLeanSeverity diagnostic.severity?)
    for query in snapshot.queries do
      let some md := editorHoverMarkdown? query | continue
      let .ok locations := request.authoredLocations query.range (some reqIndex) | continue
      for loc in locations do
        let some (startByte, stopByte) := fileIndex.byteRange? loc.range | continue
        if startByte < stopByte && !isAfterCR firstCR? stopByte then
          Verso.Hover.addCustomHover (syntheticSpanStx startByte stopByte) (.markdown md)
    if let .ok spans := snapshot.tokens then
      let mut projectedTokens : Array Lean.Server.FileWorker.LeanSemanticToken := #[]
      for span in spans do
        let some tokenType := toLeanSemanticTokenType? span.tokenType | continue
        let modifiers := toLeanSemanticTokenModifiers span.modifiers
        let .ok locations := request.authoredLocations span.range (some reqIndex) | continue
        for loc in locations do
          let some (startByte, stopByte) := fileIndex.byteRange? loc.range | continue
          if startByte < stopByte && !isAfterCR firstCR? stopByte then
            projectedTokens := projectedTokens.push {
              range := ⟨⟨startByte⟩, ⟨stopByte⟩⟩
              type := tokenType
              modifiers }
      if !projectedTokens.isEmpty then
        modifyEnv fun env =>
          let cur := editorSemanticTokensExt.getState env
          editorSemanticTokensExt.setState env (projectedTokens.foldl PersistentArray.push cur)

/-- Default maximum number of individual diagnostics projected onto Lean's
`MessageLog` per `projectSourceSnapshotToEditor` call before emitting an
omitted-count summary message. -/
def defaultMaxExcerptDiagnostics : Nat := 16

private def maxMessageSeverity (a b : MessageSeverity) : MessageSeverity :=
  match a, b with
  | .error, _ | _, .error => .error
  | .warning, _ | _, .warning => .warning
  | .information, .information => .information

private def diagnosticSeverityRank (d : Lsp.Diagnostic) : Nat :=
  match toLeanSeverity d.severity? with
  | .error => 0
  | .warning => 1
  | .information => 2

/-- Project a captured `SourceSnapshot`'s sanitized diagnostics (bounded to at
most `maxDiagnostics` individual entries, prioritizing errors before warnings
and informational messages stably within each severity, plus an omitted-count
summary when truncated) and an optional excerpt hover preview onto Lean's
`MessageLog` and Verso's `CustomHover` `InfoTree` at `fallbackRef`. Suppresses
projection if `fallbackRef` lies at or after a surviving bare CR in
`FileMap.source`. Pass a reusable `EditorSourceIndex` when projecting multiple
directives in the same buffer to avoid rescanning `FileMap.source`. -/
@[nospecialize]
def projectSourceSnapshotToEditor {m : Type → Type} [Monad m] [MonadFileMap m]
    [MonadInfoTree m] [MonadLog m] [AddMessageContext m] [MonadOptions m] [MonadLiftT BaseIO m]
    (context : String) (snapshot : SourceSnapshot) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none)
    (addHover : Bool := true)
    (maxDiagnostics : Nat := defaultMaxExcerptDiagnostics) : m Unit := do
  let afterCR ← match sourceIndex? with
    | some idx =>
      let fallbackStop := (fallbackRef.getTailPos?).map (·.byteIdx) |>.getD idx.index.text.utf8ByteSize
      pure (isAfterCR idx.firstCR? fallbackStop)
    | none =>
      let fileMap ← getFileMap
      let fallbackStop := (fallbackRef.getTailPos?).map (·.byteIdx) |>.getD fileMap.source.utf8ByteSize
      pure (hasCRInPrefix fileMap.source fallbackStop false)
  if afterCR then return ()
  let prioritized :=
    (snapshot.diagnostics.filter fun d => diagnosticSeverityRank d == 0) ++
    (snapshot.diagnostics.filter fun d => diagnosticSeverityRank d == 1) ++
    (snapshot.diagnostics.filter fun d => diagnosticSeverityRank d == 2)
  let shown := prioritized.extract 0 maxDiagnostics
  for diagnostic in shown do
    let loc? := formatUriLocation? snapshot.uri (snapshot.range.start.line + diagnostic.range.start.line)
    let text := formatEditorDiagnostic context diagnostic loc?
    Lean.logAt fallbackRef (MessageData.ofFormat (.text text)) (toLeanSeverity diagnostic.severity?)
  if prioritized.size > maxDiagnostics then
    let omitted := prioritized.extract maxDiagnostics prioritized.size
    let summarySeverity := omitted.foldl (init := MessageSeverity.information) fun acc d =>
      maxMessageSeverity acc (toLeanSeverity d.severity?)
    let summary := s!"[rosetta:{context}] ... and {omitted.size} more diagnostic(s) omitted"
    Lean.logAt fallbackRef (MessageData.ofFormat (.text summary)) summarySeverity
  if addHover && fallbackRef.getRange?.isSome then
    Verso.Hover.addCustomHover fallbackRef (.markdown (sourceSnapshotHoverMarkdown context snapshot))

private def handleSemanticTokensFull (_ : Lsp.SemanticTokensParams)
    (prev : Server.LspResponse Lsp.SemanticTokens)
    (st : Server.FileWorker.SemanticTokensState) :
    Server.RequestM (Server.LspResponse Lsp.SemanticTokens × Server.FileWorker.SemanticTokensState) := do
  Server.RequestM.checkCancelled
  let doc ← Server.RequestM.readDoc
  let (snaps, _, _) ← doc.cmdSnaps.getFinishedPrefix
  let response := match snaps.getLast? with
    | none => prev.response
    | some snap => Internal.addRosettaSemanticTokens doc.meta.text none snap.env prev.response
  return ({ prev with response }, st)

private def decodeSerializedSemanticTokens (raw : Server.SerializedLspResponse) :
    Except Server.RequestError Lsp.SemanticTokens := do
  let response ←
    match raw.response? with
    | none =>
      Json.parse raw.serialized |>.mapError fun e =>
        .internalError s!"Failed to parse original LSP response JSON for `textDocument/semanticTokens/range`: {e}"
    | some response => pure response
  FromJson.fromJson? response |>.mapError fun e =>
    .internalError s!"Failed to parse original LSP response for `textDocument/semanticTokens/range`: {e}"

def Internal.latestSnapshot? (snaps finishedSnaps : List Server.Snapshots.Snapshot) :
    Option Server.Snapshots.Snapshot :=
  match snaps.getLast?, finishedSnaps.getLast? with
  | some s1, some s2 => if s2.endPos ≥ s1.endPos then some s2 else some s1
  | some s1, none => some s1
  | none, some s2 => some s2
  | none, none => none

private def handleSemanticTokensRange (prevRangeHandler? : Option Server.RequestHandler)
    (p : Lsp.SemanticTokensRangeParams) (prev : Server.RequestTask Lsp.SemanticTokens) :
    Server.RequestM (Server.RequestTask Lsp.SemanticTokens) := do
  let doc ← Server.RequestM.readDoc
  let text := doc.meta.text
  match normalizeSemanticRange? text p.range with
  | none =>
    Server.RequestM.bindRequestTaskCheap prev fun _ => do
      Server.RequestM.checkCancelled
      return Server.ServerTask.pure (.ok { data := #[] })
  | some norm =>
    Server.RequestM.bindRequestTaskCheap prev fun prevResp => do
      let snaps := doc.cmdSnaps.waitUntil (·.endPos ≥ norm.waitPos)
      Server.RequestM.bindTaskCostly snaps fun (snaps, _) => do
        Server.RequestM.checkCancelled
        let (finishedSnaps, _, _) ← doc.cmdSnaps.getFinishedPrefix
        let toks := match Internal.latestSnapshot? snaps finishedSnaps with
          | none => #[]
          | some snap =>
            if (editorSemanticTokensExt.getState snap.env).isEmpty then #[]
            else rosettaSemanticTokensInRange norm.lineBeginPos norm.lineEndPos? snap.env
        if toks.isEmpty && !norm.needsWiden then
          return Server.ServerTask.pure (.ok prevResp)
        -- When the request does not already span the complete affected lines
        -- (mid-line start, mid-line end, or clamped oversized/past-EOF bounds),
        -- re-query the preceding handler over `norm.widenedRange` so native
        -- tokens starting earlier or later on those lines split `markupCodeBlock`
        -- accurately (and oversized columns cannot leak tokens from subsequent
        -- lines) before merging Rosetta tokens and filtering to `[beginLsp, endLsp)`.
        if norm.needsWiden then
          if let some prevHandler := prevRangeHandler? then
            let widened : Lsp.SemanticTokensRangeParams := { p with range := norm.widenedRange }
            let wideTask ← prevHandler.handle (toJson widened)
            return ← Server.RequestM.mapRequestTaskCostly wideTask fun raw => do
              Server.RequestM.checkCancelled
              let wideResp ← EIO.ofExcept (decodeSerializedSemanticTokens raw)
              return finalizeSemanticTokensRange text norm toks wideResp
        return Server.ServerTask.pure (.ok (finalizeSemanticTokensRange text norm toks prevResp))

initialize
  let prevRangeHandler? ← Server.lookupLspRequestHandler "textDocument/semanticTokens/range"
  Server.chainLspRequestHandler "textDocument/semanticTokens/range"
    Lsp.SemanticTokensRangeParams Lsp.SemanticTokens (handleSemanticTokensRange prevRangeHandler?)
  Server.chainStatefulLspRequestHandler "textDocument/semanticTokens/full"
    Lsp.SemanticTokensParams Lsp.SemanticTokens Server.FileWorker.SemanticTokensState
    handleSemanticTokensFull (fun _ => pure ())

end VersoRosetta
