/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import Rosetta.Document
import VersoRosetta.Sanitize
import Verso.Hover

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

private def maxBacktickRunEditor (text : String) : Nat := Id.run do
  let mut best := 0
  let mut current := 0
  for c in text do
    if c == '`' then
      current := current + 1
      if current > best then best := current
    else
      current := 0
  return best

private def formatPlaintextHoverMarkdown (text : String) : String :=
  let body := if text.endsWith "\n" then (text.dropEnd 1).copy else text
  let fence := String.ofList (List.replicate (max 3 (maxBacktickRunEditor body + 1)) '`')
  fence ++ "text\n" ++ body ++ "\n" ++ fence

private def editorHoverMarkdown? (query : QuerySnapshot) : Option String := do
  let .ok (some hover) := query.hover | none
  if hover.text.trimAscii.isEmpty then none
  else if hover.format == "markdown" then some hover.text
  else some (formatPlaintextHoverMarkdown hover.text)

private def toLeanSeverity : Option Lsp.DiagnosticSeverity → MessageSeverity
  | some .error => .error
  | some .warning => .warning
  | some .information | some .hint | none => .information

private def formatEditorDiagnostic (context : String) (diagnostic : Lsp.Diagnostic) : String :=
  let base := s!"[rosetta:{context}] {diagnostic.message}"
  let notes := match diagnostic.relatedInformation? with
    | none => []
    | some infos =>
      infos.toList.filterMap fun info =>
        if info.message.trimAscii.isEmpty then none
        else some s!"Note: {info.message}"
  if notes.isEmpty then base
  else base ++ "\n" ++ String.intercalate "\n" notes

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

/-- Project a sanitized `RequestSnapshot`'s diagnostics and hover queries onto
Lean's `MessageLog` and Verso's `CustomHover` `InfoTree` at exact authored
source spans. Silently returns without projecting if `snapshot` does not match
`request` (`snapshot.matchesRequest request`). Falls back to `fallbackRef` if a
diagnostic range cannot be mapped into the current buffer. Suppresses spans
affected by a bare CR surviving in `FileMap.source` (where Lean's LF-only
`FileMap` disagrees with LSP clients). Pass a reusable `EditorSourceIndex` when
projecting multiple snapshots in the same buffer to avoid rescanning the file. -/
def projectSnapshotToEditor {m : Type → Type} [Monad m] [MonadFileMap m] [MonadInfoTree m]
    [MonadLog m] [AddMessageContext m] [MonadOptions m] [MonadLiftT BaseIO m]
    (request : Request) (snapshot : RequestSnapshot) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none) : m Unit := do
  unless snapshot.matchesRequest request do return ()
  let snapshot := sanitizeSnapshot snapshot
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
      let (stx, stopByte) := match authoredEndpointByteRange? request reqIndex fileIndex diagnostic.range with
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

end VersoRosetta
