/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Protocol
public import Lean

public section

namespace Rosetta
open Lean

/-- An exact authored line start. Kept as scalar fields to quote requests without
introducing global quotation instances for protocol types. -/
structure LineOrigin where
  uri : String
  line : Nat
  character : Nat
deriving Inhabited, BEq, ToJson, FromJson

inductive RequestKind where
  | code
  | reference
deriving Inhabited, BEq, Hashable, ToJson, FromJson

/-- Inert, serializable author intent. Contains neither process configuration nor
results. `origins` describes the lines of `text`, including a final empty line. -/
structure Request where
  key : String
  context : String
  kind : RequestKind
  text : String
  origins : Array LineOrigin
deriving Inhabited, BEq, ToJson, FromJson

/-- Feature support, operational failure, and a successful empty result are
distinct. The successful value may itself be optional, e.g. a missing hover. -/
inductive Outcome (α : Type) where
  | unsupported
  | failed (message : String)
  | ok (value : α)
deriving ToJson, FromJson

structure QuerySnapshot where
  range : Lsp.Range
  hover : Outcome (Option Hover)
  definitions : Outcome (Array DefinitionTarget)
  /-- Targets within this composed document, identified without renderer URLs. -/
  localTargets : Array String := #[]
deriving ToJson, FromJson

structure AuthoredLocation where
  uri : String
  range : Lsp.Range
deriving ToJson, FromJson

/-- Canonical 64-bit lowercase hex content digest over CRLF-normalized text.
Intended for staleness and change detection (for example invalidating downstream
review bindings when checked source text changes), not as a cryptographic
integrity proof. -/
def contentHash (text : String) : String :=
  (hash text.crlfToLf).toBitVec.toHex

/-- Classification of an observed proof/implementation hole or assumption
reported by a prover profile separately from generic LSP diagnostics. -/
inductive HoleKind where
  /-- Explicit proof hole or skipped obligation (e.g. `sorry`, `Admitted`, `oops`). -/
  | proofHole
  /-- Unproved assumption or axiom declaration (e.g. `axiom`, `Axiom`, `Parameter`, `axiomatization`). -/
  | assumption
  /-- Explicit unfinished implementation stub (e.g. `todo!`, `unimplemented!`). -/
  | stub
deriving BEq, Hashable, Inhabited, Repr, ToJson, FromJson

/-- One prover-observed hole or assumption inside a document or snapshot. -/
structure ObservedHole where
  kind : HoleKind
  /-- Snapshot-relative (or document-relative before projection) UTF-16 LSP range. -/
  range : Lsp.Range
  /-- Prover-native token or construct label (e.g. `"sorry"`, `"Admitted"`, `"oops"`, `"todo!"`). -/
  label : String
  /-- Short human-readable description of the evidence source. -/
  detail : String := ""
deriving BEq, Inhabited, ToJson, FromJson

/-- Portable LSP analysis facts for one authored request, independent of authored file origins. -/
structure RequestSnapshot where
  key : String
  context : String
  kind : RequestKind
  text : String
  languageId : String
  tokens : Outcome (Array SemanticSpan)
  diagnostics : Array Lsp.Diagnostic
  queries : Array QuerySnapshot
  /-- Prover-observed completeness/hole evidence for this request.
  `.unsupported` means no hole observer ran; `.ok #[]` means the profile's hole
  observer ran and observed no holes (not a kernel proof certificate). -/
  holes : Outcome (Array ObservedHole) := .unsupported

instance : ToJson RequestSnapshot where
  toJson snapshot :=
    let fields := [
      ("key", toJson snapshot.key),
      ("context", toJson snapshot.context),
      ("kind", toJson snapshot.kind),
      ("text", toJson snapshot.text),
      ("languageId", toJson snapshot.languageId),
      ("tokens", toJson snapshot.tokens),
      ("diagnostics", toJson snapshot.diagnostics),
      ("queries", toJson snapshot.queries)]
    let fields := match snapshot.holes with
      | .unsupported => fields
      | other => fields ++ [("holes", toJson other)]
    Json.mkObj fields

instance : FromJson RequestSnapshot where
  fromJson? json := do
    let key ← json.getObjValAs? String "key"
    let context ← json.getObjValAs? String "context"
    let kind ← json.getObjValAs? RequestKind "kind"
    let text ← json.getObjValAs? String "text"
    let languageId ← json.getObjValAs? String "languageId"
    let tokens ← json.getObjValAs? (Outcome (Array SemanticSpan)) "tokens"
    let diagnostics ← json.getObjValAs? (Array Lsp.Diagnostic) "diagnostics"
    let queries ← json.getObjValAs? (Array QuerySnapshot) "queries"
    let holes ← match json.getObjVal? "holes" with
      | .error _ => pure Outcome.unsupported
      | .ok value => fromJson? value
    return { key, context, kind, text, languageId, tokens, diagnostics, queries, holes }

/-- Check whether this snapshot matches the analyzable content of `request`. -/
def RequestSnapshot.matchesRequest (snapshot : RequestSnapshot) (request : Request) : Bool :=
  snapshot.key == request.key && snapshot.context == request.context &&
    snapshot.kind == request.kind && snapshot.text == request.text

/-- Canonical CRLF-normalized checked-content digest of `snapshot.text`. -/
def RequestSnapshot.contentHash (snapshot : RequestSnapshot) : String :=
  Rosetta.contentHash snapshot.text

/-- Return `true` when the prover profile's hole observer ran and recorded at least one hole. -/
def RequestSnapshot.hasObservedHoles (snapshot : RequestSnapshot) : Bool :=
  match snapshot.holes with
  | .ok holes => !holes.isEmpty
  | _ => false

/-- Portable LSP analysis facts for a range inside a workspace document. -/
structure SourceSnapshot where
  uri : String
  range : Lsp.Range
  text : String
  languageId : String
  tokens : Outcome (Array SemanticSpan)
  diagnostics : Array Lsp.Diagnostic
  queries : Array QuerySnapshot
  /-- Prover-observed completeness/hole evidence clipped to this source slice.
  `.unsupported` means no hole observer ran; `.ok #[]` means the profile's hole
  observer ran and observed no holes in this slice (not a kernel proof certificate). -/
  holes : Outcome (Array ObservedHole) := .unsupported

instance : ToJson SourceSnapshot where
  toJson snapshot :=
    let fields := [
      ("uri", toJson snapshot.uri),
      ("range", toJson snapshot.range),
      ("text", toJson snapshot.text),
      ("languageId", toJson snapshot.languageId),
      ("tokens", toJson snapshot.tokens),
      ("diagnostics", toJson snapshot.diagnostics),
      ("queries", toJson snapshot.queries)]
    let fields := match snapshot.holes with
      | .unsupported => fields
      | other => fields ++ [("holes", toJson other)]
    Json.mkObj fields

instance : FromJson SourceSnapshot where
  fromJson? json := do
    let uri ← json.getObjValAs? String "uri"
    let range ← json.getObjValAs? Lsp.Range "range"
    let text ← json.getObjValAs? String "text"
    let languageId ← json.getObjValAs? String "languageId"
    let tokens ← json.getObjValAs? (Outcome (Array SemanticSpan)) "tokens"
    let diagnostics ← json.getObjValAs? (Array Lsp.Diagnostic) "diagnostics"
    let queries ← json.getObjValAs? (Array QuerySnapshot) "queries"
    let holes ← match json.getObjVal? "holes" with
      | .error _ => pure Outcome.unsupported
      | .ok value => fromJson? value
    return { uri, range, text, languageId, tokens, diagnostics, queries, holes }

/-- Canonical CRLF-normalized checked-content digest of `snapshot.text`. -/
def SourceSnapshot.contentHash (snapshot : SourceSnapshot) : String :=
  Rosetta.contentHash snapshot.text

/-- Return `true` when the prover profile's hole observer ran and recorded at least one hole. -/
def SourceSnapshot.hasObservedHoles (snapshot : SourceSnapshot) : Bool :=
  match snapshot.holes with
  | .ok holes => !holes.isEmpty
  | _ => false

/-- Relocatable selector for capturing a `SourceSnapshot` from an existing
workspace or external library document without embedding host filesystem paths. -/
inductive SourceTarget where
  /-- Resolve via `workspace/symbol` (`snapshotSymbol`). -/
  | symbol (name : String) (container? : Option String := none)
  /-- Resolve via a workspace-relative POSIX file path and optional LSP range. -/
  | file (path : String) (range? : Option Lsp.Range := none)
  /-- Resolve via a workspace-relative POSIX file path and inclusive 1-based line
  range `[startLine, endLine]` (valid whether or not the final line ends with a newline). -/
  | fileLines (path : String) (startLine endLine : Nat)
  /-- Resolve via a reference probe (`profile.referenceEnvelope` + `textDocument/definition`),
  capturing full lines `[target.range.start.line, target.range.end.line + extraLines]`. -/
  | definition (reference : String) (extraLines : Nat := 0)
deriving BEq, Inhabited, ToJson, FromJson

private def validateRelativePosixPath (path : String) : Except String Unit := do
  if path.isEmpty || path.contains '\x00' || path.contains '\\' then
    throw s!"source excerpt path must be a nonempty relative POSIX path: {repr path}"
  if path.startsWith "/" then
    throw s!"source excerpt path must be workspace-relative: {repr path}"
  if let drive :: ':' :: _ := path.toList then
    if drive.isAlpha then
      throw s!"source excerpt path must be workspace-relative: {repr path}"
  let segments := path.splitOn "/"
  unless segments.all (fun seg => !seg.isEmpty && seg != "." && seg != "..") do
    throw s!"source excerpt path must not contain empty, '.', or '..' segments: {repr path}"

/-- Validate that a `SourceTarget` is well-formed and contains no absolute or
escaping host filesystem paths. -/
def SourceTarget.validate : SourceTarget → Except String Unit
  | .symbol name container? => do
    if name.trimAscii.isEmpty || name.contains '\x00' then
      throw "source excerpt symbol name must be nonempty without NUL"
    if let some container := container? then
      if container.isEmpty || container.contains '\x00' then
        throw "source excerpt container name must be nonempty without NUL"
  | .file path range? => do
    validateRelativePosixPath path
    if let some range := range? then
      if compare range.start range.end == .gt then
        throw "source excerpt file range is reversed"
  | .fileLines path startLine endLine => do
    validateRelativePosixPath path
    if startLine == 0 then
      throw "source excerpt startLine must be >= 1 (1-based)"
    if endLine < startLine then
      throw s!"source excerpt line range is reversed: {startLine}..{endLine}"
  | .definition reference _ => do
    if reference.trimAscii.isEmpty || reference.contains '\x00' ||
        reference.any (fun c => c == '\n' || c == '\r') then
      throw "source excerpt definition reference must be a nonempty single-line string without NUL"

/-- Relocatable compiled intent for capturing an external/workspace declaration excerpt. -/
structure SourceExcerptRequest where
  key : String
  context : String
  target : SourceTarget
deriving BEq, Inhabited, ToJson, FromJson

/-- Saved external/workspace declaration excerpt stored inside a `Bundle`. -/
structure SourceExcerptSnapshot where
  key : String
  context : String
  target : SourceTarget
  snapshot : SourceSnapshot
deriving ToJson, FromJson

/-- Check whether a saved excerpt matches the requested key, context, and target. -/
def SourceExcerptSnapshot.matchesRequest (saved : SourceExcerptSnapshot)
    (request : SourceExcerptRequest) : Bool :=
  saved.key == request.key && saved.context == request.context && saved.target == request.target

structure ContextObservation where
  key : String
  languageId : String
  /-- Names the evidence collected, not a proof/completeness verdict. -/
  diagnosticCoverage : String
  completion : Json
  /-- Caller-supplied project/server/profile evidence; not freshness validation. -/
  provenance : Json := .null
  generatedDiagnostics : Array Lsp.Diagnostic
deriving ToJson, FromJson

structure Bundle where
  formatRevision : Nat := 3
  requests : Array RequestSnapshot
  contexts : Array ContextObservation
  excerpts : Array SourceExcerptSnapshot := #[]

instance : ToJson Bundle where
  toJson bundle :=
    let fields := [
      ("formatRevision", toJson bundle.formatRevision),
      ("requests", toJson bundle.requests),
      ("contexts", toJson bundle.contexts)]
    let fields := if bundle.excerpts.isEmpty then fields
      else fields ++ [("excerpts", toJson bundle.excerpts)]
    Json.mkObj fields

instance : FromJson Bundle where
  fromJson? json := do
    let formatRevision ← json.getObjValAs? Nat "formatRevision"
    let requests ← json.getObjValAs? (Array RequestSnapshot) "requests"
    let contexts ← json.getObjValAs? (Array ContextObservation) "contexts"
    let excerpts ← match json.getObjVal? "excerpts" with
      | .error _ => pure #[]
      | .ok value => fromJson? value
    return { formatRevision, requests, contexts, excerpts }

/-- Index the authored text and check that each line has an origin. -/
def Request.checkedSourceIndex (request : Request) : Except String SourceIndex := do
  let index := SourceIndex.ofString request.text
  unless request.origins.size == index.lineCount do
    throw s!"invalid authored line map: {request.key}"
  return index

/-- Find the portable snapshot matching `request`'s analyzable content after checking its live line map. -/
def Bundle.find (bundle : Bundle) (request : Request) : Except String RequestSnapshot := do
  discard request.checkedSourceIndex
  let some snapshot := bundle.requests.find? (·.key == request.key)
    | throw s!"missing analysis for {request.key}"
  unless snapshot.matchesRequest request do throw s!"analysis request changed: {request.key}"
  return snapshot

private def validateExcerptRange (key : String) (target : SourceTarget)
    (snapshot : SourceSnapshot) : Except String Unit :=
  match target with
  | .file _ (some expectedRange) =>
    unless snapshot.range == expectedRange do
      throw s!"source excerpt range does not match target: {key}"
  | .file _ none =>
    unless snapshot.range.start == ⟨0, 0⟩ do
      throw s!"whole-file source excerpt must start at line 0, character 0: {key}"
  | .fileLines _ startLine endLine =>
    unless snapshot.range.start == ⟨startLine - 1, 0⟩ &&
        snapshot.range.end.line == endLine - 1 do
      throw s!"source excerpt line range does not match target: {key}"
  | _ => pure ()

/-- Find the saved workspace source excerpt matching `request` after validating its target. -/
def Bundle.findExcerpt (bundle : Bundle) (request : SourceExcerptRequest) :
    Except String SourceExcerptSnapshot := do
  request.target.validate
  let some excerpt := bundle.excerpts.find? (·.key == request.key)
    | throw s!"missing source excerpt for {request.key}"
  unless excerpt.matchesRequest request do throw s!"source excerpt changed: {request.key}"
  validateExcerptRange excerpt.key excerpt.target excerpt.snapshot
  return excerpt

/-- Map each involved text line independently, retaining deindentation gaps. -/
def Request.authoredLocations (request : Request) (range : Lsp.Range)
    (sourceIndex? : Option SourceIndex := none) :
    Except String (Array AuthoredLocation) := do
  let sourceIndex ← match sourceIndex? with
    | some index =>
      unless index.text == request.text do throw "source index does not match request text"
      unless request.origins.size == index.lineCount do
        throw s!"invalid authored line map: {request.key}"
      pure index
    | none => request.checkedSourceIndex
  let some _ := sourceIndex.byteRange? range | throw "invalid request-relative diagnostic range"
  let mut locations := #[]
  for line in [range.start.line:range.end.line + 1] do
    let some origin := request.origins[line]? | throw "request lacks an authored line origin"
    let start := if line == range.start.line then range.start.character else 0
    let some length := sourceIndex.lineLength? line | throw "invalid request-relative diagnostic line"
    let stop := if line == range.end.line then range.end.character else length
    if start < stop || range.start == range.end then
      locations := locations.push {
        uri := origin.uri
        range := { start := ⟨origin.line, origin.character + start⟩,
                   «end» := ⟨origin.line, origin.character + stop⟩ } }
  return locations

private def validateEvidence (sourceIndex : SourceIndex) (tokens : Outcome (Array SemanticSpan))
    (queries : Array QuerySnapshot) (diagnostics : Array Lsp.Diagnostic)
    (holes : Outcome (Array ObservedHole)) (isLocalTarget : String → Bool) : Except String Unit := do
  if let .ok spans := tokens then
    sourceIndex.validateSemanticSpans spans
  for query in queries do
    unless (sourceIndex.byteRange? query.range).isSome do throw "invalid saved query range"
    unless query.localTargets.all isLocalTarget do throw "unknown local definition target"
  for diagnostic in diagnostics do
    unless (sourceIndex.byteRange? diagnostic.range).isSome do
      throw "invalid snapshot-relative diagnostic range"
    if let some fullRange := diagnostic.fullRange? then
      unless (sourceIndex.byteRange? fullRange).isSome do
        throw "invalid snapshot-relative diagnostic fullRange"
  if let .ok entries := holes then
    for hole in entries do
      if hole.label.trimAscii.isEmpty || hole.label.contains '\x00' then
        throw "invalid observed hole label"
      if hole.detail.contains '\x00' then
        throw "invalid observed hole detail"
      unless (sourceIndex.byteRange? hole.range).isSome do
        throw "invalid snapshot-relative observed hole range"

/-- Validate the workspace range and the evidence relative to the captured text.
A standalone slice has no request keys for local targets. -/
def SourceSnapshot.validate (snapshot : SourceSnapshot) : Except String Unit := do
  if snapshot.uri.isEmpty then throw "empty source snapshot URI"
  if compare snapshot.range.start snapshot.range.end == .gt then throw "reversed source snapshot range"
  let sourceIndex := SourceIndex.ofString snapshot.text
  let start := snapshot.range.start
  let endOfText := sourceIndex.endPosition
  let expectedEnd : Lsp.Position :=
    ⟨start.line + endOfText.line, endOfText.character + if endOfText.line == 0 then start.character else 0⟩
  unless snapshot.range.end == expectedEnd do
    throw "source snapshot range does not match the captured text"
  validateEvidence sourceIndex snapshot.tokens snapshot.queries snapshot.diagnostics snapshot.holes
    (fun _ => false)

/-- Decode and validate a saved source snapshot. -/
def SourceSnapshot.parseJson (text : String) : Except String SourceSnapshot := do
  let snapshot : SourceSnapshot ← fromJson? (← Json.parse text)
  snapshot.validate
  return snapshot

/-- Validate a source snapshot and serialize it as formatted JSON. -/
def SourceSnapshot.toJsonString (snapshot : SourceSnapshot) : Except String String := do
  snapshot.validate
  return (toJson snapshot).pretty

/-- Validate the portable boundary before replay, including unique ownership and
request-relative ranges. It does not certify the mathematical content. -/
def Bundle.validate (bundle : Bundle) : Except String Unit := do
  unless bundle.formatRevision == 3 do throw "unsupported analysis bundle revision"
  let mut contextKeys : Std.HashSet String := {}
  for context in bundle.contexts do
    if contextKeys.contains context.key then throw s!"duplicate context: {context.key}"
    contextKeys := contextKeys.insert context.key
  let mut requestContexts : Std.HashMap String String := {}
  for snapshot in bundle.requests do
    if requestContexts.contains snapshot.key then throw s!"duplicate snapshot: {snapshot.key}"
    unless contextKeys.contains snapshot.context do throw s!"missing context: {snapshot.context}"
    requestContexts := requestContexts.insert snapshot.key snapshot.context
  for snapshot in bundle.requests do
    let sourceIndex := SourceIndex.ofString snapshot.text
    validateEvidence sourceIndex snapshot.tokens snapshot.queries snapshot.diagnostics snapshot.holes fun target =>
      requestContexts[target]? == some snapshot.context
  let mut excerptKeys : Std.HashSet String := {}
  for excerpt in bundle.excerpts do
    if excerptKeys.contains excerpt.key then throw s!"duplicate source excerpt: {excerpt.key}"
    unless contextKeys.contains excerpt.context do throw s!"missing context: {excerpt.context}"
    excerpt.target.validate
    excerpt.snapshot.validate
    validateExcerptRange excerpt.key excerpt.target excerpt.snapshot
    excerptKeys := excerptKeys.insert excerpt.key

/-- Decode and validate a saved analysis bundle. -/
def Bundle.parseJson (text : String) : Except String Bundle := do
  let bundle : Bundle ← fromJson? (← Json.parse text)
  bundle.validate
  return bundle

/-- Validate a bundle and serialize it as formatted JSON. -/
def Bundle.toJsonString (bundle : Bundle) : Except String String := do
  bundle.validate
  return (toJson bundle).pretty

end Rosetta
