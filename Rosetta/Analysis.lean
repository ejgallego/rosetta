/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Workspace
public import Rosetta.Document
import Rosetta.FileUri

public section

namespace Rosetta
open Lean

structure DiagnosticEvidence where
  coverage : String
  completion : Json := .null
  diagnostics : Array Lsp.Diagnostic
  /-- Semantic spans in the admitted overlay. None requests standard LSP tokens. -/
  tokens? : Option (Outcome (Array SemanticSpan)) := none

/-- An analysis document and generated text enclosing the composed requests. -/
structure AnalysisOverlay where
  document : System.FilePath
  preamble : String := ""
  postamble : String := ""
  /-- Optional collector bound to this allocated overlay (for example, Isabelle's
  marker-verified PIDE wait for a fresh scratch theory). Defaults to
  `ContextProfile.collectDiagnostics`. -/
  collectDiagnostics? : Option (Document → Option Std.CancellationToken → EIO ClientError DiagnosticEvidence) := none

/-- Reuse a fixed document path and optional generated envelope. -/
def AnalysisOverlay.static (document : System.FilePath) (preamble postamble : String := "") :
    EIO ClientError AnalysisOverlay :=
  pure { document, preamble, postamble }

/-- Profiles supply valid project membership, reference syntax, and diagnostic
readiness. No language switch or process defaults live in the analysis core.
Relative overlay paths resolve against the client's canonical project root.
Rosetta opens the overlay without rewriting the document on disk. -/
structure ContextProfile where
  key : String
  languageId : String
  client : ClientConfig
  /-- Allocate the document and its envelope during analysis preparation. -/
  overlay : EIO ClientError AnalysisOverlay
  /-- Generated text before and after each reference, indexed from zero per overlay. -/
  referenceEnvelope : Nat → String × String := fun _ => ("", "")
  /-- The UTF-8 byte offset of a character inside the authored reference. -/
  referenceQueryOffset : String → Nat := fun _ => 0
  provenance : Json := .null
  /-- Check each authored source before opening the composed overlay. -/
  validateSource : String → Except String Unit := fun _ => pure ()
  /-- Collect profile-specific evidence, observing the analysis token during waits. -/
  collectDiagnostics : Document → Option Std.CancellationToken → EIO ClientError DiagnosticEvidence

/-- Semantic token types eligible for eager hover and definition queries. -/
def defaultQueryTokenTypes : Array String := #[
  "function", "method", "variable", "parameter", "type", "typeParameter", "struct", "enum",
  "enumMember", "class", "interface", "namespace", "property", "macro"]

/-- Live controls for an analysis run. -/
structure AnalysisOptions where
  /-- Upper bound on eager hover/definition query pairs in each code block.
  Explicit reference queries do not consume this budget. -/
  maxQueriesPerCodeBlock : Nat := 32
  /-- Token types to query in code blocks. References are queried independently. -/
  queryTokenTypes : Array String := defaultQueryTokenTypes
  /-- Query `textDocument/definition` alongside hovers. Set to `false` when only
  diagnostics and hovers are needed (such as live editor projection). -/
  includeDefinitions : Bool := true
  /-- Deadline for each feature request, defaulting to `ClientConfig.timeoutMs`. -/
  requestTimeoutMs? : Option Nat := none
  /-- Checked between analysis phases and passed to session startup, diagnostic collection,
  and feature requests. -/
  cancel? : Option Std.CancellationToken := none

private def AnalysisOptions.checkCancelled (options : AnalysisOptions) : EIO ClientError Unit := do
  if let some token := options.cancel? then
    if ← token.isCancelled then throw <| ClientError.cancelled "analysis"

private structure Placement where
  request : Request
  reference? : Option (Lsp.Position × Lsp.Range)

private structure ProbePlacement where
  excerpt : SourceExcerptRequest
  reference : String
  position : Lsp.Position

private structure PreparedContext where
  profile : ContextProfile
  document : System.FilePath
  projection : Projection
  placements : Array Placement
  collectDiagnostics : Document → Option Std.CancellationToken → EIO ClientError DiagnosticEvidence
  probes : Array ProbePlacement := #[]
  probeRegion? : Option (Nat × Nat) := none

private def checkedReferenceOffset (profile : ContextProfile) (text : String) : Except String Nat := do
  let bodyOffset := profile.referenceQueryOffset text
  unless bodyOffset < text.utf8ByteSize do
    throw "reference query offset is outside its text"
  unless (text.pos? ⟨bodyOffset⟩).isSome do
    throw "reference query offset is inside a UTF-8 character"
  return bodyOffset

private def prepare (profile : ContextProfile) (overlay : AnalysisOverlay)
    (requests : Array Request) (defExcerpts : Array SourceExcerptRequest := #[]) :
    Except String PreparedContext := do
  let mut pieces := #[.generated overlay.preamble]
  let mut offset := overlay.preamble.utf8ByteSize
  let mut pending : Array (Request × Option (Nat × Lsp.Range)) := #[]
  let mut referenceIndex := 0
  for request in requests do
    profile.validateSource request.text
    let sourceIndex ← request.checkedSourceIndex
    let range := sourceIndex.fullRange
    let isReference := request.kind == .reference
    let (beforeText, suffix) := if isReference then profile.referenceEnvelope referenceIndex else ("", "")
    if isReference then referenceIndex := referenceIndex + 1
    pieces := pieces.push (.generated beforeText)
    offset := offset + beforeText.utf8ByteSize
    let reference? ← if isReference then do
        let bodyOffset ← checkedReferenceOffset profile request.text
        pure (some (offset + bodyOffset, range))
      else pure none
    pending := pending.push (request, reference?)
    pieces := pieces.push (.source {
      uri := request.key, source := sourceIndex, range })
    pieces := pieces.push (.generated (suffix ++ "\n"))
    offset := offset + request.text.utf8ByteSize + suffix.utf8ByteSize + 1
  let probesStart := offset
  let mut pendingProbes : Array (SourceExcerptRequest × String × Nat) := #[]
  for excerpt in defExcerpts do
    excerpt.target.validate
    let .definition reference _ := excerpt.target
      | throw "internal error: expected definition source excerpt"
    profile.validateSource reference
    let (beforeText, suffix) := profile.referenceEnvelope referenceIndex
    referenceIndex := referenceIndex + 1
    let bodyOffset ← checkedReferenceOffset profile reference
    let probeOffset := offset + beforeText.utf8ByteSize + bodyOffset
    let probeText := beforeText ++ reference ++ suffix ++ "\n"
    pieces := pieces.push (.generated probeText)
    offset := offset + probeText.utf8ByteSize
    pendingProbes := pendingProbes.push (excerpt, reference, probeOffset)
  let probeRegion? := if pendingProbes.isEmpty then none else some (probesStart, offset)
  let projection ← compose (pieces.push (.generated overlay.postamble))
  let placements ← pending.mapM fun (request, reference?) => do
    let reference? ← reference?.mapM fun (offset, range) => do
      let some position := projection.position? offset
        | throw "reference query offset is not an LSP character boundary"
      pure (position, range)
    return { request, reference? }
  let probes ← pendingProbes.mapM fun (excerpt, reference, probeOffset) => do
    let some position := projection.position? probeOffset
      | throw "reference query offset is not an LSP character boundary"
    return { excerpt, reference, position }
  return {
    profile, document := overlay.document, projection, placements
    collectDiagnostics := overlay.collectDiagnostics?.getD profile.collectDiagnostics
    probes, probeRegion? }

private def prepareContext (profile : ContextProfile) (requests : Array Request)
    (defExcerpts : Array SourceExcerptRequest := #[]) :
    EIO ClientError PreparedContext := do
  let overlay ← profile.overlay
  EIO.ofExcept <| (prepare profile overlay requests defExcerpts).mapError ClientError.invalidInput

private def attempt (action : EIO ClientError α) : EIO ClientError (Outcome α) := do
  try return .ok (← action)
  catch error =>
    match error with
    | .unsupported _ => return .unsupported
    | .server .. => return .failed error.toString
    | _ => throw error

private def supports (capabilities : Json) (key : String) : Bool :=
  match capabilities.getObjVal? key with
  | .error _ | .ok .null | .ok (.bool false) => false
  | _ => true

private def query (document : Document) (caps : Json) (projection? : Option Projection)
    (position : Lsp.Position) (range : Lsp.Range) (options : AnalysisOptions)
    (focusKey? : Option String := none) :
    EIO ClientError QuerySnapshot := do
  options.checkCancelled
  let uri := document.uri
  let timeoutMs := options.requestTimeoutMs?.getD document.client.config.timeoutMs
  let hover ← if supports caps "hoverProvider" then
      attempt (document.hover position timeoutMs options.cancel?)
    else pure .unsupported
  options.checkCancelled
  let definitions ← if options.includeDefinitions && supports caps "definitionProvider" then
      attempt (document.definitions position timeoutMs options.cancel?)
    else pure .unsupported
  let mut localTargets := #[]
  if let (some projection, .ok targets) := (projection?, definitions) then
    for target in targets do
      if target.uri != uri then
        let targetDocument? ← document.client.document? target.uri
        unless targetDocument?.any (fun target => target.uri == uri && target.version == document.version) do
          continue
      if let .ok (_, mapped) := projection.mapServerRange target.selectionRange then
        for location in mapped.locations do
          if focusKey?.all (· == location.uri) then
            unless localTargets.contains location.uri do localTargets := localTargets.push location.uri
  return { range, hover, definitions, localTargets }

-- Prepending keeps insertion constant-time. Consumers reverse each group once.
private def prependFor (groups : Std.HashMap String (List α)) (key : String) (value : α) :
    Std.HashMap String (List α) :=
  groups.alter key fun entries => some (value :: entries.getD [])

private structure ProjectedEvidence where
  diagnostics : Std.HashMap String (List Lsp.Diagnostic) := {}
  generatedDiagnostics : List Lsp.Diagnostic := []
  spans : Std.HashMap String (List (SemanticSpan × Lsp.Position)) := {}

private def ProjectedEvidence.addDiagnostic (result : ProjectedEvidence) (projection : Projection)
    (diagnostic : Lsp.Diagnostic) (ignoreGeneratedRange? : Option (Nat × Nat) := none) :
    Except String ProjectedEvidence := do
  let (normalized, mapped) ← projection.mapServerRange diagnostic.range
  let fullMapped? ← diagnostic.fullRange?.mapM projection.mapServerRange
  let mut diagnostics := result.diagnostics
  for location in mapped.locations do
    let fullRange? := match fullMapped? with
      | some (_, fullMapped) =>
        if !fullMapped.containsGenerated then
          match fullMapped.locations with
          | #[fullLoc] => if fullLoc.uri == location.uri then some fullLoc.range else none
          | _ => none
        else none
      | none => none
    diagnostics := prependFor diagnostics location.uri { diagnostic with range := location.range, fullRange? }
  let inIgnoredProbe := match ignoreGeneratedRange? with
    | some (probeStart, probeEnd) =>
      let textLen := projection.text.utf8ByteSize
      let isInsideProbe (r : Lsp.Range) : Bool :=
        match projection.sourceIndex.byteRange? r with
        | some (s, e) =>
          if s == e && s == probeEnd then probeEnd == textLen
          else probeStart ≤ s && e ≤ probeEnd && s < probeEnd
        | none => false
      mapped.locations.isEmpty &&
      isInsideProbe normalized &&
      fullMapped?.all fun (fullNorm, fullMapped) =>
        fullMapped.locations.isEmpty && isInsideProbe fullNorm
    | none => false
  let generatedDiagnostics := if !inIgnoredProbe && (mapped.containsGenerated || mapped.locations.isEmpty) then
    { diagnostic with range := normalized, fullRange? := fullMapped?.map (·.1) } :: result.generatedDiagnostics
  else result.generatedDiagnostics
  return { result with diagnostics, generatedDiagnostics }

private def ProjectedEvidence.addSpan (result : ProjectedEvidence) (projection : Projection)
    (token : SemanticSpan) (clip? : Option Lsp.Range) : Except String ProjectedEvidence := do
  let range := match clip? with
    | none => token.range
    | some clip => {
        start := if compare token.range.start clip.start == .lt then clip.start else token.range.start
        «end» := if compare token.range.end clip.end == .gt then clip.end else token.range.end }
  if compare range.start range.end != .lt then return result
  let mapped ← projection.mapRange range
  if mapped.containsGenerated then return result
  let mut spans := result.spans
  for location in mapped.locations do
    spans := prependFor spans location.uri ({ token with range := location.range }, range.start)
  return { result with spans }

private def collectTokens (document : Document) (index : SourceIndex) (options : AnalysisOptions)
    (evidence? : Option DiagnosticEvidence) (range? : Option Lsp.Range := none) :
    EIO ClientError (Outcome (Array SemanticSpan)) := do
  options.checkCancelled
  match evidence?.bind (·.tokens?) with
  | some outcome =>
    if let .ok spans := outcome then
      EIO.ofExcept <| (index.validateSemanticSpans spans).mapError ClientError.protocol
    return outcome
  | none =>
    let timeoutMs := options.requestTimeoutMs?.getD document.client.config.timeoutMs
    attempt <| document.semanticTokens (range? := range?) (timeoutMs := timeoutMs) (cancel? := options.cancel?)
      (sourceIndex? := some index)

private def projectEvidence (projection : Projection) (tokens : Outcome (Array SemanticSpan))
    (diagnostics : Array Lsp.Diagnostic) (options : AnalysisOptions) (clip? : Option Lsp.Range := none)
    (ignoreGeneratedRange? : Option (Nat × Nat) := none) :
    EIO ClientError ProjectedEvidence := do
  let mut projected : ProjectedEvidence := {}
  for diagnostic in diagnostics do
    options.checkCancelled
    projected ← EIO.ofExcept <|
      (projected.addDiagnostic projection diagnostic ignoreGeneratedRange?).mapError ClientError.protocol
  if let .ok spans := tokens then
    for span in spans do
      options.checkCancelled
      projected ← EIO.ofExcept <| (projected.addSpan projection span clip?).mapError ClientError.protocol
  return projected

private def ProjectedEvidence.spansFor (projected : ProjectedEvidence) (key : String) :
    List (SemanticSpan × Lsp.Position) :=
  (projected.spans[key]?.getD []).reverse

private def ProjectedEvidence.diagnosticsFor (projected : ProjectedEvidence) (key : String) :
    Array Lsp.Diagnostic :=
  (projected.diagnostics[key]?.getD []).reverse.toArray

private def projectedTokens (tokens : Outcome (Array SemanticSpan)) (spans : List (SemanticSpan × Lsp.Position)) :
    Outcome (Array SemanticSpan) :=
  match tokens with
  | .ok _ => .ok (spans.toArray.map (·.1))
  | .unsupported => .unsupported
  | .failed message => .failed message

private def queryTokens (document : Document) (caps : Json) (projection? : Option Projection)
    (spans : List (SemanticSpan × Lsp.Position)) (options : AnalysisOptions)
    (focusKey? : Option String := none) :
    EIO ClientError (Array QuerySnapshot) := do
  let mut queries := #[]
  for (token, position) in spans do
    if queries.size ≥ options.maxQueriesPerCodeBlock then break
    unless options.queryTokenTypes.contains token.tokenType do continue
    queries := queries.push (← query document caps projection? position token.range options focusKey?)
  return queries

private def analyzePreparedDocument (client : Client) (document : Document)
    (prepared : PreparedContext) (options : AnalysisOptions)
    (focusKey? : Option String := none) :
    EIO ClientError (Array RequestSnapshot × ContextObservation × Std.HashMap String DefinitionTarget) := do
  let ⟨profile, _, projection, placements, collectDiag, probes, probeRegion?⟩ := prepared
  options.checkCancelled
  let evidence ← collectDiag document options.cancel?
  let caps ← client.capabilities
  let tokens ← if placements.isEmpty then pure (.ok #[])
    else collectTokens document projection.sourceIndex options (some evidence)
  let projected ← projectEvidence projection tokens evidence.diagnostics options
    (ignoreGeneratedRange? := probeRegion?)
  let mut snapshots := #[]
  for placement in placements do
    options.checkCancelled
    let request := placement.request
    if let some focusKey := focusKey? then
      unless request.key == focusKey do continue
    let spans := projected.spansFor request.key
    let queries ← if let some (position, range) := placement.reference? then
        pure #[← query document caps (some projection) position range options focusKey?]
      else queryTokens document caps (some projection) spans options focusKey?
    snapshots := snapshots.push {
      key := request.key, context := request.context, kind := request.kind, text := request.text
      languageId := document.languageId, tokens := projectedTokens tokens spans, queries
      diagnostics := projected.diagnosticsFor request.key }
  let mut resolvedDefs : Std.HashMap String DefinitionTarget := {}
  if !probes.isEmpty then
    unless supports caps "definitionProvider" do
      throw <| ClientError.unsupported "textDocument/definition"
    let timeoutMs := options.requestTimeoutMs?.getD client.config.timeoutMs
    for probe in probes do
      options.checkCancelled
      let targets ← document.definitions probe.position timeoutMs options.cancel?
      let #[target] := targets
        | throw <| ClientError.invalidInput
            s!"expected unique definition for '{probe.reference}', got {targets.size}"
      let isOverlaySelf ← if sameDocumentUri target.uri document.uri then
          pure true
        else do
          let targetDoc? ← client.document? target.uri
          pure (targetDoc?.any fun d => d.uri == document.uri && d.version == document.version)
      if isOverlaySelf then
        throw <| ClientError.invalidInput
          s!"definition for '{probe.reference}' resolved to composed analysis overlay"
      resolvedDefs := resolvedDefs.insert probe.excerpt.key target
  options.checkCancelled
  -- Verify the document version is still admitted (guards against concurrent edits/closes
  -- when collectDiagnostics supplied tokens directly and no later document RPC ran).
  discard <| document.text
  return (snapshots, {
    key := profile.key, languageId := profile.languageId,
    diagnosticCoverage := evidence.coverage, completion := evidence.completion,
    provenance := profile.provenance, generatedDiagnostics := projected.generatedDiagnostics.reverse.toArray },
    resolvedDefs)

private def analyzeContext (client : Client) (prepared : PreparedContext) (options : AnalysisOptions) :
    EIO ClientError (Array RequestSnapshot × ContextObservation × Std.HashMap String DefinitionTarget) := do
  let ⟨profile, path, projection, _, _, _, _⟩ := prepared
  options.checkCancelled
  let path := if path.isAbsolute then path else client.config.root / path
  let uri := (System.Uri.pathToUri path : String)
  client.withDocument uri profile.languageId projection.text fun document =>
    analyzePreparedDocument client document prepared options

private def snapshotSource (doc : Document) (range? : Option Lsp.Range)
    (options : AnalysisOptions) (evidence? : Option DiagnosticEvidence)
    (docIndex? : Option SourceIndex := none) : EIO ClientError SourceSnapshot := do
  options.checkCancelled
  let text ← doc.text
  let docIndex := match docIndex? with
    | some index => if index.text == text then index else SourceIndex.ofString text
    | none => SourceIndex.ofString text
  let range := range?.getD docIndex.fullRange
  let (projection, sliceIndex) ← EIO.ofExcept <|
    (Projection.slice docIndex doc.uri range).mapError ClientError.invalidInput
  let diagnostics ← match evidence? with
    | some evidence => pure evidence.diagnostics
    | none => pure ((← doc.diagnostics).map (·.diagnostics) |>.getD #[])
  let tokens ← collectTokens doc docIndex options evidence? (range? := some range)
  let projected ← projectEvidence projection tokens diagnostics options (some range)
  let spans := projected.spansFor doc.uri
  let caps ← doc.client.capabilities
  let queries ← queryTokens doc caps none spans options
  let snapshot : SourceSnapshot := {
    uri := doc.uri, range, text := sliceIndex.text, languageId := doc.languageId
    tokens := projectedTokens tokens spans, diagnostics := projected.diagnosticsFor doc.uri, queries }
  options.checkCancelled
  EIO.ofExcept <| snapshot.validate.mapError ClientError.protocol
  return snapshot

/-- Capture a document slice with request-relative evidence and workspace-relative definition targets.
Profile-supplied evidence must describe this admitted version. -/
def snapshotRange (doc : Document) (range : Lsp.Range) (options : AnalysisOptions := {})
    (evidence? : Option DiagnosticEvidence := none) : EIO ClientError SourceSnapshot :=
  snapshotSource doc (some range) options evidence?

/-- Capture the whole admitted document using the same evidence as a range snapshot. -/
def snapshotDocument (doc : Document) (options : AnalysisOptions := {})
    (evidence? : Option DiagnosticEvidence := none) : EIO ClientError SourceSnapshot :=
  snapshotSource doc none options evidence?

/-- Capture a workspace location from a live overlay or an unopened local file, clamping
oversized UTF-16 columns to their line ends. -/
def snapshotLocation (client : Client) (languageId : String) (location : Lsp.Location)
    (options : AnalysisOptions := {})
    (collectDiagnostics? : Option (Document → Option Std.CancellationToken → EIO ClientError DiagnosticEvidence) := none) :
    EIO ClientError SourceSnapshot := do
  options.checkCancelled
  client.withSourceDocument location.uri languageId fun doc => do
    options.checkCancelled
    let docIndex := SourceIndex.ofString (← doc.text)
    let some (clampedRange, _, _) := docIndex.clampedByteRange? location.range
      | throw (.protocol "invalid source range")
    let evidence? ← collectDiagnostics?.mapM fun collect => collect doc options.cancel?
    snapshotSource doc (some clampedRange) options evidence? (docIndex? := some docIndex)

/-- Capture the unique indexed location of a local workspace symbol.
Borrows an open live overlay when present; otherwise opens the file from disk
for the duration of the capture. -/
def snapshotSymbol (client : Client) (languageId name : String) (container? : Option String := none)
    (options : AnalysisOptions := {})
    (collectDiagnostics? : Option (Document → Option Std.CancellationToken → EIO ClientError DiagnosticEvidence) := none) :
    EIO ClientError (Lsp.Location × SourceSnapshot) := do
  options.checkCancelled
  let timeoutMs := options.requestTimeoutMs?.getD client.config.timeoutMs
  let symbol ← client.lookupSymbol name container? timeoutMs options.cancel?
  return (symbol, ← snapshotLocation client languageId symbol options collectDiagnostics?)

private def uniqueByKey [BEq α] (items : Array α) (keyOf : α → String) (label : String)
    (validate : α → Except String Unit) (options : AnalysisOptions) : EIO ClientError (Array α) := do
  let mut unique := #[]
  let mut seen : Std.HashMap String α := {}
  for item in items do
    options.checkCancelled
    EIO.ofExcept <| (validate item).mapError ClientError.invalidInput
    let key := keyOf item
    if let some previous := seen[key]? then
      unless previous == item do throw <| ClientError.invalidInput s!"conflicting {label} identity: {key}"
    else
      seen := seen.insert key item
      unique := unique.push item
  return unique

private def uniqueRequests (requests : Array Request) (options : AnalysisOptions) :
    EIO ClientError (Array Request) :=
  uniqueByKey requests (·.key) "request" (fun _ => pure ()) options

private def uniqueExcerpts (excerpts : Array SourceExcerptRequest) (options : AnalysisOptions) :
    EIO ClientError (Array SourceExcerptRequest) :=
  uniqueByKey excerpts (·.key) "source excerpt" (·.target.validate) options

private def isDefinitionExcerpt (excerpt : SourceExcerptRequest) : Bool :=
  excerpt.target matches .definition ..

private def supportsSemanticTokenRange (caps : Json) : Bool :=
  match (caps.getObjVal? "semanticTokensProvider").toOption with
  | some provider =>
    provider.getObjValD "range" != .null && provider.getObjValD "range" != .bool false
  | none => false

private inductive ExcerptSlice where
  | exact (range? : Option Lsp.Range)
  | clamped (range : Lsp.Range)
  | defLines (range : Lsp.Range) (extraLines : Nat)

private structure ResolvedExcerpt where
  excerpt : SourceExcerptRequest
  uri : String
  canonicalKey? : Option String
  slice : ExcerptSlice

private def canonicalCacheKey? (uri : String) : BaseIO (Option String) := do
  let some path := localFileUriPath? uri | return none
  match ← (IO.FS.realPath path).toBaseIO with
  | .ok canonical => return some ("canon:" ++ canonical.toString)
  | .error _ => return none

private def resolveExcerpt (client : Client) (excerpt : SourceExcerptRequest)
    (resolvedDefs : Std.HashMap String DefinitionTarget) (options : AnalysisOptions) :
    EIO ClientError ResolvedExcerpt := do
  options.checkCancelled
  EIO.ofExcept <| excerpt.target.validate.mapError ClientError.invalidInput
  match excerpt.target with
  | .symbol name container? =>
    let timeoutMs := options.requestTimeoutMs?.getD client.config.timeoutMs
    let symbol ← client.lookupSymbol name container? timeoutMs options.cancel?
    let canonicalKey? ← canonicalCacheKey? symbol.uri
    return { excerpt, uri := symbol.uri, canonicalKey?, slice := .clamped symbol.range }
  | .file relPath range? =>
    let candidate := client.config.root / relPath
    let canonical ← match ← (IO.FS.realPath candidate).toBaseIO with
      | .ok p => pure p
      | .error (.noFileOrDirectory ..) | .error (.inappropriateType ..) =>
        throw <| ClientError.invalidInput s!"source excerpt file not found: {relPath}"
      | .error err => throw <| ClientError.io err
    unless isWithinDirectory client.config.root canonical do
      throw <| ClientError.invalidInput s!"source excerpt path escapes workspace root: {relPath}"
    match ← canonical.metadata.toBaseIO with
    | .ok m =>
      unless m.type == .file do
        throw <| ClientError.invalidInput s!"source excerpt path is not a regular file: {relPath}"
    | .error err => throw <| ClientError.io err
    let uri := (System.Uri.pathToUri canonical : String)
    return {
      excerpt, uri, canonicalKey? := some ("canon:" ++ canonical.toString)
      slice := .exact range? }
  | .definition _ extraLines =>
    let some target := resolvedDefs[excerpt.key]?
      | throw <| ClientError.protocol s!"missing resolved definition target for excerpt: {excerpt.key}"
    let canonicalKey? ← canonicalCacheKey? target.uri
    return { excerpt, uri := target.uri, canonicalKey?, slice := .defLines target.range extraLines }

private def resolveExcerptRange (docIndex : SourceIndex) (slice : ExcerptSlice) :
    EIO ClientError (Option Lsp.Range) :=
  match slice with
  | .exact range? => pure range?
  | .clamped range => do
    let some (clampedRange, _, _) := docIndex.clampedByteRange? range
      | throw (.protocol "invalid source range")
    pure (some clampedRange)
  | .defLines range extraLines => do
    let some (validRange, _, _) := docIndex.clampedByteRange? range
      | throw (.protocol "invalid source range")
    let lastLine := if docIndex.lineCount == 0 then 0 else docIndex.lineCount - 1
    let startLine := validRange.start.line
    let endLine := min (validRange.end.line + extraLines) lastLine
    let endCol := (docIndex.lineLength? endLine).getD 0
    pure (some ⟨⟨startLine, 0⟩, ⟨endLine, endCol⟩⟩)

private structure CachedExcerptDoc where
  doc : Document
  docIndex : SourceIndex
  evidence : DiagnosticEvidence

private def lookupCachedExcerptDoc (cache : Std.HashMap String CachedExcerptDoc)
    (uriKey : String) (canonicalKey? : Option String) : Option CachedExcerptDoc :=
  cache[uriKey]? <|> canonicalKey?.bind (cache[·]?)

private def insertCachedExcerptDoc (cache : Std.HashMap String CachedExcerptDoc)
    (uriKey : String) (canonicalKey? : Option String) (entry : CachedExcerptDoc) :
    Std.HashMap String CachedExcerptDoc :=
  let cache := cache.insert uriKey entry
  match canonicalKey? with
  | some key => cache.insert key entry
  | none => cache

/-- Capture all excerpts for a context strictly in requested order, caching each
opened/borrowed target document inside its lexical `withSourceDocument` scope so
repeated excerpts on the same file open and analyze it once while preserving
earliest-request error precedence and admission-time `.file` validation. -/
private def captureExcerpts (client : Client) (profile : ContextProfile)
    (excerpts : Array SourceExcerptRequest) (resolvedDefs : Std.HashMap String DefinitionTarget)
    (options : AnalysisOptions) : EIO ClientError (Array SourceExcerptSnapshot) := do
  let rec go (idx : Nat) (cache : Std.HashMap String CachedExcerptDoc)
      (acc : Array SourceExcerptSnapshot) : EIO ClientError (Array SourceExcerptSnapshot) := do
    if h : idx < excerpts.size then
      let excerpt := excerpts[idx]
      let resolved ← resolveExcerpt client excerpt resolvedDefs options
      let uriKey := documentUriKey resolved.uri
      if let some cached := lookupCachedExcerptDoc cache uriKey resolved.canonicalKey? then
        let range? ← resolveExcerptRange cached.docIndex resolved.slice
        let snapshot ← snapshotSource cached.doc range? options (some cached.evidence)
          (docIndex? := some cached.docIndex)
        let saved : SourceExcerptSnapshot := {
          key := excerpt.key, context := excerpt.context, target := excerpt.target, snapshot }
        go (idx + 1) cache (acc.push saved)
      else
        client.withSourceDocument resolved.uri profile.languageId fun doc => do
          options.checkCancelled
          let docIndex := SourceIndex.ofString (← doc.text)
          let range? ← resolveExcerptRange docIndex resolved.slice
          let mut evidence ← profile.collectDiagnostics doc options.cancel?
          if let .exact (some r) := resolved.slice then
            discard <| EIO.ofExcept <| (Projection.slice docIndex doc.uri r).mapError ClientError.invalidInput
          if evidence.tokens?.isNone then
            let caps ← client.capabilities
            unless supportsSemanticTokenRange caps do
              let fullTokens ← collectTokens doc docIndex options (some evidence)
              evidence := { evidence with tokens? := some fullTokens }
          let snapshot ← snapshotSource doc range? options (some evidence) (docIndex? := some docIndex)
          let saved : SourceExcerptSnapshot := {
            key := excerpt.key, context := excerpt.context, target := excerpt.target, snapshot }
          let cache := insertCachedExcerptDoc cache uriKey resolved.canonicalKey? { doc, docIndex, evidence }
          go (idx + 1) cache (acc.push saved)
    else
      return acc
  go 0 {} (Array.mkEmpty excerpts.size)

private structure ContextPlan where
  profile : ContextProfile
  prepared? : Option PreparedContext
  excerpts : Array SourceExcerptRequest

private def prepareFullPlan (profiles : Array ContextProfile) (requests : Array Request)
    (excerpts : Array SourceExcerptRequest) (options : AnalysisOptions) :
    EIO ClientError (Array ContextPlan) := do
  let mut contexts := #[]
  let mut reqGroups : Std.HashMap String (List Request) := {}
  let mut excerptGroups : Std.HashMap String (List SourceExcerptRequest) := {}
  for request in requests do
    options.checkCancelled
    unless reqGroups.contains request.context || excerptGroups.contains request.context do
      contexts := contexts.push request.context
    reqGroups := prependFor reqGroups request.context request
  for excerpt in excerpts do
    options.checkCancelled
    unless reqGroups.contains excerpt.context || excerptGroups.contains excerpt.context do
      contexts := contexts.push excerpt.context
    excerptGroups := prependFor excerptGroups excerpt.context excerpt
  let mut plan := #[]
  for context in contexts do
    options.checkCancelled
    let #[profile] := profiles.filter (·.key == context)
      | throw <| ClientError.invalidInput s!"expected one profile for context {context}"
    let ctxReqs := (reqGroups[context]?.getD []).reverse.toArray
    let ctxExcerpts := (excerptGroups[context]?.getD []).reverse.toArray
    let defExcerpts := ctxExcerpts.filter isDefinitionExcerpt
    let prepared? ← if ctxReqs.isEmpty && defExcerpts.isEmpty then pure none
      else pure (some (← prepareContext profile ctxReqs defExcerpts))
    plan := plan.push { profile, prepared?, excerpts := ctxExcerpts }
  return plan

private def runContextPlan (client : Client) (plan : ContextPlan) (options : AnalysisOptions) :
    EIO ClientError (Array RequestSnapshot × ContextObservation × Array SourceExcerptSnapshot) := do
  let (snapshots, observation, resolvedDefs) ← match plan.prepared? with
    | some prepared => analyzeContext client prepared options
    | none =>
      pure (#[], {
        key := plan.profile.key, languageId := plan.profile.languageId
        diagnosticCoverage := "workspace source excerpts", completion := .null
        provenance := plan.profile.provenance, generatedDiagnostics := #[] }, {})
  let captured ← captureExcerpts client plan.profile plan.excerpts resolvedDefs options
  return (snapshots, observation, captured)

private def checkedBundle (bundle : Bundle) (options : AnalysisOptions) : EIO ClientError Bundle := do
  options.checkCancelled
  EIO.ofExcept <| bundle.validate.mapError ClientError.invalidInput
  options.checkCancelled
  return bundle

private def sameClientConfig (expected actual : ClientConfig) : EIO ClientError Bool := do
  if expected == actual then return true
  unless expected == { actual with root := expected.root } do return false
  let canonicalRoot := fun (path : System.FilePath) => do
    match ← (IO.FS.realPath path).toBaseIO with
    | .ok root => pure (some root)
    | .error (.noFileOrDirectory ..) | .error (.inappropriateType ..) => pure none
    | .error error => throw <| ClientError.io error
  match ← canonicalRoot expected.root, ← canonicalRoot actual.root with
  | some leftRoot, some rightRoot => return leftRoot == rightRoot
  | _, _ => return false

private def prepareSessionContext (client : Client) (profile : ContextProfile)
    (requests : Array Request) (options : AnalysisOptions)
    (focusKey? : Option String := none) (excerpts : Array SourceExcerptRequest := #[]) :
    EIO ClientError (Option PreparedContext × Array SourceExcerptRequest) := do
  options.checkCancelled
  unless ← client.matchesConfig profile.client do
    throw <| ClientError.invalidInput "analysis profile does not match the initialized client configuration"
  let unique ← uniqueRequests requests options
  unless unique.all (·.context == profile.key) do
    throw <| ClientError.invalidInput "analysis requests must match the session profile context"
  let uniqueEx ← uniqueExcerpts excerpts options
  unless uniqueEx.all (·.context == profile.key) do
    throw <| ClientError.invalidInput "source excerpts must match the session profile context"
  if let some focusKey := focusKey? then
    unless unique.any (·.key == focusKey) do
      throw <| ClientError.invalidInput s!"focus key '{focusKey}' is not present in analysis requests"
  let defExcerpts := uniqueEx.filter isDefinitionExcerpt
  if unique.isEmpty && defExcerpts.isEmpty then return (none, uniqueEx)
  return (some (← prepareContext profile unique defExcerpts), uniqueEx)

/-- Analyze one context in a caller-owned initialized session. The profile
configuration must match the client's, after canonicalizing the root, and all
requests must name this profile's context. A temporary document is scoped to
analysis. An identical open overlay for the same local file is borrowed with
its original URI and admitted version.
The diagnostic callback receives the analysis token and owns its waits. -/
def analyzeWithClient (client : Client) (profile : ContextProfile) (requests : Array Request)
    (options : AnalysisOptions := {}) (excerpts : Array SourceExcerptRequest := #[]) :
    EIO ClientError Bundle := do
  let (prepared?, uniqueEx) ← prepareSessionContext client profile requests options (excerpts := excerpts)
  if prepared?.isNone && uniqueEx.isEmpty then
    return ← checkedBundle { requests := #[], contexts := #[] } options
  let (snapshots, observation, captured) ← runContextPlan client { profile, prepared?, excerpts := uniqueEx } options
  checkedBundle { requests := snapshots, contexts := #[observation], excerpts := captured } options

/-- Analyze one context using a persistent caller-owned document slot inside an
initialized session. Opens the overlay on first use and updates it in place via
`OwnedDocument.change` on subsequent edits (falling back to close + reopen if
the server does not support document synchronization or the URI/language
changes), keeping per-file workers and incremental snapshots warm across edits.
Updates `ownedRef` immediately on open/change/close so cancellation or errors
never leave a stale handle in the slot. When `focusKey?` is supplied, the full
prefix is elaborated in the overlay while feature queries and returned snapshots
are restricted to that single request key. -/
def analyzeWithDocument (client : Client) (profile : ContextProfile) (requests : Array Request)
    (ownedRef : IO.Ref (Option OwnedDocument)) (options : AnalysisOptions := {})
    (focusKey? : Option String := none) :
    EIO ClientError Bundle := do
  let (some prepared, _) ← prepareSessionContext client profile requests options focusKey?
    | return ← checkedBundle { requests := #[], contexts := #[] } options
  let ⟨_, path, projection, _, _, _, _⟩ := prepared
  let path := if path.isAbsolute then path else client.config.root / path
  let uri := (System.Uri.pathToUri path : String)
  let openFresh : EIO ClientError OwnedDocument := do
    let opened ← client.openDocument uri profile.languageId projection.text
    ownedRef.set (some opened)
    return opened
  let owned ← match ← ownedRef.get with
    | some existing =>
      unless existing.toDocument.belongsTo client do
        throw <| ClientError.invalidInput "owned document does not belong to this client"
      if existing.uri == uri && existing.languageId == profile.languageId then
        if (← existing.text) == projection.text then
          pure existing
        else
          match ← (existing.change projection.text).toBaseIO with
          | .ok updated =>
            ownedRef.set (some updated)
            pure updated
          | .error (.unsupported _) =>
            existing.close
            ownedRef.set none
            openFresh
          | .error err => throw err
      else
        existing.close
        ownedRef.set none
        openFresh
    | none => openFresh
  let (snapshots, observation, _) ← analyzePreparedDocument client owned.toDocument prepared options focusKey?
  checkedBundle { requests := snapshots, contexts := #[observation] } options

/-- Analyze a complete plan once at the generator boundary. Duplicate identical
requests are shared; conflicting identities and unregistered contexts fail.
Prepare all used contexts before creating sessions. Initialization uses the
client configuration and observes the analysis token. Diagnostic callbacks own their waits.
Use `analyzeWithClient` to reuse an initialized session or `analyzeSharedSession`
to run multiple compatible contexts in one session. -/
def analyze (profiles : Array ContextProfile) (requests : Array Request)
    (options : AnalysisOptions := {}) (excerpts : Array SourceExcerptRequest := #[]) :
    EIO ClientError Bundle := do
  options.checkCancelled
  let unique ← uniqueRequests requests options
  let uniqueEx ← uniqueExcerpts excerpts options
  let plan ← prepareFullPlan profiles unique uniqueEx options
  let mut bundle : Bundle := { requests := #[], contexts := #[], excerpts := #[] }
  for ctxPlan in plan do
    options.checkCancelled
    let (snapshots, observation, captured) ← Client.withSession ctxPlan.profile.client (cancel? := options.cancel?) fun client =>
      runContextPlan client ctxPlan options
    bundle := {
      requests := bundle.requests ++ snapshots
      contexts := bundle.contexts.push observation
      excerpts := bundle.excerpts ++ captured }
  checkedBundle bundle options

/-- Analyze multiple contexts sharing a single LSP session. All used contexts
are prepared and verified to share one client configuration (after canonicalizing
roots) before starting the server. Preserves first-seen context order and
deduplicates identical requests and source excerpts like `analyze`. -/
def analyzeSharedSession (profiles : Array ContextProfile) (requests : Array Request)
    (options : AnalysisOptions := {}) (excerpts : Array SourceExcerptRequest := #[]) :
    EIO ClientError Bundle := do
  options.checkCancelled
  let unique ← uniqueRequests requests options
  let uniqueEx ← uniqueExcerpts excerpts options
  let plan ← prepareFullPlan profiles unique uniqueEx options
  let some first := plan[0]?
    | return ← checkedBundle { requests := #[], contexts := #[], excerpts := #[] } options
  for ctxPlan in plan.extract 1 plan.size do
    options.checkCancelled
    unless ← sameClientConfig first.profile.client ctxPlan.profile.client do
      throw <| ClientError.invalidInput
        s!"shared-session profiles '{first.profile.key}' and '{ctxPlan.profile.key}' have incompatible client configurations"
  options.checkCancelled
  let bundle ← Client.withSession first.profile.client (cancel? := options.cancel?) fun client => do
    let mut bundle : Bundle := { requests := #[], contexts := #[], excerpts := #[] }
    for ctxPlan in plan do
      options.checkCancelled
      let (snapshots, observation, captured) ← runContextPlan client ctxPlan options
      bundle := {
        requests := bundle.requests ++ snapshots
        contexts := bundle.contexts.push observation
        excerpts := bundle.excerpts ++ captured }
    return bundle
  checkedBundle bundle options

end Rosetta
