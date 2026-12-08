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
deriving Inhabited, BEq, ToJson, FromJson

/-- Inert, serializable author intent. Contains neither process configuration nor
results. `origins` describes the lines of `text`, including a final empty line. -/
structure Request where
  key : String
  context : String
  kind : RequestKind
  text : String
  origins : Array LineOrigin
deriving Inhabited, BEq, ToJson, FromJson

/-- Two requests have the same analyzable content regardless of authored file origins. -/
def Request.sameContent (a b : Request) : Bool :=
  a.key == b.key && a.context == b.context && a.kind == b.kind && a.text == b.text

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

/-- Facts for one request; source text is owned by `request` once. -/
structure RequestSnapshot where
  request : Request
  languageId : String
  tokens : Outcome (Array SemanticSpan)
  diagnostics : Array Lsp.Diagnostic
  queries : Array QuerySnapshot
deriving ToJson, FromJson

/-- Portable LSP analysis facts for a range inside a workspace document. -/
structure SourceSnapshot where
  uri : String
  range : Lsp.Range
  text : String
  languageId : String
  tokens : Outcome (Array SemanticSpan)
  diagnostics : Array Lsp.Diagnostic
  queries : Array QuerySnapshot
deriving ToJson, FromJson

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
  formatRevision : Nat := 2
  requests : Array RequestSnapshot
  contexts : Array ContextObservation
deriving ToJson, FromJson

/-- Index the authored text and check that each line has an origin. -/
def Request.checkedSourceIndex (request : Request) : Except String SourceIndex := do
  let index := SourceIndex.ofString request.text
  unless request.origins.size == index.lineCount do
    throw s!"invalid authored line map: {request.key}"
  return index

/-- Reuse this snapshot for unchanged content and bind it to the caller's authored locations. -/
def RequestSnapshot.bind (snapshot : RequestSnapshot) (request : Request) : Except String RequestSnapshot := do
  discard request.checkedSourceIndex
  unless snapshot.request.sameContent request do throw s!"analysis request changed: {request.key}"
  return { snapshot with request }

/-- Reuse evidence for unchanged content and bind it to the caller's authored locations. -/
def Bundle.find (bundle : Bundle) (request : Request) : Except String RequestSnapshot := do
  discard request.checkedSourceIndex
  let some snapshot := bundle.requests.find? (·.request.key == request.key)
    | throw s!"missing analysis for {request.key}"
  snapshot.bind request

/-- Map each involved text line independently, retaining deindentation gaps. -/
def Request.authoredLocations (request : Request) (range : Lsp.Range) :
    Except String (Array AuthoredLocation) := do
  let sourceIndex := SourceIndex.ofString request.text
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
    (isLocalTarget : String → Bool) : Except String Unit := do
  if let .ok spans := tokens then
    sourceIndex.validateSemanticSpans spans
  for query in queries do
    unless (sourceIndex.byteRange? query.range).isSome do throw "invalid saved query range"
    unless query.localTargets.all isLocalTarget do throw "unknown local definition target"
  for diagnostic in diagnostics do
    unless (sourceIndex.byteRange? diagnostic.range).isSome do
      throw "invalid snapshot-relative diagnostic range"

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
  validateEvidence sourceIndex snapshot.tokens snapshot.queries snapshot.diagnostics (fun _ => false)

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
  unless bundle.formatRevision == 2 do throw "unsupported analysis bundle revision"
  let mut contextKeys : Std.HashSet String := {}
  for context in bundle.contexts do
    if contextKeys.contains context.key then throw s!"duplicate context: {context.key}"
    contextKeys := contextKeys.insert context.key
  let mut requestContexts : Std.HashMap String String := {}
  for snapshot in bundle.requests do
    let request := snapshot.request
    if requestContexts.contains request.key then throw s!"duplicate snapshot: {request.key}"
    unless contextKeys.contains request.context do throw s!"missing context: {request.context}"
    requestContexts := requestContexts.insert request.key request.context
  for snapshot in bundle.requests do
    let request := snapshot.request
    let sourceIndex ← request.checkedSourceIndex
    validateEvidence sourceIndex snapshot.tokens snapshot.queries snapshot.diagnostics fun target =>
      requestContexts[target]? == some request.context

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
