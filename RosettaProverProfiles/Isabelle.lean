/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module
public import RosettaProverProfiles.Common
public import RosettaProverProfiles.Holes
import Rosetta.FileUri
import all RosettaProverProfiles.Common
public section
namespace Rosetta.ProverProfiles
open Lean _root_.Rosetta.ProverProfiles.Internal

/-- Isabelle executable and project settings for a generated scratch theory.
Session directories resolve on the server relative to root. -/
structure IsabelleConfig where
  executable : System.FilePath
  root : System.FilePath
  logic : String := "HOL"
  sessionDirectories : Array System.FilePath := #[]
  imports : Array String := #["Main"]
  /-- Use term cartouches for references. The default emits thm commands for facts. -/
  termReferences : Bool := false
  /-- Use prebuilt session heaps by default. -/
  noBuild : Bool := true
  env : Array (String × Option String) := #[]
  timeoutMs : Nat := 60000
  /-- Per-stage shutdown grace timeout in milliseconds for Isabelle JVM/PolyML teardown. -/
  closeTimeoutMs : Nat := 5000
  readinessTimeoutMs : Nat := 30000
  provenance : Json := .null

private initialize isabelleSerial : Std.Mutex Nat ← Std.Mutex.new 0

private def isabelleMarker (theory : String) : String := theory.toLower ++ "_complete"

private def isabelleTrailer (theory : String) : String :=
  s!"term \"{isabelleMarker theory} :: prop\"\nend\n"

private def decorationMethod : String := "PIDE/decoration"

private def decorationClasses : Array String := #[
  "text_main", "text_keyword1", "text_keyword2", "text_keyword3", "text_quasi_keyword",
  "text_improper", "text_operator", "text_tfree", "text_tvar", "text_free", "text_skolem",
  "text_bound", "text_var", "text_inner_numeral", "text_inner_quoted", "text_inner_cartouche",
  "text_comment1", "text_comment2", "text_comment3", "text_dynamic", "text_class_parameter",
  "text_antiquote", "text_raw_text", "text_plain_text"]

private def idleClasses : Array String := #[
  "background_unprocessed1", "background_running1", "background_canceled",
  "text_overview_unprocessed", "text_overview_running"]

private abbrev Decorations := Std.HashMap String (Array Json)

private def decorationRange (item : Json) : Except String Lsp.Range := do
  let #[sl, sc, el, ec] ← item.getObjValAs? (Array Nat) "range"
    | throw "expected a four-coordinate Isabelle decoration range"
  return ⟨⟨sl, sc⟩, ⟨el, ec⟩⟩

private def decodeDecorations (params : Json) (state : Decorations) :
    Except String Decorations := do
  let mut state := state
  for entry in ← params.getObjValAs? (Array Json) "entries" do
    let key ← entry.getObjValAs? String "type"
    let items ← entry.getObjValAs? (Array Json) "content"
    state := state.insert key items
  return state

private def waitForIsabelle (doc : Document) (source : SourceIndex) (markerStart markerStop : Nat)
    (timeoutMs : Nat) (cancel? : Option Std.CancellationToken) : EIO ClientError Decorations := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let mut state : Decorations := {}
  let mut cursor? := none
  repeat
    if let some token := cancel? then
      if ← token.isCancelled then throw (.cancelled decorationMethod)
    -- The diagnostic snapshot also checks transport and document liveness.
    discard doc.diagnostics
    let (messages, dropped) ← doc.client.notifications
    let cursor := cursor?.getD dropped
    if cursor < dropped then throw (.protocol "Isabelle decoration journal lost updates")
    for message in messages.extract (cursor - dropped) messages.size do
      if message.getObjValD "method" != toJson decorationMethod then continue
      let params := message.getObjValD "params"
      unless (params.getObjValAs? String "uri").toOption.any (sameDocumentUri doc.uri) do
        continue
      state ← EIO.ofExcept <| (decodeDecorations params state).mapError ClientError.protocol
    cursor? := some (dropped + messages.size)
    -- Each entry replaces a whole class. Empty idle classes alone can arrive
    -- before Isabelle has processed any commands in this overlay.
    if decorationClasses.all state.contains &&
        idleClasses.all (fun key => state[key]?.any (·.isEmpty)) &&
        (state["text_free"]?.getD #[]).any (fun item =>
          (decorationRange item).toOption.bind source.byteRange? == some (markerStart, markerStop)) then
      return state
    if (← IO.monoMsNow) ≥ deadline then throw (.deadline decorationMethod)
    IO.sleep 20
  throw (.protocol "unreachable Isabelle decoration wait")

private def isabelleTokenType (key : String) : Option String :=
  match key with
  | "text_keyword1" | "text_keyword2" | "text_keyword3" | "text_quasi_keyword" => some "keyword"
  | "text_operator" => some "operator"
  | "text_tfree" | "text_tvar" => some "typeParameter"
  | "text_free" | "text_bound" | "text_skolem" | "text_var" => some "variable"
  | "text_class_parameter" => some "parameter"
  | "text_inner_numeral" => some "number"
  | "text_inner_quoted" | "text_inner_cartouche" => some "string"
  | "text_comment1" | "text_comment2" | "text_comment3" => some "comment"
  | _ => none

private def isabelleSpans (source : SourceIndex) (decorations : Decorations) :
    Except String (Array SemanticSpan) := do
  let mut spans : Array SemanticSpan := #[]
  for (key, items) in decorations.toList do
    let some tokenType := isabelleTokenType key | continue
    for item in items do
      let range ← decorationRange item
      unless (source.byteRange? range).isSome do throw "invalid Isabelle decoration range"
      for line in [range.start.line : range.end.line + 1] do
        let first := if line == range.start.line then range.start.character else 0
        let last := if line == range.end.line then range.end.character
          else (source.lineLength? line).getD 0
        if first < last then
          spans := spans.push ⟨⟨⟨line, first⟩, ⟨line, last⟩⟩, tokenType, #[]⟩
  let sorted := spans.qsort fun left right => compare left.range.start right.range.start == .lt
  source.validateSemanticSpans sorted
  return sorted

private def validateIsabelleSource (text : String) : Except String Unit :=
  validateNoBareCR "Isabelle" text

private def isabelleSourceEvidence (doc : Document) : EIO ClientError DiagnosticEvidence := do
  let text ← doc.text
  EIO.ofExcept <| (validateIsabelleSource text).mapError ClientError.invalidInput
  return {
    coverage := "Isabelle source theory without generated analysis trailer (decorations unverified)"
    completion := Json.mkObj [("uri", toJson doc.uri), ("complete", toJson false)]
    diagnostics := (← doc.diagnostics).map (·.diagnostics) |>.getD #[]
    tokens? := some .unsupported
    holes := .ok (observeIsabelleHoles text) }

private def isabelleScratchEvidence (doc : Document) (expectedUri theory : String) (timeoutMs : Nat)
    (cancel? : Option Std.CancellationToken) : EIO ClientError DiagnosticEvidence := do
  let text ← doc.text
  EIO.ofExcept <| (validateIsabelleSource text).mapError ClientError.invalidInput
  let source := SourceIndex.ofString text
  let trailer := isabelleTrailer theory
  unless sameDocumentUri doc.uri expectedUri && (← doc.isInitialVersion) &&
      source.text.endsWith trailer do
    return ← isabelleSourceEvidence doc
  let start := source.text.utf8ByteSize - trailer.utf8ByteSize + "term \"".utf8ByteSize
  let stop := start + (isabelleMarker theory).utf8ByteSize
  let (complete, tokens, holes) ← try
    let state ← waitForIsabelle doc source start stop timeoutMs cancel?
    let spans ← EIO.ofExcept <| (isabelleSpans source state).mapError ClientError.protocol
    let mut improperRanges : Array Lsp.Range := #[]
    for item in state["text_improper"]?.getD #[] do
      let r ← EIO.ofExcept <| (decorationRange item).mapError ClientError.protocol
      unless (source.byteRange? r).isSome do
        throw (.protocol "invalid Isabelle decoration range")
      improperRanges := improperRanges.push r
    let observed := observeIsabellePideHoles source improperRanges
    pure (true, Outcome.ok spans, Outcome.ok observed)
  catch
    | error@(.deadline _) =>
      -- A header or parser error can prevent execution of the trailer.
      if (← doc.diagnostics).any (fun snapshot => !snapshot.diagnostics.isEmpty) then
        pure (false, Outcome.failed "Isabelle did not reach the analysis trailer",
          Outcome.failed "Isabelle did not reach the analysis trailer")
      else throw error
    | error => throw error
  return {
    coverage := if complete then "Isabelle PIDE through the generated trailer"
      else "Isabelle diagnostics before the analysis trailer"
    completion := Json.mkObj [("uri", toJson doc.uri), ("complete", toJson complete)]
    diagnostics := (← doc.diagnostics).map (·.diagnostics) |>.getD #[]
    tokens? := some tokens
    holes }

private def isabelleOverlay (root : System.FilePath) (imports : String) (readinessTimeoutMs : Nat) :
    EIO ClientError AnalysisOverlay := do
  let serial ← isabelleSerial.atomically do
    let serial ← get
    set (serial + 1)
    return serial
  let theory := s!"Rosetta_{← IO.Process.getPID}_{← IO.monoNanosNow}_{serial}"
  let document := root / (theory ++ ".thy")
  if ← document.pathExists then throw (.invalidInput s!"Isabelle scratch theory already exists: {document}")
  let uri := (System.Uri.pathToUri document : String)
  return {
    document, preamble := s!"theory {theory} imports {imports} begin\n"
    postamble := isabelleTrailer theory
    collectDiagnostics? := some fun doc cancel? =>
      isabelleScratchEvidence doc uri theory readinessTimeoutMs cancel? }

/-- Configure Isabelle's vscode_server for the requested session and project. -/
def isabelleClientConfig (config : IsabelleConfig) : EIO ClientError ClientConfig := do
  unless !config.imports.isEmpty && config.imports.all (fun name =>
      !name.isEmpty && name.toList.all (fun c => c >= ' ' && c != '"' && c != '\\')) do
    throw (.invalidInput "expected nonempty Isabelle import names without quotes or backslashes")
  let executable ← if config.executable.isAbsolute || config.executable.toString == "isabelle"
    then pure config.executable else pure ((← IO.currentDir) / config.executable)
  let root ← IO.FS.realPath config.root
  let args := #["vscode_server", "-o", "vscode_pide_extensions=true",
    "-o", "vscode_caret_perspective=0", "-l", config.logic] ++
    (if config.noBuild then #["-n"] else #[]) ++
    config.sessionDirectories.flatMap (fun dir => #["-d", dir.toString])
  return {
    command := executable.toString, args, root, env := config.env
    timeoutMs := config.timeoutMs, closeTimeoutMs := config.closeTimeoutMs
    retainedNotificationMethods := #[decorationMethod] }

/-- Analyze code inside a fresh theory with the given imports. Code requests
contain theory commands. Reference requests contain a fact name or a term,
according to termReferences. Each analysis gets a distinct file URI and a
generated trailer whose semantic markup witnesses processing of that overlay.
Isabelle2025-2 retains these theory models after didClose until the server exits. -/
def isabelleProfile (key : String) (config : IsabelleConfig) : EIO ClientError ContextProfile := do
  let client ← isabelleClientConfig config
  let imports := String.intercalate " " (config.imports.toList.map fun name => "\"" ++ name ++ "\"")
  return {
    key, languageId := "isabelle", client
    overlay := isabelleOverlay client.root imports config.readinessTimeoutMs
    referenceEnvelope := fun _ =>
      if config.termReferences then ("term \\<open>", "\\<close>") else ("thm ", "")
    validateSource := validateIsabelleSource
    provenance := config.provenance
    collectDiagnostics := fun doc _ => isabelleSourceEvidence doc }

/-- High-level Isabelle session settings for running fact (`thm`) and optional
term (`term \<open>...\<close>`) contexts inside a single `isabelle vscode_server`
session. -/
structure IsabelleSessionConfig where
  /-- Path to the `isabelle` executable. When `none`, reads `ISABELLE` from the
  environment and falls back to `"isabelle"` on `PATH`. -/
  executable? : Option System.FilePath := none
  /-- Existing directory used as the Isabelle server root for virtual scratch
  theories. When `none`, uses `workspaceRoot?` (or the current directory). -/
  root? : Option System.FilePath := none
  /-- Isabelle logic session (default `"HOL"`). -/
  logic : String := "HOL"
  /-- Additional Isabelle session directories passed via `-d`. -/
  sessionDirectories : Array System.FilePath := #[]
  /-- Base theories imported by the generated scratch theory. -/
  imports : Array String := #["Main"]
  /-- Rosetta context name for Isabelle code blocks and fact (`thm`) references. -/
  context : String := "isabelle"
  /-- Optional Rosetta context name for Isabelle term references, analyzed in
  the same server session when present. -/
  termContext? : Option String := some "isabelle-terms"
  /-- Use prebuilt session heaps by default (`-n`). -/
  noBuild : Bool := true
  /-- Environment variable overrides passed to `isabelle vscode_server`. -/
  env : Array (String × Option String) := #[]
  /-- Per-request LSP timeout in milliseconds. -/
  timeoutMs : Nat := 60000
  /-- Per-stage shutdown grace timeout in milliseconds for Isabelle JVM/PolyML teardown. -/
  closeTimeoutMs : Nat := 5000
  /-- Timeout waiting for Isabelle PIDE to process the generated trailer. -/
  readinessTimeoutMs : Nat := 30000
  /-- Optional caller-owned provenance JSON stored in the saved bundle. -/
  provenance : Json := .null

/-- Validate and normalize the configured Isabelle fact and optional term context names. -/
def IsabelleSessionConfig.validateContexts (cfg : IsabelleSessionConfig) :
    Except String (String × Option String) := do
  let factCtx := cfg.context.trimAscii.toString
  if factCtx.isEmpty then
    throw "Isabelle fact context name must be non-empty"
  let termCtx? ← match cfg.termContext? with
    | none => pure none
    | some raw =>
      let trimmed := raw.trimAscii.toString
      if trimmed.isEmpty then
        throw "Isabelle term context name must be non-empty"
      if trimmed == factCtx then
        throw s!"Isabelle fact context and term context must be distinct (both are '{factCtx}')"
      pure (some trimmed)
  return (factCtx, termCtx?)

/-- Resolve the `isabelle` executable path from `cfg.executable?`, the `ISABELLE`
environment variable, or `"isabelle"` on `PATH`. -/
def IsabelleSessionConfig.resolveExecutable (cfg : IsabelleSessionConfig) :
    EIO ClientError System.FilePath := do
  match cfg.executable? with
  | some exe =>
    if exe.toString.trimAscii.isEmpty then
      throw (.invalidInput "Isabelle executable path must be non-empty")
    return exe
  | none =>
    match ← IO.getEnv "ISABELLE" with
    | some envExe =>
      if envExe.trimAscii.isEmpty then return "isabelle"
      else return System.FilePath.mk envExe
    | none => return "isabelle"

/-- Lower `IsabelleSessionConfig` into a validated `IsabelleConfig`. -/
def IsabelleSessionConfig.toProverConfig (cfg : IsabelleSessionConfig)
    (termReferences : Bool := false)
    (workspaceRoot? : Option System.FilePath := none) :
    EIO ClientError IsabelleConfig := do
  let logic := cfg.logic.trimAscii.toString
  if logic.isEmpty then
    throw (.invalidInput "Isabelle logic session must be non-empty")
  let executable ← cfg.resolveExecutable
  let rootDir ← match cfg.root?, workspaceRoot? with
    | some dir, _ => pure dir
    | none, some dir => pure dir
    | none, none => IO.currentDir
  let rootMeta ← match ← rootDir.metadata.toBaseIO with
    | .ok m => pure m
    | .error (.noFileOrDirectory ..) =>
      throw (.invalidInput s!"Isabelle root directory '{rootDir}' does not exist")
    | .error err => throw (.io err)
  unless rootMeta.type == .dir do
    throw (.invalidInput s!"Isabelle root path '{rootDir}' is not a directory")
  let root ← IO.FS.realPath rootDir
  return {
    executable, root, logic
    sessionDirectories := cfg.sessionDirectories
    imports := cfg.imports
    termReferences
    noBuild := cfg.noBuild
    env := cfg.env
    timeoutMs := cfg.timeoutMs
    closeTimeoutMs := cfg.closeTimeoutMs
    readinessTimeoutMs := cfg.readinessTimeoutMs
    provenance := cfg.provenance
  }

/-- Build composable Rosetta `ContextProfile`s for `cfg.context` (and
`cfg.termContext?` when configured), suitable for `Rosetta.analyze` alongside
other prover profiles. -/
def IsabelleSessionConfig.toProfiles (cfg : IsabelleSessionConfig)
    (workspaceRoot? : Option System.FilePath := none) :
    EIO ClientError (Array ContextProfile) := do
  let (factCtx, termCtx?) ← EIO.ofExcept <| cfg.validateContexts.mapError ClientError.invalidInput
  let factProverCfg ← cfg.toProverConfig (termReferences := false) workspaceRoot?
  let factProfile ← isabelleProfile factCtx factProverCfg
  let mut profiles := #[factProfile]
  if let some termCtx := termCtx? then
    let termProfile ← isabelleProfile termCtx { factProverCfg with termReferences := true }
    profiles := profiles.push termProfile
  return profiles

/-- Analyze Isabelle requests in a single `isabelle vscode_server` session,
sharing that session across `cfg.context` (code blocks + fact references) and
`cfg.termContext?` (term references) whenever both appear. Validates cancellation,
context membership, request identity uniqueness, source line endings, line maps,
and reference query offsets before starting any server via `Rosetta.analyzeSharedSession`. -/
def analyzeIsabelleRequests (requests : Array Request)
    (cfg : IsabelleSessionConfig := {})
    (options : AnalysisOptions := {})
    (workspaceRoot? : Option System.FilePath := none)
    (excerpts : Array SourceExcerptRequest := #[]) :
    EIO ClientError Bundle := do
  if let some token := options.cancel? then
    if ← token.isCancelled then
      throw (.cancelled "analysis")
  let (factCtx, termCtx?) ← EIO.ofExcept <| cfg.validateContexts.mapError ClientError.invalidInput
  let checkCtx (ctx : String) : EIO ClientError Unit := do
    unless ctx == factCtx || termCtx? == some ctx do
      let expectedDesc := match termCtx? with
        | some termCtx => s!"'{factCtx}' or '{termCtx}'"
        | none => s!"'{factCtx}'"
      throw (.invalidInput s!"unexpected Rosetta context '{ctx}' (expected {expectedDesc})")
  for req in requests do checkCtx req.context
  for ex in excerpts do checkCtx ex.context
  if requests.isEmpty && excerpts.isEmpty then
    return { requests := #[], contexts := #[], excerpts := #[] }
  let profiles ← cfg.toProfiles workspaceRoot?
  Rosetta.analyzeSharedSession profiles requests options excerpts

end Rosetta.ProverProfiles
