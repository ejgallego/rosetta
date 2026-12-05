/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module
public import Rosetta
import Rosetta.FileUri
public section
namespace Rosetta.ProverProfiles
open Lean

/-- Caller-owned process/project configuration; profiles add protocol policy only.
The caller must provide an existing project member and a working server environment. -/
structure Config where
  client : ClientConfig
  readinessTimeoutMs : Nat := 60000
  provenance : Json := .null

private def objectOptions (value : Json) (name : String) : EIO ClientError Json := do
  if value == .null then return Json.mkObj []
  unless value.getObj?.isOk do throw <| ClientError.invalidInput s!"{name} must be an object or null"
  return value

private def isSimpleRustPathSegment (segment : String) : Bool :=
  let isStart (character : Char) :=
    character.isAlpha || character == '_' || character.toNat ≥ 128
  match (segment.dropPrefix "r#").toString.toList with
  | [] => false
  | first :: rest => isStart first && rest.all (fun character => isStart character || character.isDigit)

private def rustReferenceOffset (reference : String) : Nat := Id.run do
  let segments := (reference.dropPrefix "::").toString.splitOn "::"
  if segments.all isSimpleRustPathSegment then
    if let some last := segments.getLast? then
      return reference.utf8ByteSize - last.utf8ByteSize
  return 0

/-- The rust-analyzer profile enables native pull diagnostics and disables check-on-save,
build scripts and proc macros in the initialization options. Readiness observes process-wide
quiescence, which may predate the overlay. The diagnostic request uses the admitted document
handle. Simple paths separated by `::` are queried at the final segment, with optional leading
`::` and raw identifiers. Non-ASCII characters are identifier candidates for rust-analyzer to
validate. Other references start at byte zero. Callers can set `referenceQueryOffset` on the
returned profile for other reference syntax. -/
def rustProfile (config : Config) (key : String) (document : System.FilePath) :
    EIO ClientError ContextProfile := do
  let options ← objectOptions config.client.initializationOptions "initializationOptions"
  let cargo ← objectOptions (options.getObjValD "cargo") "cargo"
  let scripts ← objectOptions (cargo.getObjValD "buildScripts") "cargo.buildScripts"
  let procMacro ← objectOptions (options.getObjValD "procMacro") "procMacro"
  let diagnostics ← objectOptions (options.getObjValD "diagnostics") "diagnostics"
  let experimental ← objectOptions config.client.experimentalCapabilities "experimentalCapabilities"
  let client := { config.client with
    initializationOptions := options.mergeObj <| Json.mkObj [
      ("checkOnSave", toJson false),
      ("cargo", cargo.mergeObj <| Json.mkObj [("buildScripts", scripts.mergeObj <| Json.mkObj [("enable", toJson false)])]),
      ("procMacro", procMacro.mergeObj <| Json.mkObj [("enable", toJson false)]),
      ("diagnostics", diagnostics.mergeObj <| Json.mkObj [("enable", toJson true)])]
    experimentalCapabilities := experimental.mergeObj <| Json.mkObj [("serverStatusNotification", toJson true)]
    retainedNotificationMethods := config.client.retainedNotificationMethods.push "experimental/serverStatus" }
  return {
    key, languageId := "rust", client, document
    referencePrefix := "const _: () = { let _ = ", referenceSuffix := "; };"
    referenceQueryOffset := rustReferenceOffset
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => do
      let status ← doc.client.waitForNotification "experimental/serverStatus" (fun status =>
        (status.getObjValAs? Bool "quiescent").toOption == some true) config.readinessTimeoutMs cancel?
      let params := Json.mkObj [("textDocument", Json.mkObj [("uri", toJson doc.uri)])]
      let report ← doc.request "textDocument/diagnostic" params config.readinessTimeoutMs cancel?
      let diagnostics ← EIO.ofExcept <| (report.getObjValAs? (Array Lsp.Diagnostic) "items").mapError ClientError.protocol
      return {
        coverage := "rust-analyzer native pull diagnostics (cargo check disabled)"
        completion := Json.mkObj [("observedProcessStatus", status),
          ("admittedDocumentVersion", toJson doc.version)]
        diagnostics } }

private def waitForCoqDiagnostics (doc : Document) (timeoutMs : Nat)
    (cancel? : Option Std.CancellationToken) : EIO ClientError DiagnosticSnapshot := do
  let operation := "coq-lsp current-version diagnostics"
  let deadline := (← IO.monoMsNow) + timeoutMs
  repeat
    if let some token := cancel? then
      if ← token.isCancelled then throw <| ClientError.cancelled operation
    if let some snapshot ← doc.diagnostics then
      if snapshot.version? == some doc.version then return snapshot
    if (← IO.monoMsNow) ≥ deadline then throw <| ClientError.deadline operation
    IO.sleep 10
  throw <| ClientError.protocol "unreachable diagnostic wait"

/-- The coq-lsp profile enables automatic checking and final push diagnostics.
It waits for the admitted document version's final push before asking for
`coq/getDocument`. coq-lsp 0.2.4 can leave an earlier request pending if checking
ends in `Failed`. The recorded `Yes` or `Failed` status describes completion,
and the diagnostic set reports errors in the checked portion. -/
def coqProfile (config : Config) (key : String) (document : System.FilePath) :
    EIO ClientError ContextProfile := do
  let options ← objectOptions config.client.initializationOptions "initializationOptions"
  let client := { config.client with initializationOptions := options.mergeObj <| Json.mkObj [
    ("check_only_on_request", toJson false),
    ("eager_diagnostics", toJson false),
    ("send_diags", toJson true)] }
  return {
    key, languageId := "coq", client, document
    referencePrefix := "Check ", referenceSuffix := "."
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => do
      let snapshot ← waitForCoqDiagnostics doc config.readinessTimeoutMs cancel?
      let params := Json.mkObj [("textDocument", Json.mkObj [
        ("uri", toJson doc.uri), ("version", toJson doc.version)])]
      let completion ← doc.request "coq/getDocument" params config.readinessTimeoutMs cancel?
      let status ← EIO.ofExcept <| ((completion.getObjVal? "completed") >>= (·.getObjValAs? (Array String) "status")).mapError ClientError.protocol
      unless status == #["Yes"] || status == #["Failed"] do
        throw <| ClientError.protocol s!"expected terminal coq-lsp completion status: {repr status}"
      return {
        coverage := "coq-lsp final current-version push diagnostics and getDocument", completion
        diagnostics := snapshot.diagnostics } }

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
  readinessTimeoutMs : Nat := 30000
  provenance : Json := .null

private initialize isabelleSerial : Std.Mutex Nat ← Std.Mutex.new 0

private def isabelleMarker (theory : String) : String := theory.toLower ++ "_complete"

private def isabelleTrailer (theory : String) : String :=
  s!"term \"{isabelleMarker theory} :: prop\"\nend\n"

private def isabelleOverlay (root : System.FilePath) (imports : String) :
    EIO ClientError AnalysisOverlay := do
  let serial ← isabelleSerial.atomically do
    let serial ← get
    set (serial + 1)
    return serial
  let theory := s!"Rosetta_{← IO.Process.getPID}_{← IO.monoNanosNow}_{serial}"
  let document := root / (theory ++ ".thy")
  if ← document.pathExists then throw (.invalidInput s!"Isabelle scratch theory already exists: {document}")
  return {
    document, preamble := s!"theory {theory} imports {imports} begin\n"
    postamble := isabelleTrailer theory }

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

private def isabelleEvidence (doc : Document) (timeoutMs : Nat)
    (cancel? : Option Std.CancellationToken) : EIO ClientError DiagnosticEvidence := do
  let some theory := (localFileUriPath? doc.uri).bind System.FilePath.fileStem
    | throw (.invalidInput "expected an Isabelle scratch theory")
  let source := SourceIndex.ofString (← doc.text)
  let trailer := isabelleTrailer theory
  unless source.text.endsWith trailer do throw (.invalidInput "missing Isabelle analysis trailer")
  let start := source.text.utf8ByteSize - trailer.utf8ByteSize + "term \"".utf8ByteSize
  let stop := start + (isabelleMarker theory).utf8ByteSize
  let (complete, tokens) ← try
    let state ← waitForIsabelle doc source start stop timeoutMs cancel?
    let spans ← EIO.ofExcept <| (isabelleSpans source state).mapError ClientError.protocol
    pure (true, Outcome.ok spans)
  catch
    | error@(.deadline _) =>
      -- A header or parser error can prevent execution of the trailer.
      if (← doc.diagnostics).any (fun snapshot => !snapshot.diagnostics.isEmpty) then
        pure (false, Outcome.failed "Isabelle did not reach the analysis trailer")
      else throw error
    | error => throw error
  return {
    coverage := if complete then "Isabelle PIDE through the generated trailer"
      else "Isabelle diagnostics before the analysis trailer"
    completion := Json.mkObj [("uri", toJson doc.uri), ("complete", toJson complete)]
    diagnostics := (← doc.diagnostics).map (·.diagnostics) |>.getD #[]
    tokens? := some tokens }

private def validateIsabelleSource (text : String) : Except String Unit := do
  unless (text.splitOn "\r").drop 1 |>.all (·.startsWith '\n') do
    throw "Isabelle source has a bare CR line ending. Use LF or CRLF."

/-- Analyze code inside a fresh theory with the given imports. Code requests
contain theory commands. Reference requests contain a fact name or a term,
according to termReferences. Each analysis gets a distinct file URI and a
generated trailer whose semantic markup witnesses processing of that overlay.
Isabelle2025-2 retains these theory models after didClose until the server exits. -/
def isabelleProfile (config : IsabelleConfig) (key : String) : EIO ClientError ContextProfile := do
  unless !config.imports.isEmpty && config.imports.all (fun name =>
      !name.isEmpty && name.toList.all (fun c => c >= ' ' && c != '"' && c != '\\')) do
    throw (.invalidInput "expected nonempty Isabelle import names without quotes or backslashes")
  let executable ← if config.executable.isAbsolute || config.executable.toString == "isabelle"
    then pure config.executable else pure ((← IO.currentDir) / config.executable)
  let root ← IO.FS.realPath config.root
  let imports := String.intercalate " " (config.imports.toList.map fun name => "\"" ++ name ++ "\"")
  let args := #["vscode_server", "-o", "vscode_pide_extensions=true",
    "-o", "vscode_caret_perspective=0", "-l", config.logic] ++
    (if config.noBuild then #["-n"] else #[]) ++
    config.sessionDirectories.flatMap (fun dir => #["-d", dir.toString])
  return {
    key, languageId := "isabelle", document := root / "Rosetta.thy"
    client := {
      command := executable.toString, args, root, env := config.env
      timeoutMs := config.timeoutMs, retainedNotificationMethods := #[decorationMethod] }
    referencePrefix := if config.termReferences then "term \\<open>" else "thm "
    referenceSuffix := if config.termReferences then "\\<close>" else ""
    makeOverlay? := some (isabelleOverlay root imports)
    validateSource := validateIsabelleSource
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => isabelleEvidence doc config.readinessTimeoutMs cancel? }

end Rosetta.ProverProfiles
