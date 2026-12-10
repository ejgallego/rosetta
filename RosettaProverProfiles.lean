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

private def isIdentifierCandidate (segment : String) : Bool :=
  let isStart (character : Char) :=
    character.isAlpha || character == '_' || character.toNat ≥ 128
  match segment.toList with
  | [] => false
  | first :: rest => isStart first && rest.all (fun character => isStart character || character.isDigit)

private def qualifiedReferenceOffset (sep : String) (dropLeading? : Option String)
    (isSegment : String → Bool) (reference : String) : Nat := Id.run do
  let stripped := match dropLeading? with
    | some p => (reference.dropPrefix p).toString
    | none => reference
  let segments := stripped.splitOn sep
  if segments.all isSegment then
    if let some last := segments.getLast? then
      return reference.utf8ByteSize - last.utf8ByteSize
  return 0

private def rustReferenceOffset : String → Nat :=
  qualifiedReferenceOffset "::" (some "::") fun segment =>
    isIdentifierCandidate (segment.dropPrefix "r#").toString

private def clangdReferenceOffset : String → Nat :=
  qualifiedReferenceOffset "::" (some "::") isIdentifierCandidate

private def isLeanIdentifierSegment (segment : String) : Bool :=
  match segment.toList with
  | [] => false
  | first :: rest => Lean.isIdFirst first && rest.all Lean.isIdRest

private def leanReferenceOffset : String → Nat :=
  qualifiedReferenceOffset "." none isLeanIdentifierSegment

private def validateNoBareCR (language text : String) : Except String Unit := do
  unless (text.splitOn "\r").drop 1 |>.all (·.startsWith '\n') do
    throw s!"{language} source has a bare CR line ending. Use LF or CRLF."

structure RustConfig extends Config where
  document : System.FilePath

structure CoqConfig extends Config where
  document : System.FilePath

structure ClangdConfig extends Config where
  document : System.FilePath
  languageId : String := "cpp"
  compileCommandsDir? : Option System.FilePath := none
  backgroundIndex : Bool := false
  preamble : String := ""

/-- Lean 4 server and overlay configuration. Set `document?` to a fixed project
member or stable virtual path (e.g. `some "_RosettaLive.lean"`) so persistent
live sessions reuse one warm Lean file worker via `didChange`. Leave it `none`
to open a fresh virtual scratch path per analysis without writing to disk. -/
structure LeanConfig extends Config where
  document? : Option System.FilePath := none
  preamble : String := ""

/-- Enable rust-analyzer native diagnostics and disable check-on-save, build scripts and proc macros. -/
def rustClientConfig (client : ClientConfig) : EIO ClientError ClientConfig := do
  let options ← objectOptions client.initializationOptions "initializationOptions"
  let cargo ← objectOptions (options.getObjValD "cargo") "cargo"
  let scripts ← objectOptions (cargo.getObjValD "buildScripts") "cargo.buildScripts"
  let procMacro ← objectOptions (options.getObjValD "procMacro") "procMacro"
  let diagnostics ← objectOptions (options.getObjValD "diagnostics") "diagnostics"
  let experimental ← objectOptions client.experimentalCapabilities "experimentalCapabilities"
  return { client with
    initializationOptions := options.mergeObj <| Json.mkObj [
      ("checkOnSave", toJson false),
      ("cargo", cargo.mergeObj <| Json.mkObj [("buildScripts", scripts.mergeObj <| Json.mkObj [("enable", toJson false)])]),
      ("procMacro", procMacro.mergeObj <| Json.mkObj [("enable", toJson false)]),
      ("diagnostics", diagnostics.mergeObj <| Json.mkObj [("enable", toJson true)])]
    experimentalCapabilities := experimental.mergeObj <| Json.mkObj [("serverStatusNotification", toJson true)]
    retainedNotificationMethods := client.retainedNotificationMethods.push "experimental/serverStatus" }

private def remainingTime (operation : String) (deadline : Nat) : EIO ClientError Nat := do
  let now ← IO.monoMsNow
  if now ≥ deadline then throw (.deadline operation)
  return deadline - now

/-- Observe process-wide quiescence, then pull diagnostics for this admitted document
using the same deadline. -/
def rustDiagnostics (doc : Document) (timeoutMs : Nat := 60000)
    (cancel? : Option Std.CancellationToken := none) : EIO ClientError DiagnosticEvidence := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let status ← doc.client.waitForNotification "experimental/serverStatus" (fun status =>
    (status.getObjValAs? Bool "quiescent").toOption == some true) timeoutMs cancel?
  let params := Json.mkObj [("textDocument", Json.mkObj [("uri", toJson doc.uri)])]
  let report ← doc.request "textDocument/diagnostic" params
    (← remainingTime "textDocument/diagnostic" deadline) cancel?
  let diagnostics ← EIO.ofExcept <| (report.getObjValAs? (Array Lsp.Diagnostic) "items").mapError ClientError.protocol
  return {
    coverage := "rust-analyzer native pull diagnostics (cargo check disabled)"
    completion := Json.mkObj [("observedProcessStatus", status),
      ("admittedDocumentVersion", toJson doc.version)]
    diagnostics }

/-- Analyze an existing Rust project member. Simple qualified references query the final
segment, including Rust raw identifiers. Set referenceQueryOffset for other expressions. -/
def rustProfile (key : String) (config : RustConfig) : EIO ClientError ContextProfile := do
  return {
    key, languageId := "rust", client := ← rustClientConfig config.client
    overlay := AnalysisOverlay.static config.document
    referenceEnvelope := fun _ => ("const _: () = { let _ = ", "; };")
    referenceQueryOffset := rustReferenceOffset
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => rustDiagnostics doc config.readinessTimeoutMs cancel? }

private def waitForVersionDiagnostics (operation : String) (doc : Document) (deadline : Nat)
    (cancel? : Option Std.CancellationToken) : EIO ClientError DiagnosticSnapshot := do
  repeat
    if let some token := cancel? then
      if ← token.isCancelled then throw <| ClientError.cancelled operation
    if let some snapshot ← doc.diagnostics then
      if snapshot.version? == some doc.version then return snapshot
    let now ← IO.monoMsNow
    if now ≥ deadline then throw <| ClientError.deadline operation
    IO.sleep (min 10 (deadline - now)).toUInt32
  throw <| ClientError.protocol "unreachable diagnostic wait"

/-- Enable automatic checking and final push diagnostics in coq-lsp. -/
def coqClientConfig (client : ClientConfig) : EIO ClientError ClientConfig := do
  let options ← objectOptions client.initializationOptions "initializationOptions"
  return { client with initializationOptions := options.mergeObj <| Json.mkObj [
    ("check_only_on_request", toJson false),
    ("eager_diagnostics", toJson false),
    ("send_diags", toJson true)] }

/-- Wait for the admitted version's final push before asking for the terminal
coq/getDocument result. Both steps share a deadline. An earlier request can
remain pending after a failure. -/
def coqDiagnostics (doc : Document) (timeoutMs : Nat := 60000)
    (cancel? : Option Std.CancellationToken := none) : EIO ClientError DiagnosticEvidence := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let snapshot ← waitForVersionDiagnostics "coq-lsp current-version diagnostics" doc deadline cancel?
  let params := Json.mkObj [("textDocument", Json.mkObj [
    ("uri", toJson doc.uri), ("version", toJson doc.version)])]
  let completion ← doc.request "coq/getDocument" params (← remainingTime "coq/getDocument" deadline) cancel?
  let status ← EIO.ofExcept <| ((completion.getObjVal? "completed") >>= (·.getObjValAs? (Array String) "status")).mapError ClientError.protocol
  unless status == #["Yes"] || status == #["Failed"] do
    throw <| ClientError.protocol s!"expected terminal coq-lsp completion status: {repr status}"
  return {
    coverage := "coq-lsp final current-version push diagnostics and getDocument", completion
    diagnostics := snapshot.diagnostics }

/-- Analyze an existing Rocq project member and query references with Check. -/
def coqProfile (key : String) (config : CoqConfig) : EIO ClientError ContextProfile := do
  return {
    key, languageId := "coq", client := ← coqClientConfig config.client
    overlay := AnalysisOverlay.static config.document
    referenceEnvelope := fun _ => ("Check ", ".")
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => coqDiagnostics doc config.readinessTimeoutMs cancel? }

/-- Configure clangd's compilation database and background index, using UTF-16 offsets.
Relative database directories resolve against the client's project root. -/
def clangdClientConfig (client : ClientConfig) (compileCommandsDir? : Option System.FilePath := none)
    (backgroundIndex : Bool := false) : EIO ClientError ClientConfig := do
  for arg in client.args do
    let flag := (arg.splitOn "=").head!
    if #["--offset-encoding", "-offset-encoding", "--compile-commands-dir", "-compile-commands-dir",
        "--background-index", "-background-index"].contains flag then
      throw (.invalidInput s!"configure clangd flag {flag} through clangdClientConfig")
  let mut args := client.args ++ #["--offset-encoding=utf-16",
    if backgroundIndex then "--background-index" else "--background-index=false"]
  if let some dir := compileCommandsDir? then
    if dir.toString.isEmpty || dir.toString.contains '\x00' then
      throw (.invalidInput "clangd compilation database directory must be a nonempty path without NUL")
    let dir ← if dir.isAbsolute then pure dir else do
      let root ← IO.FS.realPath client.root
      pure (root / dir)
    args := args.push s!"--compile-commands-dir={dir}"
  return { client with args }

/-- Await clangd's push diagnostics for the admitted document version. -/
def clangdDiagnostics (doc : Document) (timeoutMs : Nat := 60000)
    (cancel? : Option Std.CancellationToken := none) : EIO ClientError DiagnosticEvidence := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  let snapshot ← waitForVersionDiagnostics "clangd current-version diagnostics" doc deadline cancel?
  return {
    coverage := "clangd current-version push diagnostics"
    completion := Json.mkObj [("admittedDocumentVersion", toJson doc.version)]
    diagnostics := snapshot.diagnostics }

/-- Analyze an existing C-family project member. Each reference expression is
wrapped in an indexed function. Simple qualified names query their final segment. -/
def clangdProfile (key : String) (config : ClangdConfig) : EIO ClientError ContextProfile := do
  unless #["c", "cpp", "objective-c", "objective-cpp"].contains config.languageId do
    throw (.invalidInput s!"unsupported clangd language ID: {config.languageId}")
  let preamble := config.preamble ++
    (if config.preamble.isEmpty || config.preamble.endsWith "\n" then "" else "\n")
  return {
    key, languageId := config.languageId
    client := ← clangdClientConfig config.client config.compileCommandsDir? config.backgroundIndex
    overlay := AnalysisOverlay.static config.document preamble
    referenceEnvelope := fun index =>
      (s!"__attribute__((__unused__)) static void rosetta_reference_{index}(void) \{ (void)(", "); }")
    referenceQueryOffset := clangdReferenceOffset
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => clangdDiagnostics doc config.readinessTimeoutMs cancel? }

private def leanFileProgressMethod : String := "$/lean/fileProgress"

private initialize leanSerial : Std.Mutex Nat ← Std.Mutex.new 0

private def leanScratchOverlay (root : System.FilePath) (preamble : String) :
    EIO ClientError AnalysisOverlay := do
  let root ← IO.FS.realPath root
  let serial ← leanSerial.atomically do
    let serial ← get
    set (serial + 1)
    return serial
  let document := root / s!"Rosetta_{← IO.Process.getPID}_{← IO.monoNanosNow}_{serial}.lean"
  if ← document.pathExists then
    throw (.invalidInput s!"Lean scratch file already exists: {document}")
  return { document, preamble }

private def matchesLeanFileProgress (doc : Document) (params : Json) : Bool :=
  let td := params.getObjValD "textDocument"
  (td.getObjValAs? String "uri").toOption.any (sameDocumentUri doc.uri) &&
    (td.getObjValAs? Int "version").toOption == some doc.version

private def leanFileProgressIsFatal (params : Json) : Bool :=
  ((params.getObjValAs? (Array Json) "processing").toOption.getD #[]).any fun item =>
    (item.getObjValAs? Nat "kind").toOption == some 2

private def latestLeanFileProgress? (doc : Document) : BaseIO (Option (Json × Bool)) := do
  if let some params ← doc.client.latestNotification leanFileProgressMethod then
    if matchesLeanFileProgress doc params then
      return some (params, leanFileProgressIsFatal params)
  let (notifications, _) ← doc.client.notifications
  let mut i := notifications.size
  while i > 0 do
    i := i - 1
    let msg := notifications[i]!
    if msg.getObjValD "method" == toJson leanFileProgressMethod then
      let params := msg.getObjValD "params"
      if matchesLeanFileProgress doc params then
        return some (params, leanFileProgressIsFatal params)
  return none

/-- Configure a Lean 4 LSP session (`lean --server` or `lake serve`) for
standard non-widget diagnostics/hovers and retain `$/lean/fileProgress`. -/
def leanClientConfig (client : ClientConfig) : EIO ClientError ClientConfig := do
  let options ← objectOptions client.initializationOptions "initializationOptions"
  let retained :=
    if client.retainedNotificationMethods.contains leanFileProgressMethod then
      client.retainedNotificationMethods
    else
      client.retainedNotificationMethods.push leanFileProgressMethod
  return { client with
    initializationOptions := options.mergeObj <| Json.mkObj [("hasWidgets", toJson false)]
    retainedNotificationMethods := retained }

/-- Wait for Lean 4's `textDocument/waitForDiagnostics` for this admitted
document version, guaranteeing that all `textDocument/publishDiagnostics`
notifications and command snapshots for this version have completed. -/
def leanDiagnostics (doc : Document) (timeoutMs : Nat := 60000)
    (cancel? : Option Std.CancellationToken := none) : EIO ClientError DiagnosticEvidence := do
  if doc.version < 0 then
    throw <| ClientError.invalidInput s!"invalid negative Lean document version: {doc.version}"
  let params := Json.mkObj [("uri", toJson doc.uri), ("version", toJson doc.version.toNat)]
  discard <| doc.request "textDocument/waitForDiagnostics" params timeoutMs cancel?
  let snapshot? ← doc.diagnostics
  let fileProgress? ← latestLeanFileProgress? doc
  let fatalError := fileProgress?.any (·.2)
  let completionFields : List (String × Json) := [
    ("uri", toJson doc.uri),
    ("admittedDocumentVersion", toJson doc.version),
    ("diagnosticsObserved", toJson snapshot?.isSome)
  ] ++ match fileProgress? with
    | some (progress, fatal) => [("fatalError", toJson fatal), ("fileProgress", progress)]
    | none => []
  return {
    coverage := if fatalError then
        "Lean 4 waitForDiagnostics and push diagnostics (fatal header/elaboration error)"
      else "Lean 4 waitForDiagnostics and push diagnostics"
    completion := Json.mkObj completionFields
    diagnostics := snapshot?.map (·.diagnostics) |>.getD #[] }

/-- Analyze Lean 4 code blocks and `#check` references using a caller-configured
`lean --server` or `lake serve` session. When `config.document?` is `none`,
each analysis opens a fresh virtual `.lean` overlay under `client.root` without
writing to disk. Simple dot-qualified references query their final identifier
segment. -/
def leanProfile (key : String) (config : LeanConfig) : EIO ClientError ContextProfile := do
  EIO.ofExcept <| (validateNoBareCR "Lean" config.preamble).mapError ClientError.invalidInput
  let preamble := config.preamble ++
    (if config.preamble.isEmpty || config.preamble.endsWith "\n" then "" else "\n")
  let client ← leanClientConfig config.client
  let overlay ← match config.document? with
    | some document =>
      if document.toString.isEmpty || document.toString.contains '\x00' then
        throw (.invalidInput "Lean document path must be a nonempty path without NUL")
      pure (AnalysisOverlay.static document preamble)
    | none =>
      pure (leanScratchOverlay client.root preamble)
  return {
    key, languageId := "lean4", client, overlay
    referenceEnvelope := fun _ => ("#check ", "")
    referenceQueryOffset := leanReferenceOffset
    validateSource := validateNoBareCR "Lean"
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => leanDiagnostics doc config.readinessTimeoutMs cancel? }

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

private def validateIsabelleSource (text : String) : Except String Unit :=
  validateNoBareCR "Isabelle" text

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
    timeoutMs := config.timeoutMs, retainedNotificationMethods := #[decorationMethod] }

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
    overlay := isabelleOverlay client.root imports
    referenceEnvelope := fun _ =>
      if config.termReferences then ("term \\<open>", "\\<close>") else ("thm ", "")
    validateSource := validateIsabelleSource
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => isabelleEvidence doc config.readinessTimeoutMs cancel? }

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
    (workspaceRoot? : Option System.FilePath := none) :
    EIO ClientError Bundle := do
  if let some token := options.cancel? then
    if ← token.isCancelled then
      throw (.cancelled "analysis")
  let (factCtx, termCtx?) ← EIO.ofExcept <| cfg.validateContexts.mapError ClientError.invalidInput
  for req in requests do
    unless req.context == factCtx || termCtx? == some req.context do
      let expectedDesc := match termCtx? with
        | some termCtx => s!"'{factCtx}' or '{termCtx}'"
        | none => s!"'{factCtx}'"
      throw (.invalidInput s!"unexpected Rosetta context '{req.context}' (expected {expectedDesc})")
  if requests.isEmpty then
    return { requests := #[], contexts := #[] }
  let profiles ← cfg.toProfiles workspaceRoot?
  Rosetta.analyzeSharedSession profiles requests options

end Rosetta.ProverProfiles
