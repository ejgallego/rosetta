/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta.Render
import VersoRosetta.Sanitize
import VersoRosetta.Live
import Rosetta.FileUri
import VersoManual

namespace VersoRosetta
open Lean Lean.Elab Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual Rosetta
open Verso.Genre (Manual)

private def hashHex (value : UInt64) : String := value.toBitVec.toHex

/-- Compact 64-bit content hash for raw disk files used to detect stale or modified
authored sources. Normalizes CRLF to LF once to match Lean's `FileMap.source`. -/
def sourceContentHash (text : String) : String :=
  hashHex (hash text.crlfToLf)

private def isLowerHexDigit (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def validateContentHash (digest : String) : Except String Unit := do
  unless digest.length == 16 && digest.all isLowerHexDigit do
    throw s!"invalid authored source hash: {repr digest}"

private def sourceModuleComponents? (mod : Name) : Option (Array String) := do
  guard (!mod.isAnonymous)
  mod.components.toArray.mapM fun
    | .str _ part => some part
    | _ => none

private def validateSourceModule (mod : Name) : Except String Unit := do
  let invalid := s!"invalid authored source module: {mod}"
  let some parts := sourceModuleComponents? mod | throw invalid
  unless parts.all (fun part => !part.isEmpty && part != "." && part != ".." &&
      !part.any (fun c => #['/', '\\', '\x00', ':'].contains c)) do
    throw invalid

private def validatePackageId (mod : Name) (packageId? : Option String) : Except String Unit := do
  if let some pkgId := packageId? then
    if pkgId.trimAscii.isEmpty || pkgId.contains '\x00' then
      throw s!"invalid authored package id for {mod}: {repr pkgId}"

/-- Authored Lean module, content digest, and optional Lake package identity
recorded when compiling a Manual. Contains no filesystem paths so Lake artifacts
remain relocatable across checkouts and `srcDir` moves. -/
structure AuthoredSource where
  module : Name
  contentHash : String
  /-- Owning compiler package identity (`Environment.getModulePackage?`), when built inside a Lake package. -/
  packageId? : Option String := none
deriving BEq

private def validateAuthoredSource (src : AuthoredSource) : Except String Unit := do
  validateSourceModule src.module
  validateContentHash src.contentHash
  validatePackageId src.module src.packageId?

private def quoteOptionString : Option String → TSyntax `term
  | none => mkCIdent ``Option.none
  | some value => Syntax.mkCApp ``Option.some #[quote value]

instance : Quote AuthoredSource where
  quote source :=
    ⟨Syntax.mkCApp ``AuthoredSource.mk #[
      quoteNameMk source.module, quote source.contentHash,
      quoteOptionString source.packageId?]⟩

instance : ToJson AuthoredSource where
  toJson source :=
    -- ToJson is total. Use a present, invalid component list for names with
    -- numeric components or no components, so they cannot decode as synthetic.
    let parts := (sourceModuleComponents? source.module).getD #[]
    let fields := [("module", toJson parts), ("contentHash", toJson source.contentHash)]
    let fields := match source.packageId? with
      | some pkgId => fields ++ [("packageId", toJson pkgId)]
      | none => fields
    Json.mkObj fields

private def optionalStringField (json : Json) (field : String) : Except String (Option String) := do
  match json.getObjVal? field with
  | .error _ | .ok .null => return none
  | .ok value => return some (← fromJson? value)

instance : FromJson AuthoredSource where
  fromJson? json := do
    let parts ← json.getObjValAs? (Array String) "module"
    let mod := parts.foldl Name.str Name.anonymous
    let contentHash ← json.getObjValAs? String "contentHash"
    let packageId? ← optionalStringField json "packageId"
    let src : AuthoredSource := { module := mod, contentHash, packageId? }
    validateAuthoredSource src
    return src

/-- Compiled intent stores an authored source (module and content hash) and a compact line map. -/
structure PendingRequest where
  key : String
  context : String
  kind : RequestKind
  text : String
  source? : Option AuthoredSource
  lineStarts : String
deriving instance Quote for RequestKind

instance : Quote PendingRequest where
  quote request :=
    let source := match request.source? with
      | none => mkCIdent ``Option.none
      | some src => Syntax.mkCApp ``Option.some #[quote src]
    ⟨Syntax.mkCApp ``PendingRequest.mk #[
      quote request.key, quote request.context, quote request.kind, quote request.text,
      source, quote request.lineStarts]⟩

instance : ToJson PendingRequest where
  toJson request :=
    Json.mkObj [
      ("key", toJson request.key), ("context", toJson request.context),
      ("kind", toJson request.kind), ("text", toJson request.text),
      ("source", toJson request.source?), ("lineStarts", toJson request.lineStarts)]

instance : FromJson PendingRequest where
  fromJson? json := do
    return {
      key := ← json.getObjValAs? String "key", context := ← json.getObjValAs? String "context"
      kind := ← json.getObjValAs? RequestKind "kind", text := ← json.getObjValAs? String "text"
      source? := ← json.getObjValAs? (Option AuthoredSource) "source"
      lineStarts := ← json.getObjValAs? String "lineStarts" }

/-- Resolve an authored Lean module to the URI for this analysis or replay. -/
abbrev SourceResolver := Name → Except String String

private def validateSourceDir (dir : System.FilePath) : Except String Unit := do
  let path := dir.toString
  if path.contains '\x00' then throw "authored source directory contains NUL"
  if let drive :: ':' :: rest := path.toList then
    if drive.isAlpha && !(rest.head?.any (fun c => c == '/' || c == '\\')) then
      throw s!"authored source directory must not be drive-relative: {dir}"
  unless dir.isAbsolute do throw s!"authored source directory must be absolute: {dir}"

private def parseLineNumber (text : String) : Option Nat := do
  guard (!text.isEmpty && text.all Char.isDigit)
  text.toNat?

private def parseLineStarts (key text lineStarts : String) : Except String (Array Lsp.Position) := do
  let entries := lineStarts.splitOn ";"
  unless entries.length == (SourceIndex.ofString text).lineCount do
    throw s!"invalid authored line count: {key}"
  let mut positions := Array.mkEmpty entries.length
  for entry in entries do
    let invalid := s!"invalid authored line start: {repr entry}"
    let [line, character] := entry.splitOn ":" | throw invalid
    let some line := parseLineNumber line | throw invalid
    let some character := parseLineNumber character | throw invalid
    if positions.back?.any (fun (previous : Lsp.Position) => previous.line ≥ line) then
      throw s!"authored line starts must be strictly increasing: {key}"
    positions := positions.push ⟨line, character⟩
  return positions

/-- Convert a compiled `PendingRequest` into a concrete `Request` using the
given `SourceResolver`. Validates authored source metadata, URI well-formedness,
and line-start monotonicity. -/
def PendingRequest.toRequest (pending : PendingRequest) (resolveSource : SourceResolver) :
    Except String Request := do
  let uri ← match pending.source? with
    | none => pure "authored:///<input>"
    | some src => do
      validateAuthoredSource src
      let uri ← resolveSource src.module
      let invalid := s!"invalid authored source URI for {src.module}"
      if uri.isEmpty || uri.contains '\x00' then throw invalid
      if uri.toLower.startsWith "file:" then
        if uri.any (fun (c : Char) => c.isWhitespace || c.toNat ≤ 0x20 || c.toNat == 0x7f) then
          throw invalid
        let some path := localFileUriPath? uri | throw invalid
        (validateSourceDir path).mapError fun _ => invalid
      pure uri
  let positions ← parseLineStarts pending.key pending.text pending.lineStarts
  let origins := positions.map fun pos => { uri, line := pos.line, character := pos.character : LineOrigin }
  return {
    key := pending.key, context := pending.context, kind := pending.kind
    text := pending.text, origins }

private def quotePosition (pos : Lsp.Position) : TSyntax `term :=
  ⟨Syntax.mkCApp ``Lsp.Position.mk #[quote pos.line, quote pos.character]⟩

private def quoteRange (range : Lsp.Range) : TSyntax `term :=
  ⟨Syntax.mkCApp ``Lsp.Range.mk #[quotePosition range.start, quotePosition range.end]⟩

private def quoteOptionRange : Option Lsp.Range → TSyntax `term
  | none => mkCIdent ``Option.none
  | some range => Syntax.mkCApp ``Option.some #[quoteRange range]

instance : Quote SourceTarget where
  quote
    | .symbol name container? =>
      ⟨Syntax.mkCApp ``SourceTarget.symbol #[quote name, quoteOptionString container?]⟩
    | .file path range? =>
      ⟨Syntax.mkCApp ``SourceTarget.file #[quote path, quoteOptionRange range?]⟩
    | .definition reference extraLines =>
      ⟨Syntax.mkCApp ``SourceTarget.definition #[quote reference, quote extraLines]⟩

instance : Quote SourceExcerptRequest where
  quote req :=
    ⟨Syntax.mkCApp ``SourceExcerptRequest.mk #[quote req.key, quote req.context, quote req.target]⟩

/-- Compiled intent for a standalone external/workspace source excerpt. -/
inductive SourceExcerptPayload where
  | pending (request : SourceExcerptRequest)
  | analyzed (request : SourceExcerptRequest) (snapshot : SourceSnapshot)
      (externalLinks : Array (DefinitionTarget × String) := #[])
deriving ToJson, FromJson

private def SourceExcerptPayload.intent : SourceExcerptPayload → SourceExcerptRequest
  | .pending request | .analyzed request _ _ => request

def SourceExcerptPayload.snapshot? : SourceExcerptPayload → Option SourceSnapshot
  | .pending _ => none
  | .analyzed _ snapshot _ => some snapshot

private def SourceExcerptPayload.externalLink : SourceExcerptPayload → DefinitionTarget → Option String
  | .pending _ => fun _ => none
  | .analyzed _ _ links => fun target => (links.find? (·.1 == target)).map (·.2)

/-- Keep compiled intent available to validate source resolution on replay. -/
inductive Payload where
  | pending (request : PendingRequest)
  | analyzed (pending : PendingRequest) (snapshot : RequestSnapshot)
      (externalLinks : Array (DefinitionTarget × String) := #[])
deriving ToJson, FromJson

private def Payload.intent : Payload → PendingRequest
  | .pending request | .analyzed request _ _ => request

private def Payload.toRequest (payload : Payload) (resolveSource : SourceResolver) : Except String Request := do
  let request ← payload.intent.toRequest resolveSource
  if let .analyzed _ snapshot _ := payload then
    unless snapshot.matchesRequest request do throw s!"analysis request changed: {request.key}"
  return request

def Payload.snapshot? : Payload → Option RequestSnapshot
  | .pending _ => none
  | .analyzed _ snapshot _ => some snapshot

private def Payload.externalLink : Payload → DefinitionTarget → Option String
  | .pending _ => fun _ => none
  | .analyzed _ _ links => fun target => (links.find? (·.1 == target)).map (·.2)

/-- Logical identity is independent of delimiters and rendered occurrences. -/
def requestKey (context key : String) : String := (toJson (context, key)).compress

private def requestDomain : Name := ``Rosetta.Request

private def localLink (state : TraverseState) (key : String) : Option String := do
  let object ← state.getDomainObject? requestDomain key
  let id ← object.ids.toArray[0]?
  return (← state.resolveId id).relativeLink

/-- Occurrence IDs belong to Verso; logical targets choose the first occurrence. -/
private def registerRequest (id : InternalId) (data : Json) : ReaderT TraverseContext (StateT TraverseState (BuildLogT IO)) Unit := do
  let payload ← match fromJson? (α := Payload) data with
    | .ok payload => pure payload
    | .error message => Verso.reportError message; return
  let path ← (·.path) <$> read
  -- Only the HTML tag hint is hashed. The domain lookup keeps the full key.
  discard <| externalTag id path s!"rosetta-{hashHex (hash payload.intent.key)}"
  modify fun state =>
    if (state.getDomainObject? requestDomain payload.intent.key).isSome then state
    else state.saveDomainObject requestDomain payload.intent.key id

block_extension Block.lspContexts (contexts : Array ContextObservation) where
  data := toJson contexts
  traverse _ _ _ := pure none
  extraCss := [CSS.mk css]
  toHtml := some <| fun _ _ _ data _ => do
    match fromJson? (α := Array ContextObservation) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok contexts =>
      return Lean.Html.element "aside" #[("class", "lsp-contexts")] <| .seq <| contexts.map fun context =>
        Lean.Html.element "details" #[] <| .seq #[
          Lean.Html.element "summary" #[] (.text s!"Analysis context: {context.key}"),
          Lean.Html.element "p" #[] (.text (sanitizeDiagnosticText context.diagnosticCoverage)),
          Lean.Html.element "ul" #[] <| .seq <|
            (context.generatedDiagnostics.filter fun d =>
              d.severity? != some .information && d.severity? != some .hint).map fun diagnostic =>
            Lean.Html.element "li" #[] (.text s!"Context diagnostic: {sanitizeDiagnosticText diagnostic.message}")]
  toTeX := some <| fun _ go _ data _ => do
    match fromJson? (α := Array ContextObservation) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok contexts => go (.para #[.text <| String.intercalate "\n" <|
        contexts.toList.map (fun context => s!"{context.key}: {sanitizeDiagnosticText context.diagnosticCoverage}")])

block_extension Block.lspCode (request : PendingRequest) via withHighlighting where
  data := toJson (Payload.pending request)
  traverse id data _ := do
    registerRequest id data
    pure none
  extraCss := [CSS.mk css]
  extraJs := [JS.mk hoverJs]
  toHtml := some <| fun _ _ id data _ => do
    match fromJson? (α := Payload) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok payload =>
      let state ← Verso.Doc.Html.HtmlT.state
      let origins := match parseLineStarts payload.intent.key payload.intent.text payload.intent.lineStarts with
        | .ok positions => positions.map fun pos => { uri := "", line := pos.line, character := pos.character : LineOrigin }
        | .error _ => #[]
      liftM <| codeHtml (g := Manual) payload.intent.text payload.snapshot? (state.htmlId id)
        (localLink state) payload.externalLink origins
  toTeX := some <| fun _ go _ data _ => do
    match fromJson? (α := Payload) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok payload =>
      let code ← go (.code payload.intent.text)
      let diagnostics ← match payload.snapshot? with
        | none => pure Verso.Output.TeX.empty
        | some snapshot =>
          go (.para #[.text <| String.intercalate "\n" <|
            snapshot.diagnostics.toList.map (fun diagnostic => sanitizeDiagnosticText diagnostic.message)])
      return code ++ diagnostics

inline_extension Inline.lspReference (request : PendingRequest) via withHighlighting where
  data := toJson (Payload.pending request)
  traverse id data _ := do
    registerRequest id data
    pure none
  extraCss := [CSS.mk css]
  extraJs := [JS.mk hoverJs]
  toHtml := some <| fun _ id data _ => do
    match fromJson? (α := Payload) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok payload =>
      let state ← Verso.Doc.Html.HtmlT.state
      liftM <| referenceHtml (g := Manual) payload.intent.text payload.snapshot? (state.htmlId id)
        (localLink state) payload.externalLink
  toTeX := some <| fun go _ data _ => do
    match fromJson? (α := Payload) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok payload => go (.code payload.intent.text)

-- Standalone source excerpt captured from an existing workspace or library file
-- for offline replay via `Bundle.excerpts`.
block_extension Block.lspSource (request : SourceExcerptRequest) via withHighlighting where
  data := toJson (SourceExcerptPayload.pending request)
  traverse _ _ _ := pure none
  extraCss := [CSS.mk css]
  extraJs := [JS.mk hoverJs]
  toHtml := some <| fun _ _ _ data _ => do
    match fromJson? (α := SourceExcerptPayload) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok payload =>
      let req := payload.intent
      match payload with
      | .pending _ =>
        liftM <| codeHtml (g := Manual) "" none #[("data-rosetta-excerpt", req.key)]
      | .analyzed _ snapshot _ =>
        let mut attrs := #[("data-rosetta-excerpt", req.key)]
        if let some loc := formatUriLocation? snapshot.uri snapshot.range.start.line then
          attrs := attrs.push ("data-rosetta-location", loc)
        liftM <| snapshotHtml (g := Manual) snapshot attrs payload.externalLink
  toTeX := some <| fun _ go _ data _ => do
    match fromJson? (α := SourceExcerptPayload) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok (.pending _) => pure Verso.Output.TeX.empty
    | .ok (.analyzed _ snapshot _) =>
      let code ← go (.code snapshot.text)
      let diagnostics ← if snapshot.diagnostics.isEmpty then pure Verso.Output.TeX.empty
        else go (.para #[.text <| String.intercalate "\n" <|
          snapshot.diagnostics.toList.map fun diagnostic =>
            s!"{sanitizeDiagnosticText diagnostic.message} (line {snapshot.range.start.line + diagnostic.range.start.line + 1})"])
      return code ++ diagnostics

structure CodeConfig where
  key? : Option String
  context : String

section
variable [Monad m] [MonadInfoTree m] [MonadResolveName m] [MonadEnv m] [MonadError m]

instance : Verso.ArgParse.FromArgs CodeConfig m where
  fromArgs := CodeConfig.mk <$> optional (.positional `key .string) <*> .named' `context false
end

private initialize authoredSourceCache : EnvExtension (Option (EditorSourceIndex × String)) ←
  registerEnvExtension (pure none) (asyncMode := .local)

private initialize requestOccurrences : EnvExtension (Std.HashMap String Nat) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

private def authoredKey (config : CodeConfig) (sourceModule? : Option Name) (kind : RequestKind)
    (text : String) : DocElabM String := do
  if let some key := config.key? then return requestKey config.context key
  let scope ← match sourceModule?.bind sourceModuleComponents? with
    | some components => pure (toJson components)
    | none =>
      let mod ← getMainModule
      let modComponents? := if !mod.isAnonymous && mod != `_stdin then sourceModuleComponents? mod else none
      match modComponents? with
      | some components => pure (Json.mkObj [("virtual", toJson components)])
      | none => throwError "keyless Rosetta requests require a named Lean module; supply an explicit key"
  let identity := (Json.arr #[toJson config.context, scope, toJson kind, toJson text]).compress
  let env ← getEnv
  let counts := requestOccurrences.getState env
  let index := counts[identity]?.getD 0
  setEnv (requestOccurrences.setState env (counts.insert identity (index + 1)))
  return (Json.arr #[toJson config.context, toJson "auto", toJson s!"{hashHex (hash identity)}-{index}"]).compress

private def getAuthoredSourceCache (source : String) : DocElabM (EditorSourceIndex × String) := do
  if let some cached := authoredSourceCache.getState (← getEnv) then
    if cached.1.index.text == source then return cached
  -- Lean's parser already applied `crlfToLf` once when building `FileMap.source`;
  -- hash it directly so `\r\r\n` is not normalized twice.
  let cached := (EditorSourceIndex.ofString source, hashHex (hash source))
  modifyEnv fun env => authoredSourceCache.setState env (some cached)
  return cached

private def isWithinDirectory (root file : System.FilePath) : Bool :=
  let parts := root.components
  let parts := if parts.getLast? == some "" then parts.dropLast else parts
  parts.isPrefixOf file.components

private def isVirtualBuffer (fileName : String) : Bool :=
  (fileName.startsWith '<' && fileName.endsWith '>') ||
  fileName.toLower.startsWith "untitled:" ||
  match fileName.splitOn ":/" with
  | scheme :: _ :: _ => scheme.length ≥ 2 && scheme.front.isAlpha &&
      scheme.all (fun c => c.isAlpha || c.isDigit || c == '+' || c == '.' || c == '-') &&
      scheme.toLower != "file"
  | _ => false

private def authoredSource : DocElabM (Option AuthoredSource) := do
  let fileName ← getFileName
  if isVirtualBuffer fileName then return none
  let path ← if fileName.toLower.startsWith "file:/" then
      match localFileUriPath? fileName with
      | some path => pure path
      | none => throwError "expected a local authored file URI: {fileName}"
    else pure (System.FilePath.mk fileName)
  let mod ← getMainModule
  -- The Lean CLI uses _stdin when it cannot infer a module from the filename.
  if mod.isAnonymous || mod == `_stdin then
    throwError "authored source file {path} requires a named Lean module"
  if let .error message := validateSourceModule mod then throwError message
  let suffix := ((Lean.modToFilePath "." mod "lean").components.drop 1).reverse
  unless suffix.isPrefixOf path.components.reverse do
    let canonical ← (IO.FS.realPath path).toBaseIO
    unless canonical.toOption.any (fun file => suffix.isPrefixOf file.components.reverse) do
      throwError "authored source file {path} does not match Lean module {mod}"
  let fileMap ← getFileMap
  let (_, contentHash) ← getAuthoredSourceCache fileMap.source
  let packageId? := (← getEnv).getModulePackage?
  if let .error message := validatePackageId mod packageId? then throwError message
  return some { module := mod, contentHash, packageId? }

private def encodeLineStart (position : Lsp.Position) : String :=
  s!"{position.line}:{position.character}"

private def codeSource (contents : Lean.Doc.VersoCodeBlock) : DocElabM (String × String) := do
  let some rawRange := contents.raw.getRange? | throwError "LSP code requires source positions"
  let fileMap ← getFileMap
  let raw := rawRange.start.extract fileMap.source rawRange.stop
  let text := contents.getVersoCodeBlock
  let rawIndex := SourceIndex.ofString raw
  let textIndex := SourceIndex.ofString text
  let (editorIndex, _) ← getAuthoredSourceCache fileMap.source
  let fileIndex := editorIndex.index
  unless rawIndex.lineCount == textIndex.lineCount do
    throwError "code source projection has different line counts"
  let mut lineStarts := #[]
  for line in [:textIndex.lineCount] do
    let some (rawStart, rawStop) := rawIndex.lineByteRange? line
      | throwError "code projection has an invalid authored line"
    let some (start, stop) := textIndex.lineByteRange? line
      | throwError "code projection has an invalid text line"
    let rawLine := String.Pos.Raw.extract raw ⟨rawStart⟩ ⟨rawStop⟩
    let textLine := String.Pos.Raw.extract text ⟨start⟩ ⟨stop⟩
    unless rawLine.endsWith textLine do throwError "code text is not an exact authored line suffix"
    let removedIndent := rawLine.dropEnd textLine.length |>.copy
    unless removedIndent.all Char.isWhitespace do throwError "code projection removed non-whitespace source"
    let offset := rawRange.start.byteIdx + rawStart + removedIndent.utf8ByteSize
    let some position := fileIndex.position? offset | throwError "invalid authored code offset"
    lineStarts := lineStarts.push (encodeLineStart position)
  return (text, String.intercalate ";" lineStarts.toList)

private def pendingRequest (config : CodeConfig) (kind : RequestKind) (text lineStarts : String) :
    DocElabM PendingRequest := do
  let source? ← authoredSource
  let key ← authoredKey config (source?.map (·.module)) kind text
  return { key, context := config.context, kind, text, source?, lineStarts }

/-- Build a compiled `PendingRequest` from an authored Verso code block without starting a prover. -/
def pendingCodeRequest (config : CodeConfig) (contents : Lean.Doc.VersoCodeBlock) :
    DocElabM PendingRequest := do
  let (text, lineStarts) ← codeSource contents
  pendingRequest config .code text lineStarts

/-- Build a compiled `PendingRequest` for a single-line inline reference from raw text
and its authored syntax node without starting a prover. Requires `stx`'s raw source to
match either `text` directly or the unescaped quoted string literal `"<text>"` (in which
case the recorded authored origin points at the first character inside the quotes). -/
def pendingReferenceRequest (config : CodeConfig) (text : String) (stx : Syntax) :
    DocElabM PendingRequest := do
  if text.trimAscii.isEmpty || text.any (fun c => c == '\n' || c == '\r') then
    throwErrorAt stx "reference request requires a nonempty single-line body"
  let some range := stx.getRange? | throwErrorAt stx "reference request requires source positions"
  let fileMap ← getFileMap
  let raw := range.start.extract fileMap.source range.stop
  let startByte ←
    if raw == text then
      pure range.start.byteIdx
    else if raw == "\"" ++ text ++ "\"" then
      pure (range.start.byteIdx + 1)
    else
      throwErrorAt stx "reference request text must match its authored source exactly"
  let (editorIndex, _) ← getAuthoredSourceCache fileMap.source
  let some position := editorIndex.index.position? startByte
    | throwErrorAt stx "invalid authored reference offset"
  pendingRequest config .reference text (encodeLineStart position)

/-- Build a relocatable `SourceExcerptRequest` targeting an existing workspace or
external library symbol, file slice, or definition without starting a prover. -/
def pendingSourceExcerpt [Monad m] [MonadError m] (context : String) (target : SourceTarget)
    (key? : Option String := none) : m SourceExcerptRequest := do
  if let .error msg := target.validate then
    throwError msg
  let key := match key? with
    | some explicit => requestKey context explicit
    | none =>
      let identity := (Json.arr #[toJson context, toJson "excerpt", toJson target]).compress
      (Json.arr #[toJson context, toJson "excerpt", toJson (hashHex (hash identity))]).compress
  return { key, context, target }

/-- Project live Rosetta diagnostics and hovers for `pending` when `rosetta.live`
and `Elab.inServer` are enabled and a live provider is registered for
`pending.context`. Custom Verso extensions built on `pendingCodeRequest` can
call this alongside `lspCode`. -/
def projectLivePendingRequest (pending : PendingRequest) (fallbackRef : Syntax) : DocElabM Unit := do
  let opts ← getOptions
  unless rosetta.live.get opts && Elab.inServer.get opts do return ()
  let (editorIndex, _) ← getAuthoredSourceCache (← getFileMap).source
  match pending.toRequest (fun _ => .ok "authored:///<editor>") with
  | .ok request => projectLiveRequest request fallbackRef (some editorIndex)
  | .error err =>
    Lean.logWarningAt fallbackRef s!"[rosetta:{pending.context}] invalid live request: {err}"

/-- Experimental syntax: compilation records intent and never starts a server
during batch builds. When `rosetta.live` is enabled in the Lean editor server
and a live provider is registered for `config.context`, projects live
diagnostics and hovers onto the editor buffer. -/
@[code_block]
def lspCode : CodeBlockExpanderOf CodeConfig
  | config, contents => do
    let request ← pendingCodeRequest config contents
    projectLivePendingRequest request (← getRef)
    ``(Block.other (Block.lspCode $(quote request)) #[])

private def referenceSource (contents : Array Lean.Doc.VersoInline) : DocElabM (String × Syntax) := do
  let fileMap ← getFileMap
  let multiline (text : String) := text.any (fun c => c == '\n' || c == '\r')
  -- The parser can treat whitespace at the brackets as trivia.
  if let some (opening, closing) := (Lean.Doc.RoleView.of ⟨← getRef⟩).bind (·.brackets) then
    if let (some start, some stop) := (opening.getTailPos?, closing.getPos?) then
      if multiline (start.extract fileMap.source stop) then
        throwError "lspRef requires a nonempty single-line body"
  let #[inline] := contents
    | throwError "lspRef requires exactly one nonempty single-line code or plain-text inline"
  let (text, sourceSyntax) ← if let some code := Lean.Doc.CodeView.of inline then
      pure (code.getVersoCode, code.content.raw)
    else if let some text := Lean.Doc.TextView.of inline then
      pure (text.getVersoText, text.content.raw)
    else throwErrorAt inline "lspRef expects inline code or plain text"
  if text.trimAscii.isEmpty || multiline text then
    throwErrorAt inline "lspRef requires a nonempty single-line body"
  let some range := sourceSyntax.getRange? | throwErrorAt inline "lspRef requires source positions"
  unless range.start.extract fileMap.source range.stop == text do
    throwErrorAt inline "lspRef text must match its authored source exactly"
  return (text, sourceSyntax)

/-- References record one authored inline in an explicitly named analysis context. -/
@[role]
def lspRef : RoleExpanderOf CodeConfig
  | config, contents => do
    let (text, sourceSyntax) ← referenceSource contents
    let request ← pendingReferenceRequest config text sourceSyntax
    projectLivePendingRequest request (← getRef)
    ``(Inline.other (Inline.lspReference $(quote request)) #[])

/-- Transform extension children as well as ordinary blocks. Other extensions'
opaque JSON is left alone; nested document data requires its own explicit hook. -/
private partial def mapPartM [Monad m] [MonadExceptOf String m]
    (part : Part Manual)
    (onPayload? : Option (Payload → m Payload) := none)
    (onExcerpt? : Option (SourceExcerptPayload → m SourceExcerptPayload) := none) :
    m (Part Manual) := do
  let onInline := fun (recurse : Verso.Doc.Inline Manual → m (Verso.Doc.Inline Manual))
      (container : Verso.Genre.Manual.Inline) (children : Array (Verso.Doc.Inline Manual)) => do
    let container ← match onPayload? with
      | some f =>
        if container.name == ``Inline.lspReference then
          let payload ← match fromJson? (α := Payload) container.data with
            | .ok payload => pure payload
            | .error message => throw message
          let payload ← f payload
          pure { container with data := toJson payload }
        else pure container
      | none => pure container
    return Verso.Doc.Inline.other container (← children.mapM recurse)
  let onBlock := fun (_ : Verso.Doc.Inline Manual → m (Verso.Doc.Inline Manual))
      (recurse : Verso.Doc.Block Manual → m (Verso.Doc.Block Manual))
      (container : Verso.Genre.Manual.Block) (children : Array (Verso.Doc.Block Manual)) => do
    let container ← if container.name == ``Block.lspCode then
        match onPayload? with
        | some f =>
          let payload ← match fromJson? (α := Payload) container.data with
            | .ok payload => pure payload
            | .error message => throw message
          let payload ← f payload
          pure { container with data := toJson payload }
        | none => pure container
      else if container.name == ``Block.lspSource then
        match onExcerpt? with
        | some g =>
          let payload ← match fromJson? (α := SourceExcerptPayload) container.data with
            | .ok payload => pure payload
            | .error message => throw message
          let payload ← g payload
          pure { container with data := toJson payload }
        | none => pure container
      else pure container
    return Verso.Doc.Block.other container (← children.mapM recurse)
  return { part with
    title := ← part.title.mapM (·.rewriteOtherM onInline)
    content := ← part.content.mapM (·.rewriteOtherM onInline onBlock)
    subParts := ← part.subParts.mapM (mapPartM · onPayload? onExcerpt?) }

private def canonicalSourcePath (path : System.FilePath) : ExceptT String IO System.FilePath := do
  match ← (IO.FS.realPath path).toBaseIO with
  | .ok canonical => return canonical
  | .error error => throw s!"cannot resolve authored source path {path}: {error}"

private def findModuleSource (dirs : Array System.FilePath) (mod : Name) :
    ExceptT String IO System.FilePath := do
  validateSourceModule mod
  let mut match? := none
  for dir in dirs do
    let candidate := Lean.modToFilePath dir mod "lean"
    match ← candidate.metadata.toBaseIO with
    | .ok metadata =>
      unless metadata.type == .file do continue
      let path ← canonicalSourcePath candidate
      unless isWithinDirectory dir path do
        throw s!"authored source for {mod} escapes source directory {dir}: {path}"
      if let some previous := match? then
        unless previous == path do
          throw s!"ambiguous authored source for {mod}: {previous} and {path}"
      match? := some path
    | .error (.noFileOrDirectory ..) => pure ()
    | .error error => throw s!"cannot inspect authored source {candidate}: {error}"
  let some path := match? | throw s!"missing authored source for {mod}"
  return path

/-- Resolve only the authored modules referenced by this Manual using a caller-supplied
locator (for example backed by Lake's workspace/target graph). Validates authored
metadata consistency, requires each located path to be an absolute regular file,
canonicalizes it, and verifies that its on-disk content matches the compiled hash.
The returned resolver performs no filesystem IO. -/
def resolveModuleSourcesWith (locate : AuthoredSource → ExceptT String IO System.FilePath)
    (part : Part Manual) : ExceptT String IO SourceResolver := do
  let action := mapPartM (m := StateT (Std.HashMap Name AuthoredSource) (Except String)) part
    (onPayload? := some fun payload => do
      if let some src := payload.intent.source? then
        validateAuthoredSource src
        let recorded ← get
        if let some expected := recorded[src.module]? then
          if expected.contentHash != src.contentHash then
            throw s!"conflicting authored source hash for {src.module}"
          unless expected == src do
            throw s!"conflicting authored source metadata for {src.module}"
        else
          set (recorded.insert src.module src)
      return payload)
  let (_, expectedSources) ← action.run {}
  let mut sources : Std.HashMap Name String := {}
  for (mod, src) in expectedSources.toArray do
    let located ← locate src
    validateSourceDir located
    let fileMeta ← match ← located.metadata.toBaseIO with
      | .ok m => pure m
      | .error error => throw s!"cannot inspect authored source {located}: {error}"
    unless fileMeta.type == .file do
      throw s!"authored source path for {mod} is not a regular file: {located}"
    let path ← canonicalSourcePath located
    let diskText ← match ← (IO.FS.readFile path).toBaseIO with
      | .ok text => pure text
      | .error error => throw s!"cannot read authored source {path}: {error}"
    unless sourceContentHash diskText == src.contentHash do
      throw s!"authored source file '{path}' does not match compiled module '{mod}' (stale or modified source)"
    sources := sources.insert mod (System.Uri.pathToUri path)
  return fun mod => match sources[mod]? with
    | some uri => .ok uri
    | none => .error s!"missing authored source for {mod}"

/-- Resolve only the authored modules referenced by this Manual, using absolute
Lean source directories (and optional package-scoped source directories), and
verify that each compiled module's content hash matches its authored source on
disk. When `packageSrcDirs?` is supplied, modules carrying a compiled `packageId?`
are resolved strictly within the source directories registered for that package;
modules without a package identity fall back to `srcDirs`. The returned resolver
performs no filesystem IO. -/
def resolveModuleSources (srcDirs : Array System.FilePath) (part : Part Manual)
    (packageSrcDirs? : Option (Array (String × System.FilePath)) := none) :
    ExceptT String IO SourceResolver := do
  let dirs ← srcDirs.mapM fun dir => do
    validateSourceDir dir
    let canonical ← canonicalSourcePath dir
    unless ← canonical.isDir do throw s!"authored source path is not a directory: {dir}"
    pure canonical
  let canonicalPkgDirs? ← packageSrcDirs?.mapM fun rawDirs => do
    let mut out : Array (String × System.FilePath) := #[]
    for (pkgId, dir) in rawDirs do
      if pkgId.trimAscii.isEmpty || pkgId.contains '\x00' then
        throw s!"invalid package source directory id: {repr pkgId}"
      validateSourceDir dir
      let canonical ← canonicalSourcePath dir
      unless ← canonical.isDir do
        throw s!"package source path for '{pkgId}' is not a directory: {dir}"
      unless out.contains (pkgId, canonical) do
        out := out.push (pkgId, canonical)
    return out
  resolveModuleSourcesWith (fun src => do
    match canonicalPkgDirs?, src.packageId? with
    | some pkgDirs, some pkgId =>
      let scopedDirs := (pkgDirs.filter (·.1 == pkgId)).map (·.2)
      if scopedDirs.isEmpty then
        throw s!"missing source directory for compiler package '{pkgId}' (module '{src.module}')"
      findModuleSource scopedDirs src.module
    | _, _ =>
      findModuleSource dirs src.module) part

/-- Resolve compiled authored modules using the current source lookup. -/
def collect (resolveSource : SourceResolver) (part : Part Manual) : Except String (Array Request) := do
  let action := mapPartM (m := StateT (Array Request) (Except String)) part
    (onPayload? := some fun payload => do
      let request ← payload.toRequest resolveSource
      modify (·.push request)
      return payload)
  return (← action.run #[]).2

/-- Collect all compiled `Block.lspSource` excerpt requests from a Manual part in document order. -/
def collectExcerpts (part : Part Manual) : Except String (Array SourceExcerptRequest) := do
  let action := mapPartM (m := StateT (Array SourceExcerptRequest) (Except String)) part
    (onExcerpt? := some fun payload => do
      let req := payload.intent
      req.target.validate
      modify (·.push req)
      return payload)
  return (← action.run #[]).2

private def resolveQueryExternalLinks (queries : Array QuerySnapshot)
    (externalLink : DefinitionTarget → Option String) : Array (DefinitionTarget × String) := Id.run do
  let mut links := #[]
  for query in queries do
    if let .ok #[target] := query.definitions then
      if !links.any (·.1 == target) then
        if let some href := externalLink target then
          links := links.push (target, href)
  return links

private structure EnrichState where
  seenRequests : Std.HashMap String Request := {}
  docKeysByCtx : Std.HashMap String (List String) := {}
  seenExcerpts : Std.HashMap String SourceExcerptRequest := {}
  docDefExcerptsByCtx : Std.HashMap String (List String) := {}

/-- Resolve compiled authored modules and attach matching request and source-excerpt
snapshots for offline replay. Also validates per-context request order and membership
(preserving first-occurrence order across repeated placements) so sequential provers
cannot silently replay a reordered or truncated bundle. -/
def enrich (resolveSource : SourceResolver) (bundle : Bundle) (part : Part Manual)
    (externalLink : DefinitionTarget → Option String := fun _ => none) :
    Except String (Part Manual) := do
  bundle.validate
  let byKey := bundle.requests.foldl (init := ({} : Std.HashMap String RequestSnapshot))
    fun map snapshot => map.insert snapshot.key snapshot
  let byExcerptKey := bundle.excerpts.foldl (init := ({} : Std.HashMap String SourceExcerptSnapshot))
    fun map excerpt => map.insert excerpt.key excerpt
  let action := mapPartM (m := StateT EnrichState (Except String)) part
    (onPayload? := some fun payload => do
      let request ← payload.toRequest resolveSource
      let st ← get
      if let some previous := st.seenRequests[request.key]? then
        unless previous == request do throw s!"conflicting request identity: {request.key}"
      else
        let ctxKeys := request.key :: st.docKeysByCtx[request.context]?.getD []
        set { st with
          seenRequests := st.seenRequests.insert request.key request
          docKeysByCtx := st.docKeysByCtx.insert request.context ctxKeys }
      let some snapshot := byKey[request.key]?
        | throw s!"missing analysis for {request.key}"
      unless snapshot.matchesRequest request do throw s!"analysis request changed: {request.key}"
      let links := resolveQueryExternalLinks snapshot.queries externalLink
      return Payload.analyzed payload.intent snapshot links)
    (onExcerpt? := some fun payload => do
      let req := payload.intent
      req.target.validate
      let st ← get
      if let some previous := st.seenExcerpts[req.key]? then
        unless previous == req do throw s!"conflicting source excerpt identity: {req.key}"
      else
        let docDefExcerptsByCtx :=
          if req.target matches .definition .. then
            let ctxDefs := req.key :: st.docDefExcerptsByCtx[req.context]?.getD []
            st.docDefExcerptsByCtx.insert req.context ctxDefs
          else st.docDefExcerptsByCtx
        set { st with
          seenExcerpts := st.seenExcerpts.insert req.key req
          docDefExcerptsByCtx }
      let some excerpt := byExcerptKey[req.key]?
        | throw s!"missing source excerpt for {req.key}"
      unless excerpt.matchesRequest req do throw s!"source excerpt changed: {req.key}"
      let links := resolveQueryExternalLinks excerpt.snapshot.queries externalLink
      return SourceExcerptPayload.analyzed req excerpt.snapshot links)
  let (part, st) ← action.run {}
  let mut bundleKeysByCtx : Std.HashMap String (List String) := {}
  for snapshot in bundle.requests do
    let existing := bundleKeysByCtx[snapshot.context]?.getD []
    bundleKeysByCtx := bundleKeysByCtx.insert snapshot.context (snapshot.key :: existing)
  let mut bundleDefExcerptsByCtx : Std.HashMap String (List String) := {}
  for excerpt in bundle.excerpts do
    if excerpt.target matches .definition .. then
      let existing := bundleDefExcerptsByCtx[excerpt.context]?.getD []
      bundleDefExcerptsByCtx := bundleDefExcerptsByCtx.insert excerpt.context (excerpt.key :: existing)
  let usedContexts := st.seenRequests.fold (init := ({} : Std.HashSet String)) fun contexts _ request =>
    contexts.insert request.context
  let usedContexts := st.seenExcerpts.fold (init := usedContexts) fun contexts _ excerpt =>
    contexts.insert excerpt.context
  for ctx in usedContexts.toArray do
    let docKeysRev := st.docKeysByCtx[ctx]?.getD []
    let bundleKeysRev := bundleKeysByCtx[ctx]?.getD []
    unless docKeysRev == bundleKeysRev do
      throw s!"analysis request order or membership changed for context '{ctx}'"
    let docDefRev := st.docDefExcerptsByCtx[ctx]?.getD []
    let bundleDefRev := bundleDefExcerptsByCtx[ctx]?.getD []
    unless docDefRev == bundleDefRev do
      throw s!"definition excerpt order or membership changed for context '{ctx}'"
  let contexts := bundle.contexts.filter fun context => usedContexts.contains context.key
  let content := part.content.filter fun
    | .other container _ => container.name != ``Block.lspContexts
    | _ => true
  return { part with content := #[.other (Block.lspContexts contexts) #[]] ++ content }

end VersoRosetta
