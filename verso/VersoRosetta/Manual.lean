/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta.Render
import VersoRosetta.Sanitize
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

/-- Authored Lean module and content digest recorded when compiling a Manual. -/
structure AuthoredSource where
  module : Name
  contentHash : String
deriving BEq

instance : Quote AuthoredSource where
  quote source :=
    ⟨Syntax.mkCApp ``AuthoredSource.mk #[quoteNameMk source.module, quote source.contentHash]⟩

instance : ToJson AuthoredSource where
  toJson source :=
    -- ToJson is total. Use a present, invalid component list for names with
    -- numeric components or no components, so they cannot decode as synthetic.
    let parts := (sourceModuleComponents? source.module).getD #[]
    Json.mkObj [("module", toJson parts), ("contentHash", toJson source.contentHash)]

instance : FromJson AuthoredSource where
  fromJson? json := do
    let parts ← json.getObjValAs? (Array String) "module"
    let mod := parts.foldl Name.str Name.anonymous
    validateSourceModule mod
    let contentHash ← json.getObjValAs? String "contentHash"
    validateContentHash contentHash
    return { module := mod, contentHash }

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

private def PendingRequest.toRequest (pending : PendingRequest) (resolveSource : SourceResolver) :
    Except String Request := do
  let uri ← match pending.source? with
    | none => pure "authored:///<input>"
    | some src => do
      validateSourceModule src.module
      validateContentHash src.contentHash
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
          Lean.Html.element "ul" #[] <| .seq <| context.generatedDiagnostics.map fun diagnostic =>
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

structure CodeConfig where
  key? : Option String
  context : String

section
variable [Monad m] [MonadInfoTree m] [MonadResolveName m] [MonadEnv m] [MonadError m]

instance : Verso.ArgParse.FromArgs CodeConfig m where
  fromArgs := CodeConfig.mk <$> optional (.positional `key .string) <*> .named' `context false
end

private initialize authoredSourceCache : EnvExtension (Option (SourceIndex × String)) ←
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

private def getAuthoredSourceCache (source : String) : DocElabM (SourceIndex × String) := do
  if let some cached := authoredSourceCache.getState (← getEnv) then
    if cached.1.text == source then return cached
  -- Lean's parser already applied `crlfToLf` once when building `FileMap.source`;
  -- hash it directly so `\r\r\n` is not normalized twice.
  let cached := (SourceIndex.ofString source, hashHex (hash source))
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
  return some { module := mod, contentHash }

private def encodeLineStart (position : Lsp.Position) : String :=
  s!"{position.line}:{position.character}"

private def codeSource (contents : Lean.Doc.VersoCodeBlock) : DocElabM (String × String) := do
  let some rawRange := contents.raw.getRange? | throwError "LSP code requires source positions"
  let fileMap ← getFileMap
  let raw := rawRange.start.extract fileMap.source rawRange.stop
  let text := contents.getVersoCodeBlock
  let rawIndex := SourceIndex.ofString raw
  let textIndex := SourceIndex.ofString text
  let (fileIndex, _) ← getAuthoredSourceCache fileMap.source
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

/-- Experimental syntax: compilation records intent and never starts a server. -/
@[code_block]
def lspCode : CodeBlockExpanderOf CodeConfig
  | config, contents => do
    let request ← pendingCodeRequest config contents
    ``(Block.other (Block.lspCode $(quote request)) #[])

private def referenceSource (contents : Array Lean.Doc.VersoInline) : DocElabM (String × String) := do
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
  let (sourceIndex, _) ← getAuthoredSourceCache fileMap.source
  let some position := sourceIndex.position? range.start.byteIdx
    | throwErrorAt inline "invalid authored reference offset"
  return (text, encodeLineStart position)

/-- References record one authored inline in an explicitly named analysis context. -/
@[role]
def lspRef : RoleExpanderOf CodeConfig
  | config, contents => do
    let (text, lineStarts) ← referenceSource contents
    let request ← pendingRequest config .reference text lineStarts
    ``(Inline.other (Inline.lspReference $(quote request)) #[])

/-- Transform extension children as well as ordinary blocks. Other extensions'
opaque JSON is left alone; nested document data requires its own explicit hook. -/
private partial def mapPartM [Monad m] [MonadExceptOf String m] (f : Payload → m Payload)
    (part : Part Manual) : m (Part Manual) := do
  let onInline := fun (recurse : Verso.Doc.Inline Manual → m (Verso.Doc.Inline Manual))
      (container : Verso.Genre.Manual.Inline) (children : Array (Verso.Doc.Inline Manual)) => do
    let container ← if container.name == ``Inline.lspReference then
        let payload ← match fromJson? (α := Payload) container.data with
          | .ok payload => pure payload
          | .error message => throw message
        let payload ← f payload
        pure { container with data := toJson payload }
      else pure container
    return Verso.Doc.Inline.other container (← children.mapM recurse)
  let onBlock := fun (_ : Verso.Doc.Inline Manual → m (Verso.Doc.Inline Manual))
      (recurse : Verso.Doc.Block Manual → m (Verso.Doc.Block Manual))
      (container : Verso.Genre.Manual.Block) (children : Array (Verso.Doc.Block Manual)) => do
    let container ← if container.name == ``Block.lspCode then
        let payload ← match fromJson? (α := Payload) container.data with
          | .ok payload => pure payload
          | .error message => throw message
        let payload ← f payload
        pure { container with data := toJson payload }
      else pure container
    return Verso.Doc.Block.other container (← children.mapM recurse)
  return { part with
    title := ← part.title.mapM (·.rewriteOtherM onInline)
    content := ← part.content.mapM (·.rewriteOtherM onInline onBlock)
    subParts := ← part.subParts.mapM (mapPartM f) }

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

/-- Resolve only the authored modules referenced by this Manual, using absolute
Lean source directories, and verify that each compiled module's content hash
matches its authored source on disk. The returned resolver performs no filesystem IO. -/
def resolveModuleSources (srcDirs : Array System.FilePath) (part : Part Manual) :
    ExceptT String IO SourceResolver := do
  let dirs ← srcDirs.mapM fun dir => do
    validateSourceDir dir
    let canonical ← canonicalSourcePath dir
    unless ← canonical.isDir do throw s!"authored source path is not a directory: {dir}"
    pure canonical
  let action := mapPartM (m := StateT (Std.HashMap Name String) (Except String)) (fun payload => do
    if let some src := payload.intent.source? then
      validateSourceModule src.module
      validateContentHash src.contentHash
      let hashes ← get
      if let some expected := hashes[src.module]? then
        unless expected == src.contentHash do
          throw s!"conflicting authored source hash for {src.module}"
      else
        set (hashes.insert src.module src.contentHash)
    return payload) part
  let (_, expectedHashes) ← action.run {}
  let mut sources : Std.HashMap Name String := {}
  for (mod, expectedHash) in expectedHashes.toArray do
    let path ← findModuleSource dirs mod
    let diskText ← match ← (IO.FS.readFile path).toBaseIO with
      | .ok text => pure text
      | .error error => throw s!"cannot read authored source {path}: {error}"
    unless sourceContentHash diskText == expectedHash do
      throw s!"authored source file '{path}' does not match compiled module '{mod}' (stale or modified source)"
    sources := sources.insert mod (System.Uri.pathToUri path)
  return fun mod => match sources[mod]? with
    | some uri => .ok uri
    | none => .error s!"missing authored source for {mod}"

/-- Resolve compiled authored modules using the current source lookup. -/
def collect (resolveSource : SourceResolver) (part : Part Manual) : Except String (Array Request) := do
  let action := mapPartM (m := StateT (Array Request) (Except String)) (fun payload => do
    let request ← payload.toRequest resolveSource
    modify (·.push request)
    return payload) part
  return (← action.run #[]).2

private def resolveExternalLinks (snapshot : RequestSnapshot)
    (externalLink : DefinitionTarget → Option String) : Array (DefinitionTarget × String) := Id.run do
  let mut links := #[]
  for query in snapshot.queries do
    if let .ok #[target] := query.definitions then
      if !links.any (·.1 == target) then
        if let some href := externalLink target then
          links := links.push (target, href)
  return links

/-- Resolve compiled authored modules and attach matching snapshots for offline replay. -/
def enrich (resolveSource : SourceResolver) (bundle : Bundle) (part : Part Manual)
    (externalLink : DefinitionTarget → Option String := fun _ => none) :
    Except String (Part Manual) := do
  bundle.validate
  let byKey := bundle.requests.foldl (init := ({} : Std.HashMap String RequestSnapshot))
    fun map snapshot => map.insert snapshot.key snapshot
  let action := mapPartM (m := StateT (Std.HashMap String Request) (Except String)) (fun payload => do
    let request ← payload.toRequest resolveSource
    if let some previous := (← get)[request.key]? then
      unless previous == request do throw s!"conflicting request identity: {request.key}"
    else
      modify (·.insert request.key request)
    let some snapshot := byKey[request.key]?
      | throw s!"missing analysis for {request.key}"
    unless snapshot.matchesRequest request do throw s!"analysis request changed: {request.key}"
    let links := resolveExternalLinks snapshot externalLink
    return Payload.analyzed payload.intent snapshot links) part
  let (part, seen) ← action.run {}
  let usedContexts := seen.fold (init := ({} : Std.HashSet String)) fun contexts _ request =>
    contexts.insert request.context
  let contexts := bundle.contexts.filter fun context => usedContexts.contains context.key
  let content := part.content.filter fun
    | .other container _ => container.name != ``Block.lspContexts
    | _ => true
  return { part with content := #[.other (Block.lspContexts contexts) #[]] ++ content }

end VersoRosetta
