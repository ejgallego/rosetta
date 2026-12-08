/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta.Render
import Rosetta.FileUri
import VersoManual

namespace VersoRosetta
open Lean Lean.Elab Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual Rosetta
open Verso.Genre (Manual)

/-- Compiled intent stores a module name and a compact line map. -/
structure PendingRequest where
  key : String
  context : String
  kind : RequestKind
  text : String
  sourceModule? : Option Name
  lineStarts : String
deriving instance Quote for RequestKind

instance : Quote PendingRequest where
  quote request :=
    let sourceModule := match request.sourceModule? with
      | none => mkCIdent ``Option.none
      | some mod => Syntax.mkCApp ``Option.some #[quoteNameMk mod]
    ⟨Syntax.mkCApp ``PendingRequest.mk #[
      quote request.key, quote request.context, quote request.kind, quote request.text,
      sourceModule, quote request.lineStarts]⟩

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

instance : ToJson PendingRequest where
  toJson request :=
    -- ToJson is total. Use a present, invalid component list for names with
    -- numeric components or no components, so they cannot decode as synthetic.
    let parts := request.sourceModule?.map fun mod => (sourceModuleComponents? mod).getD #[]
    Json.mkObj [
      ("key", toJson request.key), ("context", toJson request.context),
      ("kind", toJson request.kind), ("text", toJson request.text),
      ("sourceModule", toJson parts), ("lineStarts", toJson request.lineStarts)]

instance : FromJson PendingRequest where
  fromJson? json := do
    let parts ← json.getObjValAs? (Option (Array String)) "sourceModule"
    let sourceModule? ← parts.mapM fun parts => do
      let mod := parts.foldl Name.str Name.anonymous
      validateSourceModule mod
      return mod
    return {
      key := ← json.getObjValAs? String "key", context := ← json.getObjValAs? String "context"
      kind := ← json.getObjValAs? RequestKind "kind", text := ← json.getObjValAs? String "text"
      sourceModule?, lineStarts := ← json.getObjValAs? String "lineStarts" }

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

private def PendingRequest.toRequest (pending : PendingRequest) (resolveSource : SourceResolver) :
    Except String Request := do
  let uri ← match pending.sourceModule? with
    | none => pure "authored:///<input>"
    | some mod => do
      validateSourceModule mod
      let uri ← resolveSource mod
      let invalid := s!"invalid authored source URI for {mod}"
      if uri.isEmpty || uri.contains '\x00' then throw invalid
      if uri.toLower.startsWith "file:" then
        if uri.any (fun (c : Char) => c.isWhitespace || c.toNat ≤ 0x20 || c.toNat == 0x7f) then
          throw invalid
        let some path := localFileUriPath? uri | throw invalid
        (validateSourceDir path).mapError fun _ => invalid
      pure uri
  let entries := pending.lineStarts.splitOn ";"
  unless entries.length == (SourceIndex.ofString pending.text).lineCount do
    throw s!"invalid authored line count: {pending.key}"
  let mut origins := #[]
  for entry in entries do
    let invalid := s!"invalid authored line start: {repr entry}"
    let [line, character] := entry.splitOn ":" | throw invalid
    let some line := parseLineNumber line | throw invalid
    let some character := parseLineNumber character | throw invalid
    if origins.back?.any (fun (previous : LineOrigin) => previous.line ≥ line) then
      throw s!"authored line starts must be strictly increasing: {pending.key}"
    origins := origins.push { uri, line, character }
  return {
    key := pending.key, context := pending.context, kind := pending.kind
    text := pending.text, origins }

/-- Keep compiled intent available to validate source resolution on replay. -/
inductive Payload where
  | pending (request : PendingRequest)
  | analyzed (pending : PendingRequest) (snapshot : RequestSnapshot)
deriving ToJson, FromJson

private def Payload.intent : Payload → PendingRequest
  | .pending request | .analyzed request _ => request

private def Payload.toRequest (payload : Payload) (resolveSource : SourceResolver) : Except String Request := do
  let request ← payload.intent.toRequest resolveSource
  if let .analyzed _ snapshot := payload then
    unless snapshot.request.sameContent request do throw s!"analysis request changed: {request.key}"
  return request

def Payload.snapshot? : Payload → Option RequestSnapshot
  | .pending _ => none
  | .analyzed _ snapshot => some snapshot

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
  discard <| externalTag id path s!"rosetta-{payload.intent.key}"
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
          Lean.Html.element "p" #[] (.text context.diagnosticCoverage),
          Lean.Html.element "ul" #[] <| .seq <| context.generatedDiagnostics.map fun diagnostic =>
            Lean.Html.element "li" #[] (.text s!"Context diagnostic: {diagnostic.message}")]
  toTeX := some <| fun _ go _ data _ => do
    match fromJson? (α := Array ContextObservation) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok contexts => go (.para #[.text <| String.intercalate "\n" <|
        contexts.toList.map (fun context => s!"{context.key}: {context.diagnosticCoverage}")])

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
      liftM <| codeHtml (g := Manual) payload.intent.text payload.snapshot? (state.htmlId id) (localLink state)
  toTeX := some <| fun _ go _ data _ => do
    match fromJson? (α := Payload) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok payload =>
      let code ← go (.code payload.intent.text)
      let diagnostics ← match payload.snapshot? with
        | none => pure Verso.Output.TeX.empty
        | some snapshot =>
          go (.para #[.text <| String.intercalate "\n" <|
            snapshot.diagnostics.toList.map (·.message)])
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
      liftM <| referenceHtml (g := Manual) payload.intent.text payload.snapshot? (state.htmlId id) (localLink state)
  toTeX := some <| fun go _ data _ => do
    match fromJson? (α := Payload) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok payload => go (.code payload.intent.text)

structure CodeConfig where
  key : String
  context : String

structure ReferenceConfig extends CodeConfig where
  written : Verso.ArgParse.WithSyntax String

section
variable [Monad m] [MonadInfoTree m] [MonadResolveName m] [MonadEnv m] [MonadError m]

instance : Verso.ArgParse.FromArgs CodeConfig m where
  fromArgs := CodeConfig.mk <$> .positional `key .string <*> .named' `context false

instance : Verso.ArgParse.FromArgs ReferenceConfig m where
  fromArgs := (fun key written context => { key, context, written }) <$>
    .positional `key .string <*> .positional `written (.withSyntax .string) <*> .named' `context false
end

private initialize authoredSourceIndex : EnvExtension (Option SourceIndex) ←
  registerEnvExtension (pure none) (asyncMode := .local)

private def getAuthoredSourceIndex (source : String) : DocElabM SourceIndex := do
  if let some index := authoredSourceIndex.getState (← getEnv) then
    if index.text == source then return index
  let index := SourceIndex.ofString source
  modifyEnv fun env => authoredSourceIndex.setState env (some index)
  return index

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

private def authoredSourceModule : DocElabM (Option Name) := do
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
  return some mod

private def encodeLineStart (position : Lsp.Position) : String :=
  s!"{position.line}:{position.character}"

private def codeSource (contents : Lean.Doc.VersoCodeBlock) : DocElabM (String × String) := do
  let some rawRange := contents.raw.getRange? | throwError "LSP code requires source positions"
  let fileMap ← getFileMap
  let raw := rawRange.start.extract fileMap.source rawRange.stop
  let text := contents.getVersoCodeBlock
  let rawIndex := SourceIndex.ofString raw
  let textIndex := SourceIndex.ofString text
  let fileIndex ← getAuthoredSourceIndex fileMap.source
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

/-- Experimental syntax: compilation records intent and never starts a server. -/
@[code_block]
def lspCode : CodeBlockExpanderOf CodeConfig
  | config, contents => do
    let (text, lineStarts) ← codeSource contents
    let request : PendingRequest := {
      key := requestKey config.context config.key, context := config.context
      kind := .code, text, sourceModule? := ← authoredSourceModule, lineStarts }
    ``(Block.other (Block.lspCode $(quote request)) #[])

/-- Named references are compiled as inert requests in an explicitly named scope. -/
@[role]
def lspRef : RoleExpanderOf ReferenceConfig
  | config, contents => do
    unless contents.isEmpty do throwError "lspRef displays its written name; its body must be empty"
    let text := config.written.val
    if text.isEmpty || (SourceIndex.ofString text).lineCount != 1 then
      throwError "expected a nonempty single-line reference"
    let some range := config.written.syntax.getRange? | throwError "reference requires source positions"
    let fileMap ← getFileMap
    let raw := range.start.extract fileMap.source range.stop
    unless raw == "\"" ++ text ++ "\"" do
      throwError "escaped reference literals are not supported by this experimental source mapper"
    let sourceIndex ← getAuthoredSourceIndex fileMap.source
    let some position := sourceIndex.position? (range.start.byteIdx + 1)
      | throwError "invalid authored reference offset"
    let request : PendingRequest := {
      key := requestKey config.context config.key, context := config.context
      kind := .reference, text, sourceModule? := ← authoredSourceModule
      lineStarts := encodeLineStart position }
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
    ExceptT String IO String := do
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
  return System.Uri.pathToUri path

/-- Resolve only the authored modules referenced by this Manual, using absolute
Lean source directories. The returned resolver performs no filesystem IO. -/
def resolveModuleSources (srcDirs : Array System.FilePath) (part : Part Manual) :
    ExceptT String IO SourceResolver := do
  let dirs ← srcDirs.mapM fun dir => do
    validateSourceDir dir
    let canonical ← canonicalSourcePath dir
    unless ← canonical.isDir do throw s!"authored source path is not a directory: {dir}"
    pure canonical
  let action := mapPartM (m := StateT (Std.HashSet Name) (Except String)) (fun payload => do
    if let some mod := payload.intent.sourceModule? then
      modify (·.insert mod)
    return payload) part
  let (_, modules) ← action.run {}
  let mut sources : Std.HashMap Name String := {}
  for mod in modules do
    sources := sources.insert mod (← findModuleSource dirs mod)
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

/-- Resolve compiled authored modules and attach matching snapshots for offline replay. -/
def enrich (resolveSource : SourceResolver) (bundle : Bundle) (part : Part Manual) :
    Except String (Part Manual) := do
  bundle.validate
  let byKey := bundle.requests.foldl (init := ({} : Std.HashMap String RequestSnapshot))
    fun map snapshot => map.insert snapshot.request.key snapshot
  let action := mapPartM (m := StateT (Std.HashMap String Request) (Except String)) (fun payload => do
    let request ← payload.toRequest resolveSource
    if let some previous := (← get)[request.key]? then
      unless previous == request do throw s!"conflicting request identity: {request.key}"
    else
      modify (·.insert request.key request)
    let some snapshot := byKey[request.key]?
      | throw s!"missing analysis for {request.key}"
    let snapshot ← snapshot.bind request
    return Payload.analyzed payload.intent snapshot) part
  let (part, seen) ← action.run {}
  let usedContexts := seen.fold (init := ({} : Std.HashSet String)) fun contexts _ request =>
    contexts.insert request.context
  let contexts := bundle.contexts.filter fun context => usedContexts.contains context.key
  let content := part.content.filter fun
    | .other container _ => container.name != ``Block.lspContexts
    | _ => true
  return { part with content := #[.other (Block.lspContexts contexts) #[]] ++ content }

end VersoRosetta
