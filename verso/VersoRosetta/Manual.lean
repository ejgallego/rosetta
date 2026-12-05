/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta.Render
import VersoManual

namespace VersoRosetta
open Lean Lean.Elab Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual Rosetta
open Verso.Genre (Manual)

/-- Compiled intent stores one workspace-relative path and a compact line map. -/
structure PendingRequest where
  key : String
  context : String
  kind : RequestKind
  text : String
  sourcePath? : Option String
  lineStarts : String
deriving ToJson, FromJson

deriving instance Quote for RequestKind
deriving instance Quote for PendingRequest

private def validateSourcePath (path : String) : Except String Unit := do
  let hasDrivePrefix := match (path.take 2).toString.toList with
    | [drive, ':'] => drive.isAlpha
    | _ => false
  if hasDrivePrefix || (System.FilePath.mk path).isAbsolute || path.contains '\\' ||
      path.contains '\x00' || (path.splitOn "/").any (fun part => part.isEmpty || part == "." || part == "..") then
    throw s!"invalid workspace-relative authored source path: {repr path}"

private def validateSourceRoot (sourceRoot : System.FilePath) : Except String Unit := do
  unless sourceRoot.isAbsolute do throw "authored source root must be absolute"

private def PendingRequest.toRequest (pending : PendingRequest) (sourceRoot : System.FilePath) :
    Except String Request := do
  let uri ← match pending.sourcePath? with
    | none => pure "authored:///<input>"
    | some path => do
      validateSourcePath path
      let root := sourceRoot.normalize
      let file := if root.toString.endsWith System.FilePath.pathSeparator then
          System.FilePath.mk (root.toString ++ path)
        else root / path
      pure (System.Uri.pathToUri file)
  let entries := pending.lineStarts.splitOn ";"
  unless entries.length == (SourceIndex.ofString pending.text).lineCount do
    throw s!"invalid authored line count: {pending.key}"
  let origins ← entries.toArray.mapM fun entry => do
    let [line, character] := entry.splitOn ":"
      | throw s!"invalid authored line start: {repr entry}"
    let some line := line.toNat? | throw s!"invalid authored line start: {repr entry}"
    let some character := character.toNat? | throw s!"invalid authored line start: {repr entry}"
    pure ({ uri, line, character } : LineOrigin)
  return {
    key := pending.key, context := pending.context, kind := pending.kind
    text := pending.text, origins }

/-- Each phase owns the request exactly once, including its source text. -/
inductive Payload where
  | pending (request : PendingRequest)
  | analyzed (snapshot : RequestSnapshot)
deriving ToJson, FromJson

private def Payload.toRequest (payload : Payload) (sourceRoot : System.FilePath) : Except String Request :=
  match payload with
  | .pending request => request.toRequest sourceRoot
  | .analyzed snapshot => pure snapshot.request

private def Payload.key : Payload → String
  | .pending request => request.key
  | .analyzed snapshot => snapshot.request.key

private def Payload.text : Payload → String
  | .pending request => request.text
  | .analyzed snapshot => snapshot.request.text

def Payload.snapshot? : Payload → Option RequestSnapshot
  | .pending _ => none
  | .analyzed snapshot => some snapshot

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
  discard <| externalTag id path s!"rosetta-{payload.key}"
  modify fun state =>
    if (state.getDomainObject? requestDomain payload.key).isSome then state
    else state.saveDomainObject requestDomain payload.key id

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
      liftM <| codeHtml (g := Manual) payload.text payload.snapshot? (state.htmlId id) (localLink state)
  toTeX := some <| fun _ go _ data _ => do
    match fromJson? (α := Payload) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok payload =>
      let code ← go (.code payload.text)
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
      liftM <| referenceHtml (g := Manual) payload.text payload.snapshot? (state.htmlId id) (localLink state)
  toTeX := some <| fun go _ data _ => do
    match fromJson? (α := Payload) data with
    | .error message => Verso.reportError message *> pure .empty
    | .ok payload => go (.code payload.text)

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

private def authoredSourcePath : DocElabM (Option String) := do
  let fileName ← getFileName
  if fileName.startsWith '<' && fileName.endsWith '>' then return none
  let root ← IO.FS.realPath (← IO.currentDir)
  let file ← IO.FS.realPath fileName
  let parts := root.components
  let parts := if parts.getLast? == some "" then parts.dropLast else parts
  let some relative := parts.isPrefixOf? file.components
    | throwError "authored source file {file} is outside the workspace directory {root}"
  let path := String.intercalate "/" relative
  match validateSourcePath path with
  | .ok () => return some path
  | .error message => throwError message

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
      kind := .code, text, sourcePath? := ← authoredSourcePath, lineStarts }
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
      kind := .reference, text, sourcePath? := ← authoredSourcePath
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

/-- Resolve compiled authored paths relative to an absolute source root. -/
def collect (sourceRoot : System.FilePath) (part : Part Manual) : Except String (Array Request) := do
  validateSourceRoot sourceRoot
  let action := mapPartM (m := StateT (Array Request) (Except String)) (fun payload => do
    let request ← payload.toRequest sourceRoot
    modify (·.push request)
    return payload) part
  return (← action.run #[]).2

/-- Resolve compiled requests under the source root used for analysis, and attach
matching snapshots for offline replay. -/
def enrich (sourceRoot : System.FilePath) (bundle : Bundle) (part : Part Manual) :
    Except String (Part Manual) := do
  validateSourceRoot sourceRoot
  bundle.validate
  let action := mapPartM (m := StateT (Std.HashSet String) (Except String)) (fun payload => do
    let request ← payload.toRequest sourceRoot
    let snapshot ← bundle.find request
    modify (·.insert request.context)
    return Payload.analyzed snapshot) part
  let (part, usedContexts) ← action.run {}
  let contexts := bundle.contexts.filter fun context => usedContexts.contains context.key
  let content := part.content.filter fun
    | .other container _ => container.name != ``Block.lspContexts
    | _ => true
  return { part with content := #[.other (Block.lspContexts contexts) #[]] ++ content }

end VersoRosetta
