/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta.Document
import Rosetta.FileUri

namespace VersoRosetta
open Lean Rosetta

namespace ManualPrivate

def hashHex (value : UInt64) : String := value.toBitVec.toHex

def isLowerHexDigit (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def validateContentHash (digest : String) : Except String Unit := do
  unless digest.length == 16 && digest.all isLowerHexDigit do
    throw s!"invalid authored source hash: {repr digest}"

def sourceModuleComponents? (mod : Name) : Option (Array String) := do
  guard (!mod.isAnonymous)
  mod.components.toArray.mapM fun
    | .str _ part => some part
    | _ => none

def validateSourceModule (mod : Name) : Except String Unit := do
  let invalid := s!"invalid authored source module: {mod}"
  let some parts := sourceModuleComponents? mod | throw invalid
  unless parts.all (fun part => !part.isEmpty && part != "." && part != ".." &&
      !part.any (fun c => #['/', '\\', '\x00', ':'].contains c)) do
    throw invalid

def validatePackageId (mod : Name) (packageId? : Option String) : Except String Unit := do
  if let some pkgId := packageId? then
    if pkgId.trimAscii.isEmpty || pkgId.contains '\x00' then
      throw s!"invalid authored package id for {mod}: {repr pkgId}"

def validateSourceDir (dir : System.FilePath) : Except String Unit := do
  let path := dir.toString
  if path.contains '\x00' then throw "authored source directory contains NUL"
  if let drive :: ':' :: rest := path.toList then
    if drive.isAlpha && !(rest.head?.any (fun c => c == '/' || c == '\\')) then
      throw s!"authored source directory must not be drive-relative: {dir}"
  unless dir.isAbsolute do throw s!"authored source directory must be absolute: {dir}"

def parseLineNumber (text : String) : Option Nat := do
  guard (!text.isEmpty && text.all Char.isDigit)
  text.toNat?

def parseLineStarts (key text lineStarts : String) : Except String (Array Lsp.Position) := do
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

def optionalStringField (json : Json) (field : String) : Except String (Option String) := do
  match json.getObjVal? field with
  | .error _ | .ok .null => return none
  | .ok value => return some (← fromJson? value)

end ManualPrivate

public section

/-- Compact 64-bit content fingerprint for raw disk files used to detect stale
or modified authored sources. Delegates to `Rosetta.contentHash` (normalizes
CRLF to LF once to match Lean's `FileMap.source`; non-cryptographic and
Lean-toolchain-dependent; binds text identity only with no verification or
integrity guarantee). -/
def sourceContentHash (text : String) : String :=
  Rosetta.contentHash text

/-- Authored Lean module, content digest, and optional Lake package identity
recorded when compiling a Manual. Contains no filesystem paths so Lake artifacts
remain relocatable across checkouts and `srcDir` moves. -/
structure AuthoredSource where
  module : Name
  contentHash : String
  /-- Owning compiler package identity (`Environment.getModulePackage?`), when built inside a Lake package. -/
  packageId? : Option String := none
deriving BEq

end

def ManualPrivate.validateAuthoredSource (src : AuthoredSource) : Except String Unit := do
  ManualPrivate.validateSourceModule src.module
  ManualPrivate.validateContentHash src.contentHash
  ManualPrivate.validatePackageId src.module src.packageId?

public section

def AuthoredSource.toJson (source : AuthoredSource) : Json :=
  -- ToJson is total. Use a present, invalid component list for names with
  -- numeric components or no components, so they cannot decode as synthetic.
  let parts := (ManualPrivate.sourceModuleComponents? source.module).getD #[]
  let fields := [("module", Lean.toJson parts), ("contentHash", Lean.toJson source.contentHash)]
  let fields := match source.packageId? with
    | some pkgId => fields ++ [("packageId", Lean.toJson pkgId)]
    | none => fields
  Json.mkObj fields

def AuthoredSource.fromJson? (json : Json) : Except String AuthoredSource := do
  let parts ← json.getObjValAs? (Array String) "module"
  let mod := parts.foldl Name.str Name.anonymous
  let contentHash ← json.getObjValAs? String "contentHash"
  let packageId? ← ManualPrivate.optionalStringField json "packageId"
  let src : AuthoredSource := { module := mod, contentHash, packageId? }
  ManualPrivate.validateAuthoredSource src
  return src

instance : ToJson AuthoredSource where
  toJson := AuthoredSource.toJson

instance : FromJson AuthoredSource where
  fromJson? := AuthoredSource.fromJson?

/-- Compiled intent stores an authored source (module and content hash) and a compact line map. -/
structure PendingRequest where
  key : String
  context : String
  kind : RequestKind
  text : String
  source? : Option AuthoredSource
  lineStarts : String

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

/-- Convert a compiled `PendingRequest` into a concrete `Request` using the
given `SourceResolver`. Validates authored source metadata, URI well-formedness,
and line-start monotonicity. -/
def PendingRequest.toRequest (pending : PendingRequest) (resolveSource : SourceResolver) :
    Except String Request := do
  let uri ← match pending.source? with
    | none => pure "authored:///<input>"
    | some src => do
      ManualPrivate.validateAuthoredSource src
      let uri ← resolveSource src.module
      let invalid := s!"invalid authored source URI for {src.module}"
      if uri.isEmpty || uri.contains '\x00' then throw invalid
      if uri.toLower.startsWith "file:" then
        if uri.any (fun (c : Char) => c.isWhitespace || c.toNat ≤ 0x20 || c.toNat == 0x7f) then
          throw invalid
        let some path := localFileUriPath? uri | throw invalid
        (ManualPrivate.validateSourceDir path).mapError fun _ => invalid
      pure uri
  let positions ← ManualPrivate.parseLineStarts pending.key pending.text pending.lineStarts
  let origins := positions.map fun pos => { uri, line := pos.line, character := pos.character : LineOrigin }
  return {
    key := pending.key, context := pending.context, kind := pending.kind
    text := pending.text, origins }

/-- Logical identity is independent of delimiters and rendered occurrences. -/
def requestKey (context key : String) : String := (toJson (context, key)).compress

/-- Common configuration for `lspCode` blocks, `lspRef` roles, and custom
Verso extensions constructing `PendingRequest`s. Defined here so `CodeConfig.mk`
and record updates are available in both object and `meta` phases. -/
structure CodeConfig where
  key? : Option String
  context : String

/-- Build a relocatable `SourceExcerptRequest` targeting an existing workspace or
external library symbol, file slice, or definition without starting a prover. -/
@[nospecialize]
def pendingSourceExcerpt [Monad m] [MonadError m] (context : String) (target : SourceTarget)
    (key? : Option String := none) : m SourceExcerptRequest := do
  if let .error msg := target.validate then
    throwError msg
  let key := match key? with
    | some explicit => requestKey context explicit
    | none =>
      let identity := (Json.arr #[toJson context, toJson "excerpt", toJson target]).compress
      (Json.arr #[toJson context, toJson "excerpt", toJson (ManualPrivate.hashHex (hash identity))]).compress
  return { key, context, target }

end

end VersoRosetta
