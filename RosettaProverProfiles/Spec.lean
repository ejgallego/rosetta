/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import RosettaProverProfiles.Common
public import RosettaProverProfiles.Rust
public import RosettaProverProfiles.Coq
public import RosettaProverProfiles.Clangd
public import RosettaProverProfiles.Lean
public import RosettaProverProfiles.Isabelle

public section

namespace Rosetta.ProverProfiles
open Lean

/-- Built-in prover profile kinds supported by declarative `ProfileSpec` configs. -/
inductive ProverKind where
  | rust
  | coq
  | clangd
  | lean
  | isabelle
  deriving BEq, Inhabited, Repr

def ProverKind.toString : ProverKind → String
  | .rust => "rust"
  | .coq => "coq"
  | .clangd => "clangd"
  | .lean => "lean"
  | .isabelle => "isabelle"

instance : ToString ProverKind := ⟨ProverKind.toString⟩

instance : ToJson ProverKind where
  toJson kind := toJson kind.toString

instance : FromJson ProverKind where
  fromJson? json := do
    let raw ← fromJson? (α := String) json
    match raw.trimAscii.toString.toLower with
    | "rust" => pure .rust
    | "coq" | "rocq" => pure .coq
    | "clangd" => pure .clangd
    | "lean" | "lean4" => pure .lean
    | "isabelle" => pure .isabelle
    | other => throw s!"unsupported Rosetta prover kind '{other}' (expected rust, coq/rocq, clangd, lean/lean4, or isabelle)"

/-- Declarative, JSON-serializable specification for building a built-in
`Rosetta.ContextProfile` without writing custom Lean runner boilerplate. -/
structure ProfileSpec where
  /-- Rosetta context key (e.g. `"rust"`, `"rocq"`, `"isabelle"`, `"isabelle-terms"`). -/
  context : String
  /-- Built-in prover kind. -/
  kind : ProverKind
  /-- Project root directory (resolved relative to `baseDir?` when relative). -/
  root : System.FilePath
  /-- Optional server executable override (defaults to `"rust-analyzer"`, `"coq-lsp"`,
  `"clangd"`, `"lean"`, or `ISABELLE` / `"isabelle"`). -/
  command? : Option String := none
  /-- Optional server CLI arguments (`lean` defaults to `#["--server"]` when both
  `command?` and `args?` are omitted). Disallowed for `isabelle`. -/
  args? : Option (Array String) := none
  /-- Environment variable overrides (`none` unsets the variable). -/
  env : Array (String × Option String) := #[]
  /-- Optional LSP `initializationOptions` JSON object (merged with prover defaults).
  Disallowed for `isabelle`. -/
  initializationOptions : Json := .null
  /-- Optional LSP `workspace/configuration` entries (`section → JSON`).
  Disallowed for `isabelle`. -/
  configuration : Array (String × Json) := #[]
  /-- Per-request LSP timeout in milliseconds (default `60000`). -/
  timeoutMs : Nat := 60000
  /-- Optional per-stage shutdown grace timeout in milliseconds (`5000` for Isabelle, `500` otherwise). -/
  closeTimeoutMs? : Option Nat := none
  /-- Optional readiness wait timeout in milliseconds (`30000` for Isabelle, `60000` otherwise). -/
  readinessTimeoutMs? : Option Nat := none
  /-- Optional caller-owned provenance JSON stored in saved bundles. -/
  provenance : Json := .null
  /-- Existing project member path (required for `rust`, `coq`, `clangd`; optional for `lean`; disallowed for `isabelle`). -/
  document? : Option System.FilePath := none
  /-- Optional language ID override for `clangd` (default `"cpp"`). -/
  languageId? : Option String := none
  /-- Optional compilation database directory for `clangd`. -/
  compileCommandsDir? : Option System.FilePath := none
  /-- Enable background indexing for `clangd` (default `false`). -/
  backgroundIndex : Bool := false
  /-- Optional preamble text for `clangd` or `lean`. -/
  preamble : String := ""
  /-- Isabelle logic session (default `"HOL"`). -/
  logic : String := "HOL"
  /-- Additional Isabelle session directories (`-d`). -/
  sessionDirectories : Array System.FilePath := #[]
  /-- Isabelle base theory imports (default `#["Main"]`). -/
  imports : Array String := #["Main"]
  /-- Isabelle term cartouche mode for reference contexts (default `false`). -/
  termReferences : Bool := false
  /-- Isabelle `-n` (no-build) flag (default `true`). -/
  noBuild : Bool := true
  deriving BEq

private def checkNonEmptyNoNul (label value : String) : Except String String := do
  if value.trimAscii.isEmpty || value.contains '\x00' then
    throw s!"{label} must be a non-empty string without NUL"
  return value

private def allowedKeysForKind : ProverKind → Array String
  | .rust | .coq => #[
      "context", "kind", "root", "command", "args", "env",
      "initializationOptions", "configuration", "timeoutMs", "closeTimeoutMs",
      "readinessTimeoutMs", "provenance", "document"]
  | .clangd => #[
      "context", "kind", "root", "command", "args", "env",
      "initializationOptions", "configuration", "timeoutMs", "closeTimeoutMs",
      "readinessTimeoutMs", "provenance", "document", "languageId",
      "compileCommandsDir", "backgroundIndex", "preamble"]
  | .lean => #[
      "context", "kind", "root", "command", "args", "env",
      "initializationOptions", "configuration", "timeoutMs", "closeTimeoutMs",
      "readinessTimeoutMs", "provenance", "document", "preamble"]
  | .isabelle => #[
      "context", "kind", "root", "command", "executable", "env",
      "timeoutMs", "closeTimeoutMs", "readinessTimeoutMs", "provenance",
      "logic", "sessionDirectories", "imports", "termReferences", "noBuild"]

private def optField? [FromJson α] (obj : Json) (name : String) : Except String (Option α) :=
  match obj.getObjVal? name with
  | .error _ => pure none
  | .ok .null => pure none
  | .ok val => some <$> fromJson? val

private def parseEnvField (obj : Json) : Except String (Array (String × Option String)) := do
  match obj.getObjVal? "env" with
  | .error _ | .ok .null => pure #[]
  | .ok (.obj map) =>
    let mut out : Array (String × Option String) := #[]
    for (k, v) in map.toArray do
      if k.isEmpty || k.contains '\x00' || k.contains '=' then
        throw s!"invalid environment variable name '{k}'"
      match v with
      | .null => out := out.push (k, none)
      | .str s =>
        if s.contains '\x00' then
          throw s!"environment variable '{k}' value must not contain NUL"
        out := out.push (k, some s)
      | _ => throw s!"environment variable '{k}' must map to a string or null"
    return out
  | .ok _ => throw "field 'env' must be a JSON object mapping variable names to strings or null"

private def parseConfigField (obj : Json) : Except String (Array (String × Json)) := do
  match obj.getObjVal? "configuration" with
  | .error _ | .ok .null => pure #[]
  | .ok (.obj map) =>
    let mut out : Array (String × Json) := #[]
    for (k, v) in map.toArray do
      if k.isEmpty || k.contains '\x00' then
        throw "configuration section key must be non-empty without NUL"
      out := out.push (k, v)
    return out
  | .ok _ => throw "field 'configuration' must be a JSON object"

private def parseInitOptionsField (obj : Json) : Except String Json := do
  match obj.getObjVal? "initializationOptions" with
  | .error _ | .ok .null => pure .null
  | .ok v@(.obj _) => pure v
  | .ok _ => throw "field 'initializationOptions' must be a JSON object or null"

/-- Validate a `ProfileSpec` independently of JSON parsing, rejecting empty/NUL
strings, duplicate or invalid environment/configuration keys, disallowed
prover-specific fields, and malformed Isabelle imports. -/
def ProfileSpec.validate (spec : ProfileSpec) : Except String Unit := do
  let _ ← checkNonEmptyNoNul "context" spec.context.trimAscii.toString
  let _ ← checkNonEmptyNoNul "root" spec.root.toString
  if let some cmd := spec.command? then
    let _ ← checkNonEmptyNoNul "command" cmd
  if let some args := spec.args? then
    if spec.kind == .isabelle then
      throw s!"unsupported field 'args' for Rosetta 'isabelle' profile '{spec.context}'"
    for arg in args do
      if arg.contains '\x00' then
        throw s!"Rosetta profile '{spec.context}' argument must not contain NUL"
  let mut seenEnv : Std.HashSet String := {}
  for (k, v?) in spec.env do
    if k.isEmpty || k.contains '\x00' || k.contains '=' then
      throw s!"invalid environment variable name '{k}'"
    if seenEnv.contains k then
      throw s!"duplicate environment variable '{k}' in Rosetta profile '{spec.context}'"
    seenEnv := seenEnv.insert k
    if let some v := v? then
      if v.contains '\x00' then
        throw s!"environment variable '{k}' value must not contain NUL"
  if spec.kind == .isabelle then
    unless spec.initializationOptions == .null do
      throw s!"unsupported field 'initializationOptions' for Rosetta 'isabelle' profile '{spec.context}'"
    unless spec.configuration.isEmpty do
      throw s!"unsupported field 'configuration' for Rosetta 'isabelle' profile '{spec.context}'"
  else
    unless spec.initializationOptions == .null || spec.initializationOptions.getObj?.isOk do
      throw "field 'initializationOptions' must be a JSON object or null"
    let mut seenCfg : Std.HashSet String := {}
    for (k, _) in spec.configuration do
      if k.isEmpty || k.contains '\x00' then
        throw "configuration section key must be non-empty without NUL"
      if seenCfg.contains k then
        throw s!"duplicate configuration section '{k}' in Rosetta profile '{spec.context}'"
      seenCfg := seenCfg.insert k
  if let some doc := spec.document? then
    let _ ← checkNonEmptyNoNul "document" doc.toString
  match spec.kind with
  | .rust | .coq | .clangd =>
    if spec.document?.isNone then
      throw s!"Rosetta '{spec.kind}' profile '{spec.context}' requires field 'document'"
  | .lean => pure ()
  | .isabelle =>
    if spec.document?.isSome then
      throw s!"unsupported field 'document' for Rosetta 'isabelle' profile '{spec.context}'"
  if let some lang := spec.languageId? then
    if spec.kind != .clangd then
      throw s!"unsupported field 'languageId' for Rosetta '{spec.kind}' profile '{spec.context}'"
    let _ ← checkNonEmptyNoNul "languageId" lang
    if !(#["c", "cpp", "objective-c", "objective-cpp"].contains lang) then
      throw s!"unsupported clangd language ID: {lang}"
  if let some dir := spec.compileCommandsDir? then
    if spec.kind != .clangd then
      throw s!"unsupported field 'compileCommandsDir' for Rosetta '{spec.kind}' profile '{spec.context}'"
    let _ ← checkNonEmptyNoNul "compileCommandsDir" dir.toString
  if spec.backgroundIndex && spec.kind != .clangd then
    throw s!"unsupported field 'backgroundIndex' for Rosetta '{spec.kind}' profile '{spec.context}'"
  if !spec.preamble.isEmpty && spec.kind != .clangd && spec.kind != .lean then
    throw s!"unsupported field 'preamble' for Rosetta '{spec.kind}' profile '{spec.context}'"
  if spec.preamble.contains '\x00' then
    throw s!"Rosetta profile '{spec.context}' preamble must not contain NUL"
  if spec.kind == .isabelle then
    let _ ← checkNonEmptyNoNul "logic" spec.logic
    for dir in spec.sessionDirectories do
      let _ ← checkNonEmptyNoNul "sessionDirectories entry" dir.toString
    unless !spec.imports.isEmpty && spec.imports.all (fun name =>
        !name.isEmpty && name.toList.all (fun c => c >= ' ' && c != '"' && c != '\\')) do
      throw "expected nonempty Isabelle import names without quotes or backslashes"
  else
    unless spec.logic == "HOL" do
      throw s!"unsupported field 'logic' for Rosetta '{spec.kind}' profile '{spec.context}'"
    unless spec.sessionDirectories.isEmpty do
      throw s!"unsupported field 'sessionDirectories' for Rosetta '{spec.kind}' profile '{spec.context}'"
    unless spec.imports == #["Main"] do
      throw s!"unsupported field 'imports' for Rosetta '{spec.kind}' profile '{spec.context}'"
    if spec.termReferences then
      throw s!"unsupported field 'termReferences' for Rosetta '{spec.kind}' profile '{spec.context}'"
    unless spec.noBuild do
      throw s!"unsupported field 'noBuild' for Rosetta '{spec.kind}' profile '{spec.context}'"

private def parseProfileSpecWithContext (defaultContext? : Option String) (json : Json) :
    Except String ProfileSpec := do
  let .obj map := json | throw "Rosetta profile spec must be a JSON object"
  let kind ← match json.getObjVal? "kind" with
    | .ok val => fromJson? (α := ProverKind) val
    | .error _ => throw "Rosetta profile spec missing required field 'kind'"
  let allowed := allowedKeysForKind kind
  for (key, _) in map.toArray do
    unless allowed.contains key do
      throw s!"unsupported field '{key}' for Rosetta '{kind}' profile"
  let context ← match ← optField? (α := String) json "context", defaultContext? with
    | some ctx, some keyCtx =>
      let trimmed := ctx.trimAscii.toString
      let keyTrimmed := keyCtx.trimAscii.toString
      unless trimmed == keyTrimmed do
        throw s!"profile context '{trimmed}' does not match enclosing key '{keyTrimmed}'"
      pure trimmed
    | some ctx, none => pure ctx.trimAscii.toString
    | none, some keyCtx => pure keyCtx.trimAscii.toString
    | none, none => throw "Rosetta profile spec missing required field 'context'"
  let rootRaw ← match ← optField? (α := String) json "root" with
    | some r => pure r
    | none => throw s!"Rosetta profile '{context}' missing required field 'root'"
  let command? ← match ← optField? (α := String) json "command", ← optField? (α := String) json "executable" with
    | some _, some _ =>
      throw s!"Rosetta profile '{context}' cannot specify both 'command' and 'executable'"
    | some c, none => pure (some c)
    | none, some e => pure (some e)
    | none, none => pure none
  let args? ← optField? (α := Array String) json "args"
  let env ← parseEnvField json
  let initializationOptions ← parseInitOptionsField json
  let configuration ← parseConfigField json
  let timeoutMs := (← optField? (α := Nat) json "timeoutMs").getD 60000
  let closeTimeoutMs? ← optField? (α := Nat) json "closeTimeoutMs"
  let readinessTimeoutMs? ← optField? (α := Nat) json "readinessTimeoutMs"
  let provenance := match json.getObjVal? "provenance" with | .ok v => v | .error _ => .null
  let document? := (← optField? (α := String) json "document").map System.FilePath.mk
  let languageId? ← optField? (α := String) json "languageId"
  let compileCommandsDir? := (← optField? (α := String) json "compileCommandsDir").map System.FilePath.mk
  let backgroundIndex := (← optField? (α := Bool) json "backgroundIndex").getD false
  let preamble := (← optField? (α := String) json "preamble").getD ""
  let logic := (← optField? (α := String) json "logic").getD "HOL"
  let sessionDirectories := ((← optField? (α := Array String) json "sessionDirectories").getD #[]).map System.FilePath.mk
  let imports := (← optField? (α := Array String) json "imports").getD #["Main"]
  let termReferences := (← optField? (α := Bool) json "termReferences").getD false
  let noBuild := (← optField? (α := Bool) json "noBuild").getD true
  let spec : ProfileSpec := {
    context, kind, root := System.FilePath.mk rootRaw
    command?, args?, env, initializationOptions, configuration
    timeoutMs, closeTimeoutMs?, readinessTimeoutMs?, provenance
    document?, languageId?, compileCommandsDir?, backgroundIndex, preamble
    logic, sessionDirectories, imports, termReferences, noBuild }
  spec.validate
  return spec

/-- Parse a single `ProfileSpec` from JSON, strictly validating prover-specific fields. -/
def ProfileSpec.fromJson? (json : Json) : Except String ProfileSpec :=
  parseProfileSpecWithContext none json

instance : FromJson ProfileSpec := ⟨ProfileSpec.fromJson?⟩

instance : ToJson ProfileSpec where
  toJson spec := Id.run do
    let mut fields : List (String × Json) := [
      ("context", toJson spec.context),
      ("kind", toJson spec.kind),
      ("root", toJson spec.root.toString)]
    if let some cmd := spec.command? then
      fields := fields ++ [(if spec.kind == .isabelle then "executable" else "command", toJson cmd)]
    if spec.kind != .isabelle then
      if let some args := spec.args? then
        fields := fields ++ [("args", toJson args)]
    if !spec.env.isEmpty then
      let envObj := Json.mkObj <| spec.env.toList.map fun (k, v?) =>
        (k, match v? with | some v => toJson v | none => .null)
      fields := fields ++ [("env", envObj)]
    if spec.kind != .isabelle && spec.initializationOptions != .null then
      fields := fields ++ [("initializationOptions", spec.initializationOptions)]
    if spec.kind != .isabelle && !spec.configuration.isEmpty then
      fields := fields ++ [("configuration", Json.mkObj spec.configuration.toList)]
    if spec.timeoutMs != 60000 then
      fields := fields ++ [("timeoutMs", toJson spec.timeoutMs)]
    if let some closeMs := spec.closeTimeoutMs? then
      fields := fields ++ [("closeTimeoutMs", toJson closeMs)]
    if let some readyMs := spec.readinessTimeoutMs? then
      fields := fields ++ [("readinessTimeoutMs", toJson readyMs)]
    if spec.provenance != .null then
      fields := fields ++ [("provenance", spec.provenance)]
    match spec.kind with
    | .rust | .coq =>
      if let some doc := spec.document? then
        fields := fields ++ [("document", toJson doc.toString)]
    | .clangd =>
      if let some doc := spec.document? then
        fields := fields ++ [("document", toJson doc.toString)]
      if let some lang := spec.languageId? then
        fields := fields ++ [("languageId", toJson lang)]
      if let some dir := spec.compileCommandsDir? then
        fields := fields ++ [("compileCommandsDir", toJson dir.toString)]
      if spec.backgroundIndex then
        fields := fields ++ [("backgroundIndex", toJson true)]
      if !spec.preamble.isEmpty then
        fields := fields ++ [("preamble", toJson spec.preamble)]
    | .lean =>
      if let some doc := spec.document? then
        fields := fields ++ [("document", toJson doc.toString)]
      if !spec.preamble.isEmpty then
        fields := fields ++ [("preamble", toJson spec.preamble)]
    | .isabelle =>
      if spec.logic != "HOL" then
        fields := fields ++ [("logic", toJson spec.logic)]
      if !spec.sessionDirectories.isEmpty then
        fields := fields ++ [("sessionDirectories", toJson (spec.sessionDirectories.map (·.toString)))]
      if spec.imports != #["Main"] then
        fields := fields ++ [("imports", toJson spec.imports)]
      if spec.termReferences then
        fields := fields ++ [("termReferences", toJson true)]
      if !spec.noBuild then
        fields := fields ++ [("noBuild", toJson false)]
    return Json.mkObj fields

/-- Parse declarative Rosetta profile specifications from either:
- a JSON array of `ProfileSpec` objects (each containing `"context"`), or
- a JSON object mapping context names to `ProfileSpec` objects (inheriting `"context"` from the key).
Rejects duplicate context keys. -/
def parseProfileSpecs (json : Json) : Except String (Array ProfileSpec) := do
  let specs ← match json with
    | .arr items => items.mapM (parseProfileSpecWithContext none)
    | .obj map => map.toArray.mapM fun (ctx, val) => parseProfileSpecWithContext (some ctx) val
    | _ => throw "Rosetta profile specs must be a JSON array or a context-keyed JSON object"
  let mut seen : Std.HashSet String := {}
  for spec in specs do
    if seen.contains spec.context then
      throw s!"duplicate Rosetta profile context '{spec.context}'"
    seen := seen.insert spec.context
  return specs

private def resolveBaseDir (baseDir? : Option System.FilePath) : EIO ClientError System.FilePath := do
  match baseDir? with
  | none => IO.currentDir
  | some dir =>
    if dir.isAbsolute then pure dir
    else pure ((← IO.currentDir) / dir)

private def resolvePathAgainst (baseDir path : System.FilePath) : System.FilePath :=
  if path.isAbsolute then path else baseDir / path

private def resolveCommandAgainst (baseDir : System.FilePath) (cmd : String) : String :=
  let path := System.FilePath.mk cmd
  if path.isAbsolute || (!cmd.contains '/' && !cmd.contains '\\') then cmd
  else (baseDir / path).toString

private def requireRootDir (context : String) (root : System.FilePath) :
    EIO ClientError System.FilePath := do
  let metaData ← match ← root.metadata.toBaseIO with
    | .ok m => pure m
    | .error (.noFileOrDirectory ..) =>
      throw (.invalidInput s!"Rosetta profile '{context}' root directory '{root}' does not exist")
    | .error err => throw (.io err)
  unless metaData.type == .dir do
    throw (.invalidInput s!"Rosetta profile '{context}' root path '{root}' is not a directory")
  IO.FS.realPath root

/-- Lower a declarative `ProfileSpec` into a live- or batch-ready `Rosetta.ContextProfile`,
resolving relative `root` (and relative path-containing `command?`) paths against `baseDir?`
(defaulting to the current working directory). -/
def ProfileSpec.toProfile (spec : ProfileSpec) (baseDir? : Option System.FilePath := none) :
    EIO ClientError ContextProfile := do
  EIO.ofExcept <| spec.validate.mapError ClientError.invalidInput
  let ctx := spec.context.trimAscii.toString
  let baseDir ← resolveBaseDir baseDir?
  let root ← requireRootDir ctx (resolvePathAgainst baseDir spec.root)
  let mkClient (defaultCmd : String) (defaultArgs : Array String := #[]) : ClientConfig :=
    let command := match spec.command? with
      | some c => resolveCommandAgainst baseDir c
      | none => defaultCmd
    let args := match spec.args? with
      | some a => a
      | none => if spec.command?.isNone then defaultArgs else #[]
    { command, args, root
      env := spec.env
      initializationOptions := spec.initializationOptions
      configuration := spec.configuration
      timeoutMs := spec.timeoutMs
      closeTimeoutMs := spec.closeTimeoutMs?.getD 500 }
  let mkCommon (defaultCmd : String) (defaultArgs : Array String := #[]) : Config := {
    client := mkClient defaultCmd defaultArgs
    readinessTimeoutMs := spec.readinessTimeoutMs?.getD 60000
    provenance := spec.provenance }
  match spec.kind with
  | .rust =>
    let some document := spec.document?
      | throw (.invalidInput s!"Rosetta 'rust' profile '{ctx}' requires 'document'")
    rustProfile ctx { toConfig := mkCommon "rust-analyzer", document }
  | .coq =>
    let some document := spec.document?
      | throw (.invalidInput s!"Rosetta 'coq' profile '{ctx}' requires 'document'")
    coqProfile ctx { toConfig := mkCommon "coq-lsp", document }
  | .clangd =>
    let some document := spec.document?
      | throw (.invalidInput s!"Rosetta 'clangd' profile '{ctx}' requires 'document'")
    clangdProfile ctx {
      toConfig := mkCommon "clangd"
      document
      languageId := spec.languageId?.getD "cpp"
      compileCommandsDir? := spec.compileCommandsDir?
      backgroundIndex := spec.backgroundIndex
      preamble := spec.preamble }
  | .lean =>
    leanProfile ctx {
      toConfig := mkCommon "lean" #["--server"]
      document? := spec.document?
      preamble := spec.preamble }
  | .isabelle =>
    let executable ← match spec.command? with
      | some cmd => pure (System.FilePath.mk (resolveCommandAgainst baseDir cmd))
      | none =>
        match ← IO.getEnv "ISABELLE" with
        | some envExe =>
          if envExe.trimAscii.isEmpty then pure "isabelle" else pure (System.FilePath.mk envExe)
        | none => pure "isabelle"
    isabelleProfile ctx {
      executable, root
      logic := spec.logic
      sessionDirectories := spec.sessionDirectories
      imports := spec.imports
      termReferences := spec.termReferences
      noBuild := spec.noBuild
      env := spec.env
      timeoutMs := spec.timeoutMs
      closeTimeoutMs := spec.closeTimeoutMs?.getD 5000
      readinessTimeoutMs := spec.readinessTimeoutMs?.getD 30000
      provenance := spec.provenance }

/-- Lower an array of `ProfileSpec` values into `ContextProfile`s, rejecting duplicate contexts. -/
def loadProfiles (specs : Array ProfileSpec) (baseDir? : Option System.FilePath := none) :
    EIO ClientError (Array ContextProfile) := do
  let mut seen : Std.HashSet String := {}
  let mut out : Array ContextProfile := #[]
  for spec in specs do
    let ctx := spec.context.trimAscii.toString
    if seen.contains ctx then
      throw (.invalidInput s!"duplicate Rosetta profile context '{ctx}'")
    seen := seen.insert ctx
    out := out.push (← spec.toProfile baseDir?)
  return out

/-- Read and validate a JSON file of declarative Rosetta profile specs, resolving
relative paths against the config file's parent directory. -/
def loadProfilesFromFile (path : System.FilePath) : EIO ClientError (Array ContextProfile) := do
  let raw ← IO.FS.readFile path
  let json ← EIO.ofExcept <| (Json.parse raw).mapError fun err =>
    ClientError.invalidInput s!"invalid Rosetta profile JSON in '{path}': {err}"
  let specs ← EIO.ofExcept <| (parseProfileSpecs json).mapError ClientError.invalidInput
  let baseDir? := (← IO.FS.realPath path).parent
  loadProfiles specs baseDir?

end Rosetta.ProverProfiles
