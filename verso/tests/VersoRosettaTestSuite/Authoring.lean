/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import TestSupport

open Lean Rosetta Verso Verso.Doc Verso.Genre.Manual VersoRosetta
open TestSupport (check rejects)

namespace VersoRosettaTestSuite.Authoring

-- Verify downstream Verso extensions can build PendingRequest via pendingCodeRequest.
run_cmd do
  let source := r#"open Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual VersoRosetta

@[code_block]
def customForeign : CodeBlockExpanderOf CodeConfig
  | config, contents => do
    let request ← pendingCodeRequest config contents
    ``(Block.other (Block.lspCode $(Lean.quote request)) #[])

#docs (Genre.Manual) customDoc "Custom expander" :=
:::::::
```customForeign (context := "demo")
line one
  line two
```
:::::::

#guard (collect (fun _ => .error "virtual") customDoc.toPart).toOption.any fun requests =>
  requests.size == 1 && requests[0]!.context == "demo" && requests[0]!.kind == .code &&
    requests[0]!.text == "line one\n  line two\n"
"#
  let (_, messages) ← Lean.Elab.process source ((← Lean.getEnv).setMainModule `CustomExt) (← Lean.getOptions)
  for message in messages.toList do
    if message.severity == .error then Lean.logError message.data

-- Verify pendingReferenceRequest and pendingSourceExcerpt + Block.lspSource + collectExcerpts.
run_cmd do
  let source := r#"open Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual VersoRosetta Rosetta

@[role]
def customStrRef : RoleExpanderOf CodeConfig
  | config, contents => do
    let #[inline] := contents | Lean.throwError "expected one inline"
    let some code := Lean.Doc.CodeView.of inline | Lean.throwError "expected code"
    let req ← pendingReferenceRequest config code.getVersoCode code.content.raw
    ``(Inline.other (Inline.lspReference $(Lean.quote req)) #[])

@[directive]
def customSource : DirectiveExpanderOf CodeConfig
  | config, _ => do
    let ex ← pendingSourceExcerpt config.context (.definition "Nat.add" 2) config.key?
    let fileEx ← pendingSourceExcerpt config.context (.file "src/Lib.lean" (some ⟨⟨0, 0⟩, ⟨0, 4⟩⟩))
    let linesEx ← pendingSourceExcerpt config.context (.fileLines "src/Lib.lean" 1 3)
    ``(Block.concat #[
      Block.other (Block.lspSource $(Lean.quote ex)) #[],
      Block.blockquote #[Block.other (genre := Verso.Genre.Manual) (Block.lspSource $(Lean.quote fileEx)) #[]],
      Block.other (Block.lspSource $(Lean.quote linesEx)) #[]])

#docs (Genre.Manual) extDoc "Custom ref and source excerpt" :=
:::::::
See {customStrRef "r1" (context := "demo")}[`Nat.add`].

:::customSource "ex-add" (context := "demo")
:::
:::::::

#guard (collect (fun _ => .error "virtual") extDoc.toPart).toOption.any fun requests =>
  requests.size == 1 && requests[0]!.context == "demo" && requests[0]!.kind == .reference &&
    requests[0]!.text == "Nat.add" && requests[0]!.origins.size == 1

#guard (collectExcerpts extDoc.toPart).toOption.any fun excerpts =>
  excerpts.size == 3 &&
    excerpts[0]!.key == requestKey "demo" "ex-add" &&
    excerpts[0]!.target == .definition "Nat.add" 2 &&
    excerpts[1]!.context == "demo" &&
    excerpts[1]!.target == .file "src/Lib.lean" (some ⟨⟨0, 0⟩, ⟨0, 4⟩⟩) &&
    excerpts[2]!.context == "demo" &&
    excerpts[2]!.target == .fileLines "src/Lib.lean" 1 3
"#
  let (_, messages) ← Lean.Elab.process source ((← Lean.getEnv).setMainModule `CustomRefExt) (← Lean.getOptions)
  for message in messages.toList do
    if message.severity == .error then Lean.logError message.data
  -- Verify quoted string literal offset adjustment (+1 past opening quote) and bad input rejections.
  let quoteSource := r#"open Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual VersoRosetta Rosetta

@[role_expander quotedRef]
def quotedRef : RoleExpander
  | args, _ => do
    let #[.anon (.str s)] := args | Lean.throwError "expected one string argument"
    let req ← pendingReferenceRequest { key? := some "q", context := "demo" } s.getString s.raw
    return #[← ``(Inline.other (Inline.lspReference $(Lean.quote req)) #[])]

#docs (Genre.Manual) qDoc "Quoted ref" :=
:::::::
{quotedRef "Nat.add"}[x]
:::::::

#guard (collect (fun _ => .error "virtual") qDoc.toPart).toOption.any fun requests =>
  requests.size == 1 && requests[0]!.origins[0]?.any (·.character == 12)
"#
  let (_, qMsgs) ← Lean.Elab.process quoteSource ((← Lean.getEnv).setMainModule `QuotedRefExt) (← Lean.getOptions)
  for message in qMsgs.toList do
    if message.severity == .error then Lean.logError message.data
  -- Verify escaped string literal whose raw source does not match decoded text is rejected.
  let escapedSource := r#"open Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual VersoRosetta Rosetta
@[role_expander escapedRef]
def escapedRef : RoleExpander
  | args, _ => do
    let #[.anon (.str s)] := args | Lean.throwError "expected one string argument"
    let req ← pendingReferenceRequest { key? := some "e", context := "demo" } s.getString s.raw
    return #[← ``(Inline.other (Inline.lspReference $(Lean.quote req)) #[])]
#docs (Genre.Manual) escDoc "Escaped ref" :=
:::::::
{escapedRef "Nat.\x61dd"}[x]
:::::::
"#
  let (_, escMsgs) ← Lean.Elab.process escapedSource ((← Lean.getEnv).setMainModule `EscRefExt) (← Lean.getOptions)
  unless ← escMsgs.toList.anyM (fun m => do return m.severity == .error && (← m.data.toString).contains "must match its authored source exactly") do
    Lean.logError "pendingReferenceRequest did not reject escaped string literal"
  let badExcerptSource := r#"open Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual VersoRosetta Rosetta
@[directive]
def badSource : DirectiveExpanderOf Unit
  | (), _ => do
    let ex ← pendingSourceExcerpt "demo" (.file "../secret.lean" none)
    ``(Block.other (Block.lspSource $(Lean.quote ex)) #[])
#docs (Genre.Manual) badDoc "Bad" :=
:::::::
:::badSource
:::
:::::::
"#
  let (_, badMsgs) ← Lean.Elab.process badExcerptSource ((← Lean.getEnv).setMainModule `BadExExt) (← Lean.getOptions)
  unless ← badMsgs.toList.anyM (fun m => do return m.severity == .error && (← m.data.toString).contains "must not contain empty, '.', or '..'") do
    Lean.logError "pendingSourceExcerpt did not reject escaping path at elaboration time"

run_cmd do
  let source := r#"open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) mixedEndings "Mixed line endings" :=
:::::::
```lspCode "mixed" (context := "demo")
"# ++ "alpha\r😀beta\n" ++ r#"```

A named reference {lspRef "after" (context := "demo")}[`alpha`].
:::::::
"#
  let virtual := source ++ r#"
#guard (collect (fun _ => .error "unexpected source module") mixedEndings.toPart).toOption.any fun requests =>
  if let #[body, reference] := requests then
    let first := body.origins[0]!.line
    body.text == "alpha\r😀beta\n" &&
      body.origins.map (·.line) == #[first, first + 1, first + 2] &&
      reference.origins.map (·.line) == #[first + 4] &&
      (body.origins ++ reference.origins).all (·.uri == "authored:///<input>")
  else false
"#
  let env ← Lean.getEnv
  let options ← Lean.getOptions
  for fileName in #[none, some "untitled:Untitled-1",
      some "vscode-notebook-cell:/workspace/Book.ipynb#cell"] do
    let (_, messages) ← Lean.Elab.process virtual env options fileName
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data
  for (env, expected) in #[(env, "does not match Lean module"),
      (env.setMainModule .anonymous, "requires a named Lean module"),
      ((env.setMainModule `RosettaWorkflow).setModulePackage (some "   "), "invalid authored package id")] do
    let (_, messages) ← Lean.Elab.process source env options (some "examples/RosettaWorkflow.lean")
    unless ← messages.toList.anyM (fun message => do return (← message.data.toString).contains expected) do
      Lean.logError m!"missing authored file error: {expected}"
  let physical := source ++ r#"
#guard (collect (fun mod =>
  if mod == `RosettaWorkflow then .ok "file:///workspace/RosettaWorkflow.lean"
  else .error "unexpected source module") mixedEndings.toPart).toOption.any fun requests =>
    requests[0]?.any (·.origins[0]?.any (·.uri == "file:///workspace/RosettaWorkflow.lean"))
"#
  let fileUri := System.Uri.pathToUri (← IO.FS.realPath "examples/RosettaWorkflow.lean")
  let shortUri := "file:" ++ (fileUri.drop "file://".length).toString
  for fileName in #[shortUri, fileUri] do
    let (_, messages) ← Lean.Elab.process physical (env.setMainModule `RosettaWorkflow)
      options (some fileName)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data

run_cmd do
  let source := r#"open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) keylessFirst "Keyless snippets" :=
:::::::
```lspCode (context := "stable")
step
```
{lspRef (context := "stable")}[`step`]
:::::::

#docs (Genre.Manual) keylessSecond "Additional snippets" :=
:::::::
```lspCode (context := "stable")
step
```
{lspRef (context := "stable")}[step]
{lspRef "auto" (context := "stable")}[`step`]
:::::::

run_cmd do
  let resolveSource : SourceResolver := fun _ => .ok "file:///Stable.lean"
  let first ← IO.ofExcept (collect resolveSource keylessFirst.toPart)
  let second ← IO.ofExcept (collect resolveSource keylessSecond.toPart)
  Lean.logInfo (Lean.toJson ((first ++ second).map (·.key))).compress
"#
  let env := (← Lean.getEnv).setMainModule `Stable
  let options ← Lean.getOptions
  let mut previous? := none
  for (fileName, prose) in #[("/checkout-a/Stable.lean", ""), ("/checkout-b/Stable.lean", "New prose.\n\n")] do
    let content := source.replace ":::::::\n```" (":::::::\n" ++ prose ++ "```")
    let (_, messages) ← Lean.Elab.process content env options (some fileName)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data
    let mut keys := #[]
    for message in messages.toList do
      if message.severity == .information then
        if let .ok (observed : Array String) := Lean.Json.parse (← message.data.toString) >>= Lean.fromJson? then
          keys := observed
    unless keys.size == 5 && keys.toList.Nodup && keys[4]? == some (requestKey "stable" "auto") do
      Lean.throwError m!"expected four distinct automatic keys and one explicit key, got {Lean.toJson keys}"
    for (key, occurrence) in (keys.extract 0 4).zip #[0, 0, 1, 1] do
      let .ok (.arr #[.str "stable", .str "auto", .str tag]) := Lean.Json.parse key
        | Lean.throwError "expected a compact three-element automatic key"
      let [digest, index] := tag.splitOn "-"
        | Lean.throwError m!"expected <digest>-<index> automatic key tag, got {tag}"
      let isHex := fun (c : Char) => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')
      unless digest.length == 16 && digest.all isHex && index == toString occurrence do
        Lean.throwError m!"unexpected automatic key digest or occurrence: {tag}"
      unless !key.contains "step" do
        Lean.throwError m!"automatic key embedded raw snippet text: {key}"
    let digestOf (key : String) :=
      match Lean.Json.parse key with
      | .ok (.arr #[_, _, .str tag]) => (tag.splitOn "-")[0]?.getD ""
      | _ => ""
    unless digestOf keys[0]! == digestOf keys[2]! && digestOf keys[1]! == digestOf keys[3]! &&
        digestOf keys[0]! != digestOf keys[1]! do
      Lean.throwError m!"unexpected automatic key digests: {Lean.toJson keys}"
    if let some previous := previous? then
      unless keys == previous do Lean.throwError "prose or checkout relocation changed automatic keys"
    previous? := some keys
  let virtualSource := r#"open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) virtualDoc "Virtual keyless" :=
:::::::
{lspRef (context := "stable")}[`step`]
:::::::

run_cmd do
  let requests ← IO.ofExcept (collect (fun _ => .error "virtual source resolved a module") virtualDoc.toPart)
  Lean.logInfo (Lean.toJson (requests.map (·.key))).compress
"#
  let mut virtualKeys := #[]
  for (mod, fileName) in #[(`First, "untitled:First"), (`Second, "untitled:Second")] do
    let (_, messages) ← Lean.Elab.process virtualSource (env.setMainModule mod) options (some fileName)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data
    let mut observed := #[]
    for message in messages.toList do
      if message.severity == .information then
        if let .ok (ks : Array String) := Lean.Json.parse (← message.data.toString) >>= Lean.fromJson? then
          observed := ks
    unless observed.size == 1 do
      Lean.throwError m!"expected one virtual automatic key for {mod}, got {Lean.toJson observed}"
    virtualKeys := virtualKeys.push observed[0]!
  unless virtualKeys.size == 2 && virtualKeys[0]! != virtualKeys[1]! do
    Lean.throwError m!"named virtual modules collided on automatic key: {Lean.toJson virtualKeys}"
  for fileName in #["vscode-notebook-cell:/checkout-a/Book.ipynb#cell1",
      "vscode-notebook-cell:/checkout-b/Book.ipynb#cell2"] do
    let (_, messages) ← Lean.Elab.process virtualSource (env.setMainModule `_stdin) options (some fileName)
    unless ← messages.toList.anyM (fun message => do
        return message.severity == .error &&
          (← message.data.toString).contains "keyless Rosetta requests require a named Lean module") do
      Lean.throwError m!"unnamed virtual buffer {fileName} should require an explicit key"
  let keyedNotebook := virtualSource.replace "{lspRef (context := \"stable\")}" "{lspRef \"cell\" (context := \"stable\")}"
  let mut keyed := #[]
  for fileName in #["vscode-notebook-cell:/checkout-a/Book.ipynb#cell",
      "vscode-notebook-cell:/checkout-b/Book.ipynb#cell"] do
    let (_, messages) ← Lean.Elab.process keyedNotebook (env.setMainModule `_stdin) options (some fileName)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data
    let mut observed := #[]
    for message in messages.toList do
      if message.severity == .information then
        if let .ok (ks : Array String) := Lean.Json.parse (← message.data.toString) >>= Lean.fromJson? then
          observed := ks
    unless observed.size == 1 do
      Lean.throwError m!"expected one keyed notebook request for {fileName}, got {Lean.toJson observed}"
    keyed := keyed.push observed[0]!
  unless keyed == #[requestKey "stable" "cell", requestKey "stable" "cell"] do
    Lean.throwError m!"explicitly keyed virtual notebook changed across checkouts: {Lean.toJson keyed}"

run_cmd do
  let env ← Lean.getEnv
  let options ← Lean.getOptions
  for (body, expected) in #[
      ("", "lspRef requires exactly one"),
      ("`first` and `second`", "lspRef requires exactly one"),
      ("`first\nsecond`", "lspRef requires a nonempty single-line"),
      ("step\n", "lspRef requires a nonempty single-line"),
      ("`  `", "lspRef requires a nonempty single-line"),
      ("**bold**", "lspRef expects inline code or plain text"),
      ("escaped\\]text", "lspRef text must match its authored source exactly")] do
    let source := "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta\n" ++
      "#docs (Genre.Manual) badReference \"Invalid reference\" :=\n:::::::\n" ++
      "{lspRef (context := \"demo\")}[" ++ body ++ "]\n:::::::\n"
    let (_, messages) ← Lean.Elab.process source env options
    unless ← messages.toList.anyM (fun message => do
        return message.severity == .error && (← message.data.toString).contains expected) do
      Lean.throwError m!"expected {expected} for {repr body}"


-- Generate a large block so this test exercises compilation without a long fixture file.
run_cmd do
  let source := r#"open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) largeBlock "Large code block" :=
:::::::
```lspCode "large" (context := "demo")
"# ++ String.join (List.replicate 640 "foreign code\n") ++ r#"```
:::::::

#guard (collect (fun _ => .error "unexpected source module") largeBlock.toPart).toOption.any fun requests =>
  if let #[body] := requests then
    let origin := fun line => ({ uri := "authored:///<input>", line, character := 0 } : Rosetta.LineOrigin)
    body.origins.size == 641 &&
      body.origins[0]? == some (origin 5) &&
      body.origins[320]? == some (origin 325) &&
      body.origins[639]? == some (origin 644) &&
      body.origins[640]? == some (origin 645)
  else false
"#
  let options ← Lean.getOptions
  unless Lean.maxRecDepth.get options == 512 do
    Lean.throwError "expected the default maxRecDepth of 512"
  let (_, messages) ← Lean.Elab.process source (← Lean.getEnv) options
  if messages.hasErrors then
    for message in messages.toList do Lean.logError message.data

-- Verify compiling a file with `\r\r\n` matches resolveModuleSources without double-normalizing CRLF.
run_cmd do
  IO.FS.withTempDir fun temporary => do
    let dir ← IO.FS.realPath temporary
    let path := dir / "CrCrLf.lean"
    let src := "-- comment\r\r\nopen Verso Verso.Doc Verso.Genre.Manual VersoRosetta\n\n" ++
      "#docs (Genre.Manual) crDoc \"CRCRLF\" :=\n:::::::\n```lspCode \"cr\" (context := \"demo\")\nbody\n```\n:::::::\n\n" ++
      "run_cmd do\n" ++
      s!"  let dir ← IO.FS.realPath {repr dir.toString}\n" ++
      "  let resolve ← IO.ofExcept (← (resolveModuleSources #[dir] crDoc.toPart).run)\n" ++
      "  let #[req] ← IO.ofExcept (collect resolve crDoc.toPart) | Lean.throwError \"expected one request\"\n" ++
      "  unless req.text == \"body\\n\" do Lean.throwError \"unexpected text\"\n" ++
      "  IO.FS.writeFile (dir / \"CrCrLf.lean\") \"-- edited\\n\"\n" ++
      "  match ← (resolveModuleSources #[dir] crDoc.toPart).run with\n" ++
      "  | .error msg => unless msg.startsWith \"authored source file\" do Lean.throwError msg\n" ++
      "  | .ok _ => Lean.throwError \"expected stale-source rejection after edit\"\n"
    IO.FS.writeFile path src
    let (_, messages) ← Lean.Elab.process src ((← Lean.getEnv).setMainModule `CrCrLf) (← Lean.getOptions) (some path.toString)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data


def validationChecks (basePart : Part Verso.Genre.Manual) : IO Unit := IO.FS.withTempDir fun temporary => do
  let root ← IO.FS.realPath temporary
  let emptyBundle : Bundle := { requests := #[], contexts := #[] }
  let pending : PendingRequest := {
    key := "fixture", context := "demo", kind := .code, text := "code"
    source? := some { module := `Nested.Book, contentHash := sourceContentHash "code" }
    lineStarts := "0:0" }
  let part (request : PendingRequest) := { basePart with
    content := #[.other (VersoRosetta.Block.lspCode request) #[]] }
  let checkRejected (resolveSource : SourceResolver) (request : PendingRequest)
      (messageStart : String) : IO Unit := do
    let fixture := part request
    check (rejects messageStart (collect resolveSource fixture)) s!"collect should reject {messageStart}"
    check (rejects messageStart (enrich resolveSource emptyBundle fixture)) s!"enrich should reject {messageStart}"

  let fixture := part pending
  let checkDirs (dirs : Array System.FilePath) (message : String) : IO Unit := do
    let result ← (resolveModuleSources dirs fixture).run
    check (rejects message result) s!"source resolution should reject {message}"
  checkDirs #["relative"] "authored source directory must be absolute"
  checkDirs #[root / "bad\x00dir"] "authored source directory contains NUL"
  for dir in #["C:relative", "z:"] do
    checkDirs #[dir] "authored source directory must not be drive-relative"

  let first := root / "first"
  let second := root / "second"
  let path := first / "Nested/Book.lean"
  IO.FS.createDirAll (first / "Nested")
  IO.FS.createDirAll (second / "Nested")
  IO.FS.writeFile path "code"
  checkDirs #[second] "missing authored source"
  let resolveSource ← IO.ofExcept (← (resolveModuleSources #[first, second] fixture).run)
  let requests ← IO.ofExcept <| collect resolveSource fixture
  check (requests[0]?.any (·.origins[0]?.any (·.uri == System.Uri.pathToUri path)))
    "Lean module did not resolve to its canonical nested path"
  check (rejects "missing authored source" (resolveSource `Nested.Missing)) "resolved an unknown module"
  let repeated ← IO.ofExcept (← (resolveModuleSources #[first, first / "."] fixture).run)
  check ((← IO.ofExcept <| collect repeated fixture) == requests)
    "equivalent source directories should resolve to a single file"
  IO.FS.writeFile (second / "Nested/Book.lean") "code"
  checkDirs #[first, second] "ambiguous authored source"
  IO.FS.removeFile (second / "Nested/Book.lean")
  let linked ← IO.Process.output { cmd := "ln", args := #["-s", path.toString, (second / "Nested/Book.lean").toString] }
  check (linked.exitCode == 0) linked.stderr
  checkDirs #[second] "authored source for Nested.Book escapes source directory"

  -- Stale-source verification via AuthoredSource.contentHash in resolveModuleSources.
  for staleContent in #["", "code extra", "other", "prose edit\ncode", "code\n"] do
    IO.FS.writeFile path staleContent
    checkDirs #[first] "authored source file"
  -- CRLF and LF normalize identically, matching Lean's FileMap; bare CR remains distinct.
  check (sourceContentHash "line1\r\nline2\r\n" == sourceContentHash "line1\nline2\n")
    "sourceContentHash should normalize CRLF to LF"
  check (sourceContentHash "line1\rline2\n" != sourceContentHash "line1\nline2\n")
    "sourceContentHash should preserve bare CR"
  IO.FS.writeFile path "code\r\n"
  let crlfPart := part { pending with
    text := "code\n", lineStarts := "0:0;1:0"
    source? := some { module := `Nested.Book, contentHash := sourceContentHash "code\n" } }
  check (← (resolveModuleSources #[first] crlfPart).run).isOk
    "resolveModuleSources should accept CRLF disk files matching LF compiled hash"
  IO.FS.writeFile path "code"
  let conflictingPart := { basePart with content := #[
    .other (VersoRosetta.Block.lspCode pending) #[],
    .other (VersoRosetta.Block.lspCode { pending with
      key := "fixture2"
      source? := some { module := `Nested.Book, contentHash := sourceContentHash "different" } }) #[]] }
  check (rejects "conflicting authored source hash" (← (resolveModuleSources #[first] conflictingPart).run))
    "resolveModuleSources should reject conflicting content hashes for one module"
  for badHash in #["", "0123", "0123456789ABCDEF", "0123456789abcdeg", "0123456789abcdef0"] do
    let badPending := { pending with source? := some { module := `Nested.Book, contentHash := badHash } }
    checkRejected resolveSource badPending "invalid authored source hash"
    check (rejects "invalid authored source hash" (← (resolveModuleSources #[first] (part badPending)).run))
      s!"resolveModuleSources should reject invalid hash {repr badHash}"

  for mod in #[.anonymous, .num `Nested 1] ++
      (#["", ".", "..", "with/slash", "with\\slash", "has:colon", "nul\x00byte"].map Name.mkSimple) do
    checkRejected resolveSource { pending with
      source? := some { module := mod, contentHash := sourceContentHash "code" } } "invalid authored source module"
  for name in #["«Book»", "#Book", "Book.v1"] do
    let mod := Name.str `Nested name
    let expectedHash := sourceContentHash "code"
    let unusual := { pending with source? := some { module := mod, contentHash := expectedHash } }
    let json := toJson unusual
    let sourceJson ← IO.ofExcept <| json.getObjVal? "source"
    check ((← IO.ofExcept <| sourceJson.getObjValAs? (Array String) "module") == #["Nested", name])
      "authored source JSON should store raw string components"
    check ((← IO.ofExcept <| sourceJson.getObjValAs? String "contentHash") == expectedHash)
      "authored source JSON should store contentHash"
    let decoded : PendingRequest ← IO.ofExcept <| fromJson? json
    check (decoded.source? == some { module := mod, contentHash := expectedHash })
      "authored source JSON changed module or contentHash"
    let path := Lean.modToFilePath first mod "lean"
    IO.FS.writeFile path "code"
    let fixture := part unusual
    let resolver ← IO.ofExcept (← (resolveModuleSources #[first] fixture).run)
    let requests ← IO.ofExcept <| collect resolver fixture
    check (requests[0]?.any (·.origins[0]?.any (·.uri == System.Uri.pathToUri path)))
      "module with an unusual name did not resolve to its exact filename"
  for uri in #["", "authored://bad\x00uri", "file:C:relative", "FILE:relative",
      "file:///tmp/escaped%00nul", "file:///tmp/raw\x00nul", "file://elsewhere/tmp/Book.lean",
      "file:///tmp/raw space", "file:///tmp/raw\ttab", "file:///tmp/raw\nnewline",
      "file:///tmp/raw\x01control", "file:///tmp/raw\x7fdel"] do
    checkRejected (fun _ => .ok uri) pending "invalid authored source URI"
  let escaped := "file:///tmp/encoded%20space"
  let requests ← IO.ofExcept <| collect (fun _ => .ok escaped) fixture
  check (requests[0]?.any (·.origins[0]?.any (·.uri == escaped)))
    "an encoded space should be accepted in a file URI"
  for starts in #["", "0", "0:", ":0", "-1:0", "0:+1", "x:1", "0:0:1", "0: 0", "1_0:2", "0:1_0"] do
    checkRejected resolveSource { pending with lineStarts := starts } "invalid authored line start"
  for starts in #["0:0;1:2", "0:0;"] do
    checkRejected resolveSource { pending with lineStarts := starts } "invalid authored line count"
  checkRejected resolveSource { pending with text := "one\rtwo", lineStarts := "0:0" } "invalid authored line count"
  for starts in #["42:0;1:0", "5:0;5:0"] do
    checkRejected resolveSource { pending with text := "one\rtwo", lineStarts := starts }
      "authored line starts must be strictly increasing"


end VersoRosettaTestSuite.Authoring
