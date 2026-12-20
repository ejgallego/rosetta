/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import RosettaProverProfiles
import RosettaWorkflow
import WorkflowSupport
import TestSupport

open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace VersoRosettaTests

#docs (Genre.Manual) document "Inert foreign-language requests" :=
:::::::
```lspCode "body" (context := "demo")
foreign code
```

A named reference {lspRef "reference" (context := "demo")}[`foreign`] shares its context.
:::::::

#guard (collect (fun _ => .ok "file:///workspace/VersoRosettaTests.lean") document.toPart).toOption.any fun requests =>
  requests.size == 2 && requests[0]!.kind == .code && requests[1]!.kind == .reference &&
    requests.all (·.context == "demo") && requests[0]!.text == "foreign code\n" &&
    requests[1]!.text == "foreign"

#guard requestKey "a:b" "c" != requestKey "a" "b:c"

private unsafe def withTestSideEffectImpl {α : Type} (act : BaseIO Unit) (result : α) : α :=
  unsafeBaseIO do
    act
    return result

@[implemented_by withTestSideEffectImpl]
private def withTestSideEffect {α : Type} (_act : BaseIO Unit) (result : α) : α := result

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
    ``(Block.concat #[
      Block.other (Block.lspSource $(Lean.quote ex)) #[],
      Block.blockquote #[Block.other (genre := Verso.Genre.Manual) (Block.lspSource $(Lean.quote fileEx)) #[]]])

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
  excerpts.size == 2 &&
    excerpts[0]!.key == requestKey "demo" "ex-add" &&
    excerpts[0]!.target == .definition "Nat.add" 2 &&
    excerpts[1]!.context == "demo" &&
    excerpts[1]!.target == .file "src/Lib.lean" (some ⟨⟨0, 0⟩, ⟨0, 4⟩⟩)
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

-- Editor projection primitive: PendingRequest.toRequest + projectSnapshotToEditor.
run_cmd do
  let env ← Lean.getEnv
  let opts ← Lean.getOptions
  let elabWithInfo (input : String) (fileName : String := "<input>") :
      IO (Lean.MessageLog × Lean.Elab.InfoState × Lean.Environment) := do
    let inputCtx := Lean.Parser.mkInputContext input fileName
    let cmdState := { Lean.Elab.Command.mkState env {} opts with
      infoState := { enabled := true } }
    let finalState ← Lean.Elab.IO.processCommands inputCtx {} cmdState
    return (finalState.commandState.messages, finalState.commandState.infoState, finalState.commandState.env)
  let rec collectHovers (infoState : Lean.Elab.InfoState) :
      Lean.Elab.InfoTree → Array (Lean.Syntax × String) → Array (Lean.Syntax × String)
    | .context _ tree, acc => collectHovers infoState tree acc
    | .node info children, acc =>
      let acc := match info with
        | .ofCustomInfo ⟨stx, data⟩ =>
          match data.get? Verso.Hover.CustomHover with
          | some h => acc.push (stx, h.markedString)
          | none => acc
        | _ => acc
      children.foldl (init := acc) fun acc child => collectHovers infoState child acc
    | .hole id, acc =>
      match infoState.assignment.find? id with
      | some t => collectHovers infoState t acc
      | none =>
        match infoState.lazyAssignment.find? id with
        | some t => collectHovers infoState t.get acc
        | none => acc
  let customHoversAt (infoState : Lean.Elab.InfoState) (pos : String.Pos.Raw) : Array (Lean.Syntax × String) :=
    let all := infoState.trees.foldl (init := #[]) fun acc t => collectHovers infoState t acc
    all.filter fun (stx, _) =>
      match stx.getPos? true, stx.getTailPos? true with
      | some start, some stop => start ≤ pos && pos < stop
      | _, _ => false
  -- Custom Verso code block expander exercising pendingCodeRequest -> toRequest -> projectSnapshotToEditor.
  let editorFixture := String.intercalate "\n" [
    "open Lean Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual VersoRosetta Rosetta",
    "",
    "@[code_block]",
    "def projectedCode : CodeBlockExpanderOf CodeConfig",
    "  | config, contents => do",
    "    let pending ← pendingCodeRequest config contents",
    "    let req ← IO.ofExcept <| pending.toRequest (fun _ => .ok \"authored:///<editor>\")",
    "    let snap : RequestSnapshot := {",
    "      key := req.key, context := req.context, kind := req.kind, text := req.text",
    "      languageId := \"mock\", tokens := .ok #[",
    "        { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := \"keyword\", modifiers := #[\"declaration\", \"unknownMod\"] },",
    "        { range := ⟨⟨1, 0⟩, ⟨1, 2⟩⟩, tokenType := \"unknownCustomType\", modifiers := #[] },",
    "        { range := ⟨⟨1, 2⟩, ⟨1, 6⟩⟩, tokenType := \"function\", modifiers := #[\"definition\", \"readonly\"] }]",
    "      diagnostics := #[",
    "        { range := ⟨⟨1, 2⟩, ⟨1, 6⟩⟩, severity? := some .error",
    "          message := \"boom in /home/alice/secret/Book.thy:7:2\"",
    "          relatedInformation? := some #[{",
    "            location := { uri := \"file:///home/alice/secret/Helper.thy\", range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩ }",
    "            message := \"from /home/alice/secret/Helper.thy\" }] },",
    "        { range := ⟨⟨0, 1⟩, ⟨1, 3⟩⟩, severity? := some .warning, message := \"multiline warn\" },",
    "        { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, fullRange? := some ⟨⟨0, 0⟩, ⟨1, 6⟩⟩,",
    "          severity? := some .error, message := \"fullrange err\" },",
    "        { range := ⟨⟨0, 5⟩, ⟨1, 0⟩⟩, severity? := some .warning, message := \"newline diag\" },",
    "        { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, severity? := some .hint, message := \"hint msg\" }]",
    "      queries := #[",
    "        { range := ⟨⟨1, 2⟩, ⟨1, 6⟩⟩",
    "          hover := .ok (some ⟨\"markdown\", \"see `/home/alice/secret/Lib.thy`, [click](https://evil.example), and /home[/alice](https://docs.example)/Book.lean:12\"⟩)",
    "          definitions := .ok #[], localTargets := #[] },",
    "        { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩",
    "          hover := .ok (some ⟨\"plaintext\", \"val alpha\\n```fence```\\n\"⟩)",
    "          definitions := .ok #[], localTargets := #[] }] }",
    "    projectSnapshotToEditor req snap (← getRef)",
    "    ``(Block.other (Block.lspCode $(quote pending)) #[])",
    "",
    "#docs (Genre.Manual) projectedDoc \"Editor projection\" :=",
    ":::::::",
    "  ```projectedCode \"body\" (context := \"demo\")",
    "  alpha",
    "    βeta",
    "  ```",
    ":::::::",
    "",
    "-- 😀 emoji line + stale-snapshot + invalid-origins fallback check",
    "run_cmd do",
    "  let fileMap ← Lean.getFileMap",
    "  let srcIndex := EditorSourceIndex.ofString fileMap.source",
    "  let emojiReq : Request := {",
    "    key := \"emoji\", context := \"demo\", kind := .reference, text := \"emoji\"",
    "    origins := #[⟨\"authored:///<editor>\", 42, 6⟩] }",
    "  let emojiSnap : RequestSnapshot := {",
    "    key := \"emoji\", context := \"demo\", kind := .reference, text := \"emoji\"",
    "    languageId := \"mock\", tokens := .ok #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := \"variable\", modifiers := #[\"readonly\"] }]",
    "    diagnostics := #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, severity? := some .warning, message := \"emoji warn\" }]",
    "    queries := #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, hover := .ok (some ⟨\"plaintext\", \"emoji : T\"⟩), definitions := .ok #[], localTargets := #[] }] }",
    "  projectSnapshotToEditor emojiReq emojiSnap (← Lean.getRef) (some srcIndex)",
    "  -- Stale snapshot (mismatched text for same key/context) must emit neither diagnostics, hovers, nor semantic tokens.",
    "  let staleSnap : RequestSnapshot := {",
    "    emojiSnap with",
    "    text := \"prior\"",
    "    tokens := .ok #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := \"macro\", modifiers := #[] }]",
    "    diagnostics := #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, severity? := some .error, message := \"STALE MUST NOT APPEAR\" }]",
    "    queries := #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, hover := .ok (some ⟨\"plaintext\", \"STALE HOVER\"⟩), definitions := .ok #[], localTargets := #[] }] }",
    "  projectSnapshotToEditor emojiReq staleSnap (← Lean.getRef) (some srcIndex)",
    "  let badOriginsReq : Request := { emojiReq with origins := #[] }",
    "  let fallbackSnap : RequestSnapshot := {",
    "    emojiSnap with diagnostics := #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, severity? := some .warning, message := \"fallback warn\" }] }",
    "  projectSnapshotToEditor badOriginsReq fallbackSnap (← Lean.getRef) (some srcIndex)",
    ""]
  let (msgs, infoState, editorEnv) ← elabWithInfo editorFixture
  let msgList ← msgs.toList.mapM fun m => do
    return (m.severity, m.pos, m.endPos, ← m.data.toString)
  let hasMsg (sev : Lean.MessageSeverity) (line col endLine endCol : Nat) (needle : String) : Bool :=
    msgList.any fun (s, p, ep?, txt) =>
      s == sev && p == ⟨line, col⟩ && ep? == some ⟨endLine, endCol⟩ && txt.contains needle
  -- Line 37 (0-based) = 1-based line 38: "  alpha" (cols 2..7).
  -- Line 38 (0-based) = 1-based line 39: "    βeta" (cols 4..8).
  unless hasMsg .error 39 4 39 8 "[rosetta:demo] boom in Book.thy:7:2" &&
      hasMsg .error 39 4 39 8 "Note: from Helper.thy" do
    Lean.throwError m!"missing or misplaced sanitized error diagnostic; got: {repr msgList}"
  unless hasMsg .warning 38 3 39 5 "[rosetta:demo] multiline warn" do
    Lean.throwError m!"missing or misplaced multiline warning; got: {repr msgList}"
  unless hasMsg .error 38 2 39 8 "[rosetta:demo] fullrange err" do
    Lean.throwError m!"Editor projection did not prefer fullRange? for multiline error; got: {repr msgList}"
  unless hasMsg .warning 38 7 39 2 "[rosetta:demo] newline diag" do
    Lean.throwError m!"missing or misplaced newline-only diagnostic; got: {repr msgList}"
  unless hasMsg .information 38 2 38 7 "[rosetta:demo] hint msg" do
    Lean.throwError m!"missing or misplaced hint diagnostic; got: {repr msgList}"
  -- Line 42 (0-based) = 1-based line 43: "-- 😀 emoji line ..."
  -- "-- 😀 " is 6 UTF-16 code units (5 Unicode chars), so "emoji" is Unicode cols 5..10.
  unless hasMsg .warning 43 5 43 10 "[rosetta:demo] emoji warn" do
    Lean.throwError m!"missing or misplaced emoji-line warning; got: {repr msgList}"
  unless msgList.any (fun (s, _, _, txt) => s == .warning && txt.contains "[rosetta:demo] fallback warn") do
    Lean.throwError m!"missing invalid-origins fallback warning; got: {repr msgList}"
  unless msgList.all (fun (_, _, _, txt) => !txt.contains "/home/alice/" && !txt.contains "STALE MUST NOT APPEAR") do
    Lean.throwError m!"unsanitized host path or stale diagnostic leaked into editor message: {repr msgList}"
  let fileIndex := Rosetta.SourceIndex.ofString editorFixture
  let some (betaStart, betaStop) := fileIndex.byteRange? ⟨⟨38, 4⟩, ⟨38, 8⟩⟩
    | Lean.throwError "could not locate βeta byte range"
  let betaHovers := customHoversAt infoState ⟨betaStart⟩
  unless betaHovers.any (fun (stx, md) =>
      stx.getPos? true == some ⟨betaStart⟩ && stx.getTailPos? true == some ⟨betaStop⟩ &&
      md.contains "Lib.thy" && md.contains "Book.lean:12" &&
      !md.contains "/home/alice/" && !md.contains "/home" &&
      !md.contains "evil.example" && !md.contains "docs.example") do
    Lean.throwError m!"missing or unsanitized βeta CustomHover: {repr (betaHovers.map (·.2))}"
  let some (alphaStart, alphaStop) := fileIndex.byteRange? ⟨⟨37, 2⟩, ⟨37, 7⟩⟩
    | Lean.throwError "could not locate alpha byte range"
  let alphaHovers := customHoversAt infoState ⟨alphaStart⟩
  unless alphaHovers.any (fun (stx, md) =>
      stx.getPos? true == some ⟨alphaStart⟩ && stx.getTailPos? true == some ⟨alphaStop⟩ &&
      md.startsWith "````text\n" && md.contains "val alpha") do
    Lean.throwError m!"missing or improperly fenced alpha plaintext CustomHover: {repr (alphaHovers.map (·.2))}"
  let some (emojiStart, emojiStop) := fileIndex.byteRange? ⟨⟨42, 6⟩, ⟨42, 11⟩⟩
    | Lean.throwError "could not locate emoji byte range"
  let emojiHovers := customHoversAt infoState ⟨emojiStart⟩
  unless emojiHovers.any (fun (stx, md) =>
      stx.getPos? true == some ⟨emojiStart⟩ && stx.getTailPos? true == some ⟨emojiStop⟩ &&
      md.contains "emoji : T") && emojiHovers.all (fun (_, md) => !md.contains "STALE HOVER") do
    Lean.throwError m!"missing or stale emoji-line CustomHover: {repr (emojiHovers.map (·.2))}"
  -- Projected semantic tokens: exact byte ranges, modifier filtering, unknown type skip,
  -- no stale tokens, and Verso.Doc.addSemanticTokens merge splitting markupCodeBlock cleanly.
  let editorToks := VersoRosetta.Internal.editorSemanticTokens editorEnv
  let declMod : Lean.Lsp.SemanticTokenModifiers := {.declaration}
  let defReadonlyMod : Lean.Lsp.SemanticTokenModifiers := ({.definition} : Lean.Lsp.SemanticTokenModifiers) ∪ {.readonly}
  let readonlyMod : Lean.Lsp.SemanticTokenModifiers := {.readonly}
  let hasEditorTok (startByte stopByte : Nat) (ty : Lean.Lsp.SemanticTokenType)
      (mods : Lean.Lsp.SemanticTokenModifiers) : Bool :=
    editorToks.any fun t =>
      t.range.start == ⟨startByte⟩ && t.range.stop == ⟨stopByte⟩ &&
      t.type == ty && t.modifiers.toBits == mods.toBits
  unless editorToks.size == 3 &&
      hasEditorTok alphaStart alphaStop .keyword declMod &&
      hasEditorTok betaStart betaStop .function defReadonlyMod &&
      hasEditorTok emojiStart emojiStop .variable readonlyMod &&
      editorToks.all (fun t => t.type != .macro) do
    Lean.throwError m!"unexpected projected editor semantic tokens (size {editorToks.size})"
  let editorFileMap := Lean.FileMap.ofString editorFixture
  let codeBlockTy := Lean.Lsp.SemanticTokenType.markupCodeBlock.toNat
  -- Seed a response with Verso markupCodeBlock covering lines 37 ("  alpha", len 7) and 38 ("    βeta", len 8).
  let baseResp : Lean.Lsp.SemanticTokens := {
    data := #[37, 0, 7, codeBlockTy, 0, 1, 0, 8, codeBlockTy, 0] }
  let mergedFull := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap none editorEnv baseResp
  let decodeSemToks (data : Array Nat) : Array (Nat × Nat × Nat × Nat × Nat) := Id.run do
    let mut line := 0
    let mut col := 0
    let mut out := #[]
    for idx in [:data.size / 5] do
      let o := idx * 5
      let dl := data[o]!
      line := line + dl
      col := if dl == 0 then col + data[o + 1]! else data[o + 1]!
      out := out.push (line, col, data[o + 2]!, data[o + 3]!, data[o + 4]!)
    return out
  let fullDecoded := decodeSemToks mergedFull.data
  unless fullDecoded == #[
      (37, 0, 2, codeBlockTy, 0),
      (37, 2, 5, Lean.Lsp.SemanticTokenType.keyword.toNat, declMod.toBits),
      (38, 0, 4, codeBlockTy, 0),
      (38, 4, 4, Lean.Lsp.SemanticTokenType.function.toNat, defReadonlyMod.toBits),
      (42, 6, 5, Lean.Lsp.SemanticTokenType.variable.toNat, readonlyMod.toBits)] do
    Lean.throwError m!"unexpected merged full semantic tokens: {repr fullDecoded}"
  -- Range merge covering only line 38 must include βeta and exclude alpha (line 37) and emoji (line 42).
  let mergedRange := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨38, 0⟩, ⟨39, 0⟩⟩) editorEnv { data := #[38, 0, 8, codeBlockTy, 0] }
  let rangeDecoded := decodeSemToks mergedRange.data
  unless rangeDecoded == #[
      (38, 0, 4, codeBlockTy, 0),
      (38, 4, 4, Lean.Lsp.SemanticTokenType.function.toNat, defReadonlyMod.toBits)] do
    Lean.throwError m!"unexpected merged range semantic tokens: {repr rangeDecoded}"
  -- Narrow sub-line range inside `βeta` (cols 5..7) preserves the whole boundary token even when
  -- Lean's native range response is empty; exact prefix range (cols 0..4) does not paint over `βeta`;
  -- oversized/reversed/empty ranges clamp cleanly against line lengths instead of bleeding onto the next line.
  let mergedInner := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨38, 5⟩, ⟨38, 7⟩⟩) editorEnv { data := #[] }
  unless decodeSemToks mergedInner.data == #[
      (38, 4, 4, Lean.Lsp.SemanticTokenType.function.toNat, defReadonlyMod.toBits)] do
    Lean.throwError m!"narrow interior range omitted whole boundary token: {repr (decodeSemToks mergedInner.data)}"
  let mergedPrefix := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨38, 0⟩, ⟨38, 4⟩⟩) editorEnv { data := #[38, 0, 8, codeBlockTy, 0] }
  unless decodeSemToks mergedPrefix.data == #[(38, 0, 4, codeBlockTy, 0)] do
    Lean.throwError m!"narrow prefix range leaked markup over later Rosetta token: {repr (decodeSemToks mergedPrefix.data)}"
  let mergedEmpty := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨38, 5⟩, ⟨38, 5⟩⟩) editorEnv { data := #[38, 0, 8, codeBlockTy, 0] }
  unless mergedEmpty.data.isEmpty do
    Lean.throwError m!"empty range emitted tokens: {repr mergedEmpty.data}"
  -- Line 37 (`  alpha`) has length 7: oversized columns clamp to col 7 (never jumping to line 38).
  for r in (#[⟨⟨37, 7⟩, ⟨37, 10⟩⟩, ⟨⟨38, 0⟩, ⟨37, 10⟩⟩] : Array Lean.Lsp.Range) do
    let mergedClamped := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
      (some r) editorEnv { data := #[38, 0, 8, codeBlockTy, 0] }
    unless mergedClamped.data.isEmpty do
      Lean.throwError m!"oversized/reversed clamped range leaked tokens: {repr (decodeSemToks mergedClamped.data)}"
  let mergedClampedCross := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨37, 10⟩, ⟨38, 5⟩⟩) editorEnv { data := #[37, 0, 7, codeBlockTy, 0, 1, 0, 8, codeBlockTy, 0] }
  unless decodeSemToks mergedClampedCross.data == #[
      (38, 0, 4, codeBlockTy, 0),
      (38, 4, 4, Lean.Lsp.SemanticTokenType.function.toNat, defReadonlyMod.toBits)] do
    Lean.throwError m!"oversized start crossing to line 38 mismatch: {repr (decodeSemToks mergedClampedCross.data)}"
  -- Clamped range on a line with no Rosetta tokens (line 36, before Rosetta line 37) must still filter out later lines.
  let mergedClampedNoRosetta := VersoRosetta.Internal.addRosettaSemanticTokens editorFileMap
    (some ⟨⟨36, 0⟩, ⟨36, 99⟩⟩) editorEnv { data := #[36, 0, 5, codeBlockTy, 0, 1, 0, 7, codeBlockTy, 0] }
  unless decodeSemToks mergedClampedNoRosetta.data == #[(36, 0, 5, codeBlockTy, 0)] do
    Lean.throwError m!"clamped range without Rosetta tokens leaked later lines: {repr (decodeSemToks mergedClampedNoRosetta.data)}"
  -- Authored-to-request-local cursor mapping (`Internal.authoredToRequestPosition?`).
  let invSource := "-- header\n    ```lspCode\n    😀def foo := 1\n    ```\n"
  let invFileMap := Lean.FileMap.ofString invSource
  let invReq : Rosetta.Request := {
    key := "inv", context := "c", kind := .code, text := "😀def foo := 1\n"
    origins := #[⟨"authored:///<inv>", 2, 4⟩, ⟨"authored:///<inv>", 3, 4⟩] }
  let invRef : Rosetta.Request := {
    key := "inv-ref", context := "c", kind := .reference, text := "foo"
    origins := #[⟨"authored:///<inv>", 0, 3⟩] }
  unless VersoRosetta.Internal.authoredToRequestPosition? invFileMap invReq ⟨2, 4⟩ == some ⟨0, 0⟩ &&
      VersoRosetta.Internal.authoredToRequestPosition? invFileMap invReq ⟨2, 6⟩ == some ⟨0, 2⟩ &&
      VersoRosetta.Internal.authoredToRequestPosition? invFileMap invReq ⟨2, 17⟩ == some ⟨0, 13⟩ do
    Lean.throwError "authoredToRequestPosition? failed on valid indented Unicode code line"
  -- Reject leading indentation, opening fence, closing fence (empty trailing line), line end, surrogate interior, OOB.
  for badPos in (#[⟨1, 4⟩, ⟨2, 3⟩, ⟨2, 5⟩, ⟨2, 18⟩, ⟨2, 99⟩, ⟨3, 4⟩, ⟨9, 0⟩] : Array Lean.Lsp.Position) do
    unless (VersoRosetta.Internal.authoredToRequestPosition? invFileMap invReq badPos).isNone do
      Lean.throwError m!"authoredToRequestPosition? accepted invalid position {repr badPos}"
  -- Inline reference rejects delimiter before start and closing backtick at `origin.character + len`.
  unless VersoRosetta.Internal.authoredToRequestPosition? invFileMap invRef ⟨0, 3⟩ == some ⟨0, 0⟩ &&
      VersoRosetta.Internal.authoredToRequestPosition? invFileMap invRef ⟨0, 5⟩ == some ⟨0, 2⟩ &&
      (VersoRosetta.Internal.authoredToRequestPosition? invFileMap invRef ⟨0, 2⟩).isNone &&
      (VersoRosetta.Internal.authoredToRequestPosition? invFileMap invRef ⟨0, 6⟩).isNone do
    Lean.throwError "authoredToRequestPosition? failed inline reference boundary checks"
  -- Surviving bare CR suppresses authored-to-request cursor mapping at or after the CR.
  let crFileMap := Lean.FileMap.ofString "-- before\rcr\n    😀def foo := 1\n"
  let crReq : Rosetta.Request := {
    key := "cr-inv", context := "c", kind := .code, text := "😀def foo := 1\n"
    origins := #[⟨"authored:///<cr>", 1, 4⟩, ⟨"authored:///<cr>", 2, 4⟩] }
  unless (VersoRosetta.Internal.authoredToRequestPosition? crFileMap crReq ⟨1, 6⟩).isNone do
    Lean.throwError "authoredToRequestPosition? accepted position after surviving bare CR"
  -- Surviving bare CR in FileMap.source suppresses affected spans (diagnostics, CustomHover, and semantic tokens).
  for prefixCr in #["-- before\rcr\n", "-- before\r\r\n-- cr\n"] do
    let (crMsgs, crInfo, crEnv) ← elabWithInfo (prefixCr ++ editorFixture)
    unless crMsgs.toList.isEmpty do
      let crTexts ← crMsgs.toList.mapM (·.data.toString)
      Lean.throwError m!"surviving bare CR ({repr prefixCr}) emitted shifted diagnostics: {repr crTexts}"
    let crHovers := crInfo.trees.foldl (init := #[]) fun acc t => collectHovers crInfo t acc
    unless crHovers.all (fun (_, md) => !md.contains "Lib.thy" && !md.contains "val alpha" && !md.contains "emoji : T") do
      Lean.throwError m!"surviving bare CR ({repr prefixCr}) emitted shifted CustomHover leaves"
    unless (VersoRosetta.Internal.editorSemanticTokens crEnv).isEmpty do
      Lean.throwError m!"surviving bare CR ({repr prefixCr}) emitted shifted semantic tokens"
  -- Wide fullRange? crossing a later bare CR falls back to safe narrow range, and semantic tokens
  -- before the bare CR are kept while tokens after the bare CR are suppressed.
  let crWideBuf := "alpha\n\rbeta\n"
  let crWideCtx : Lean.Elab.Command.Context := {
    fileName := "<cr-wide>", fileMap := Lean.FileMap.ofString crWideBuf, snap? := none, cancelTk? := none }
  let crWideReq : Rosetta.Request := {
    key := "wide", context := "demo", kind := .code, text := "alpha\nbeta"
    origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 2, 0⟩] }
  let crWideSnap : Rosetta.RequestSnapshot := {
    key := "wide", context := "demo", kind := .code, text := "alpha\nbeta"
    languageId := "mock", queries := #[]
    tokens := .ok #[
      { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := "keyword", modifiers := #[] },
      { range := ⟨⟨1, 0⟩, ⟨1, 4⟩⟩, tokenType := "variable", modifiers := #[] }]
    diagnostics := #[{
      range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, fullRange? := some ⟨⟨0, 0⟩, ⟨1, 4⟩⟩
      severity? := some .error, message := "narrow safe diag" }] }
  let (_, stCrWide) ← ((Lean.Elab.Command.liftCoreM <|
      VersoRosetta.projectSnapshotToEditor crWideReq crWideSnap Lean.Syntax.missing).run crWideCtx).run
    (Lean.Elab.Command.mkState env {} (← Lean.getOptions))
  let crWideMsgs ← stCrWide.messages.toList.mapM fun m => return (m.pos, m.endPos, ← m.data.toString)
  unless crWideMsgs.any (fun (p, ep?, t) => p == ⟨1, 0⟩ && ep? == some ⟨1, 5⟩ && t.contains "narrow safe diag") do
    Lean.throwError m!"wide fullRange? crossing bare CR hid safe narrow diagnostic range: {repr crWideMsgs}"
  let crWideToks := VersoRosetta.Internal.editorSemanticTokens stCrWide.env
  unless crWideToks.size == 1 && crWideToks[0]?.any (fun t =>
      t.range.start == ⟨0⟩ && t.range.stop == ⟨5⟩ && t.type == .keyword) do
    Lean.throwError m!"bare CR semantic token boundary mismatch (expected only pre-CR keyword, got {crWideToks.size})"

-- Live persistent-server editor mode: inert off/outside server, live lean --server projection,
-- prefix memoization, warm edit updates, graceful errors, and clean teardown.
run_cmd do
  let env ← Lean.getEnv
  let baseOpts ← Lean.getOptions
  let elabOpts (opts : Lean.Options) (input : String) :
      IO (Lean.MessageLog × Lean.Elab.InfoState × Lean.Environment) := do
    let inputCtx := Lean.Parser.mkInputContext input "<live-test>"
    let cmdState := { Lean.Elab.Command.mkState env {} opts with
      infoState := { enabled := true } }
    let finalState ← Lean.Elab.IO.processCommands inputCtx {} cmdState
    return (finalState.commandState.messages, finalState.commandState.infoState, finalState.commandState.env)
  let rec collectHovers (infoState : Lean.Elab.InfoState) :
      Lean.Elab.InfoTree → Array (Lean.Syntax × String) → Array (Lean.Syntax × String)
    | .context _ tree, acc => collectHovers infoState tree acc
    | .node info children, acc =>
      let acc := match info with
        | .ofCustomInfo ⟨stx, data⟩ =>
          match data.get? Verso.Hover.CustomHover with
          | some h => acc.push (stx, h.markedString)
          | none => acc
        | _ => acc
      children.foldl (init := acc) fun acc child => collectHovers infoState child acc
    | .hole id, acc =>
      match infoState.assignment.find? id with
      | some t => collectHovers infoState t acc
      | none =>
        match infoState.lazyAssignment.find? id with
        | some t => collectHovers infoState t.get acc
        | none => acc
  let serverOpts := Lean.Elab.inServer.set baseOpts true
  let liveServerOpts := TestSupport.liveServerOpts baseOpts
  let liveBatchOpts := VersoRosetta.rosetta.live.set baseOpts true
  let mockLsp ← TestSupport.mockLspPath
  try
    -- 1. Inert when rosetta.live = false (even in server) OR when Elab.inServer = false (batch build).
    let neverLaunched := String.intercalate "\n" [
      "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta",
      "run_cmd VersoRosetta.registerLiveContext \"never\" <| LiveContextConfig.ofProfile <|",
      "  Rosetta.ProverProfiles.leanProfile \"never\" {",
      "    client := { command := \"/nonexistent/rosetta-never-spawn\", args := #[\"--server\"], root := \".\" } }",
      "#docs (Genre.Manual) inertDoc \"Inert\" :=",
      ":::::::",
      "```lspCode \"b\" (context := \"never\")",
      "def x := 1",
      "```",
      "",
      "```lspCode \"b2\" (context := \"never\")",
      "def y := 2",
      "```",
      ":::::::",
      ""]
    for opts in #[serverOpts, liveBatchOpts] do
      let (msgs, _, inertEnv) ← elabOpts opts neverLaunched
      unless msgs.toList.isEmpty do
        let texts ← msgs.toList.mapM (·.data.toString)
        Lean.throwError m!"inert live mode emitted unexpected messages: {repr texts}"
      unless (VersoRosetta.Internal.editorSemanticTokens inertEnv).isEmpty do
        Lean.throwError "inert live mode emitted unexpected semantic tokens"
    -- Graceful warning (not fatal error) when live server fails to launch under inServer + rosetta.live:
    -- startup failure latches so two blocks emit exactly ONE warning mentioning the failing executable.
    let (failMsgs, _, failEnv) ← elabOpts liveServerOpts neverLaunched
    unless (VersoRosetta.Internal.editorSemanticTokens failEnv).isEmpty do
      Lean.throwError "failed live startup emitted unexpected semantic tokens"
    let failList ← failMsgs.toList.mapM fun m => return (m.severity, ← m.data.toString)
    let startupWarns := failList.filter fun (s, t) =>
      s == .warning && t.contains "[rosetta:never] live analysis failed:" && t.contains "/nonexistent/rosetta-never-spawn"
    unless startupWarns.length == 1 && !failMsgs.hasErrors do
      Lean.throwError m!"expected exactly one startup failure warning with executable name, got: {repr failList}"

    -- 2. Live multi-block Lean 4 projection via real `lean --server` with persistent warm session.
    IO.FS.withTempDir fun temporary => do
      let dir ← IO.FS.realPath temporary
      let mkDoc (proofLine refName : String) : String := String.intercalate "\n" [
        "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta",
        "run_cmd VersoRosetta.registerLiveProfile \"live-lean\" (Rosetta.ProverProfiles.leanProfile · {",
        s!"    client := \{ command := \"lean\", args := #[\"--server\"], root := {repr dir.toString}, timeoutMs := 60000 }",
        "    document? := some \"_RosettaLiveTest.lean\"",
        "    preamble := \"open Nat\" })",
        "#docs (Genre.Manual) liveDoc \"Live Lean\" :=",
        ":::::::",
        "```lspCode \"defs\" (context := \"live-lean\")",
        "structure Box where",
        "  val : Nat",
        "def step (n : Nat) : Nat := succ n",
        "def myBox : Box := ⟨step 1⟩",
        "```",
        "",
        "```lspCode \"proof\" (context := \"live-lean\")",
        proofLine,
        "```",
        "",
        s!"See \{lspRef \"ref-step\" (context := \"live-lean\")}[`step`] and \{lspRef \"ref-extra\" (context := \"live-lean\")}[`{refName}`].",
        ":::::::",
        ""]
      -- First pass: type error in proof block + unknown ref + valid ref-step.
      let erroredDoc := mkDoc "def broken : Nat := \"oops\"" "missing_ident_xyz"
      let (errMsgs, errInfo, _) ← elabOpts liveServerOpts erroredDoc
      let errList ← errMsgs.toList.mapM fun m => return (m.severity, m.pos, m.endPos, ← m.data.toString)
      -- Line 15 (0-based) = 1-based line 16: `def broken : Nat := "oops"` (col 20..26 is `"oops"`).
      unless errList.any (fun (s, p, ep?, t) =>
          s == .error && p.line == 16 && ep?.any (·.line == 16) &&
          t.contains "[rosetta:live-lean]" && t.contains "Type mismatch") do
        Lean.throwError m!"missing or misplaced live Lean error diagnostic: {repr errList}"
      -- Line 18 (0-based) = 1-based line 19: ref-extra `missing_ident_xyz`.
      unless errList.any (fun (s, p, _, t) =>
          s == .error && p.line == 19 && t.contains "missing_ident_xyz") do
        Lean.throwError m!"missing or misplaced live Lean reference error: {repr errList}"
      let errHovers := errInfo.trees.foldl (init := #[]) fun acc t => collectHovers errInfo t acc
      unless errHovers.any (fun (_, md) => md.contains "step (n : Nat) : Nat") do
        Lean.throwError m!"missing live Lean CustomHover for ref-step: {repr (errHovers.map (·.2))}"

      -- Second pass (warm session edit): fix proof and ref-extra -> zero errors + myBox.val hover + semantic tokens!
      let fixedDoc := mkDoc "theorem ex : myBox.val = 2 := rfl" "myBox.val"
      let (okMsgs, okInfo, okEnv) ← elabOpts liveServerOpts fixedDoc
      unless okMsgs.toList.isEmpty do
        let texts ← okMsgs.toList.mapM (·.data.toString)
        Lean.throwError m!"fixed live Lean doc still emitted diagnostics: {repr texts}"
      let okHovers := okInfo.trees.foldl (init := #[]) fun acc t => collectHovers okInfo t acc
      unless okHovers.any (fun (_, md) => md.contains "step (n : Nat) : Nat") &&
          okHovers.any (fun (_, md) => md.contains "Box.val") do
        Lean.throwError m!"missing live Lean CustomHover after edit: {repr (okHovers.map (·.2))}"
      let okSemToks := VersoRosetta.Internal.editorSemanticTokens okEnv
      let fixedIdx := Rosetta.SourceIndex.ofString fixedDoc
      let hasLiveTok (line colStart colEnd : Nat) (kind : Lean.Lsp.SemanticTokenType) : Bool :=
        match fixedIdx.byteRange? ⟨⟨line, colStart⟩, ⟨line, colEnd⟩⟩ with
        | some (s, e) => okSemToks.any fun t => t.range.start == ⟨s⟩ && t.range.stop == ⟨e⟩ && t.type == kind
        | none => false
      -- Line 8: `structure Box where`, Line 10: `def step (n : Nat) : Nat := succ n`, Line 15: `theorem ex : myBox.val = 2 := rfl`.
      unless hasLiveTok 8 0 9 .keyword && hasLiveTok 10 0 3 .keyword &&
          hasLiveTok 10 10 11 .variable && hasLiveTok 10 33 34 .variable &&
          hasLiveTok 15 0 7 .keyword && hasLiveTok 15 19 22 .property do
        Lean.throwError m!"missing expected live Lean semantic tokens (total {okSemToks.size})"
      unless (← dir.readDir).isEmpty do
        Lean.throwError "live Lean scratch overlay wrote files into root directory"
      let leanClose? ← VersoRosetta.closeLiveSession "live-lean"
      unless leanClose?.any (·.complete) do
        Lean.throwError s!"expected complete CloseReport for live-lean, got: {repr (leanClose?.map (·.errors))}"

    -- 3. Astra regressions:
    -- (a) Cancelled token must suppress cached hits (no duplicate diagnostic emitted).
    IO.FS.withTempDir fun temporary => do
      let dir ← IO.FS.realPath temporary
      let cancel ← Std.CancellationToken.new
      let runWithToken (env0 : Lean.Environment) : Lean.Elab.Command.CommandElabM (Lean.MessageLog × Lean.Environment) := do
        let fileMap := Lean.FileMap.ofString "def broken : Nat := \"oops\"\n"
        let ctx : Lean.Elab.Command.Context := {
          fileName := "<cancel-cache>", fileMap, snap? := none, cancelTk? := none }
        let st := Lean.Elab.Command.mkState env0 {} liveServerOpts
        let act : Lean.Elab.Command.CommandElabM Unit := do
          VersoRosetta.registerLiveContext "cancel-cache" <|
            LiveContextConfig.ofProfile
              (Rosetta.ProverProfiles.leanProfile "cancel-cache" {
                client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
                document? := some "CancelCache.lean" })
              { cancel? := some cancel }
          let req : Rosetta.Request := {
            key := "k1", context := "cancel-cache", kind := .code
            text := "def broken : Nat := \"oops\"\n"
            origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
          Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing
          cancel.cancel
          -- Second call with the same cached prefix after cancellation must NOT project.
          Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing
        let (_, st') ← (act.run ctx).run st
        return (st'.messages, st'.env)
      let (msgs, _) ← runWithToken env
      unless msgs.toList.length == 1 do
        let texts ← msgs.toList.mapM (·.data.toString)
        Lean.throwError m!"cancelled cache hit emitted extra diagnostics (expected 1): {repr texts}"
      let closeRep? ← VersoRosetta.closeLiveSession "cancel-cache"
      unless closeRep?.any (·.complete) do
        Lean.throwError "cancel-cache session did not close cleanly"

    -- (b) Dynamic workspace root change invalidates cache before lookup (never serves old workspace).
    IO.FS.withTempDir fun temporary => do
      let base ← IO.FS.realPath temporary
      let dirA := base / "wsA"
      let dirB := base / "wsB"
      IO.FS.createDir dirA
      IO.FS.createDir dirB
      let rootRef ← IO.mkRef dirA
      let mkMockProfile (ctxName : String) (envVars : Array (String × Option String)) : EIO Rosetta.ClientError Rosetta.ContextProfile := do
        let root ← rootRef.get
        return TestSupport.mockProfile ctxName "mock" "ws_tag" mockLsp root (env := envVars)
      let fileMap := Lean.FileMap.ofString "abc\n"
      let cmdCtx : Lean.Elab.Command.Context := {
        fileName := "<ws-switch>", fileMap, snap? := none, cancelTk? := none }
      let req (ctxName : String) : Rosetta.Request := {
        key := "k", context := ctxName, kind := .code, text := "abc\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actWs : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "ws-switch" <|
          LiveContextConfig.ofProfile (mkMockProfile "ws-switch" #[])
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "ws-switch") Lean.Syntax.missing
        rootRef.set dirB
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "ws-switch") Lean.Syntax.missing
      let (_, stWs) ← (actWs.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let wsTexts ← stWs.messages.toList.mapM (·.data.toString)
      unless wsTexts.any (·.contains "from-wsA") && wsTexts.any (·.contains "from-wsB") do
        Lean.throwError m!"workspace switch served stale cache instead of re-analyzing wsB: {repr wsTexts}"

      -- (c) Terminal transport error (malformed JSON -> protocol) evicts the retired client so the next request succeeds.
      rootRef.set dirA
      let actRecover : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "proto-recover" <|
          LiveContextConfig.ofProfile (mkMockProfile "proto-recover" #[("BAD_ONCE", some "1")])
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "proto-recover") Lean.Syntax.missing
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "proto-recover") Lean.Syntax.missing
      let (_, stRec) ← (actRecover.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let recTexts ← stRec.messages.toList.mapM (·.data.toString)
      unless recTexts.any (·.contains "live analysis failed:") && recTexts.any (·.contains "from-wsA") do
        Lean.throwError m!"retired transport was not evicted after protocol failure: {repr recTexts}"

      -- (e) Dynamic preamble change under a single registration invalidates cache atomically via `resolve`.
      let preambleRef ← IO.mkRef "def base : Nat := 1\n"
      let leanFileMap := Lean.FileMap.ofString "def consumer : Nat := base\n"
      let leanCmdCtx : Lean.Elab.Command.Context := {
        fileName := "<preamble-switch>", fileMap := leanFileMap, snap? := none, cancelTk? := none }
      let consumerReq : Rosetta.Request := {
        key := "c", context := "preamble-switch", kind := .code, text := "def consumer : Nat := base\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let regPreamble : Lean.Elab.Command.CommandElabM Unit :=
        VersoRosetta.registerLiveContext "preamble-switch" {
          resolve := do
            let pre ← preambleRef.get
            let p ← Rosetta.ProverProfiles.leanProfile "preamble-switch" {
              client := { command := "lean", args := #["--server"], root := dirA, timeoutMs := 60000 }
              document? := some "PreambleSwitch.lean", preamble := pre }
            return (p, some pre) }
      let (_, stRegPre) ← (regPreamble.run leanCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let (_, stPre1) ← ((Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest consumerReq Lean.Syntax.missing).run leanCmdCtx).run
        (Lean.Elab.Command.mkState stRegPre.env {} liveServerOpts)
      unless stPre1.messages.toList.isEmpty do
        let ts ← stPre1.messages.toList.mapM (·.data.toString)
        Lean.throwError m!"expected clean Nat preamble, got: {repr ts}"
      preambleRef.set "def base : String := \"oops\"\n"
      let (_, stPre2) ← ((Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest consumerReq Lean.Syntax.missing).run leanCmdCtx).run
        (Lean.Elab.Command.mkState stRegPre.env {} liveServerOpts)
      let pre2Texts ← stPre2.messages.toList.mapM (·.data.toString)
      unless pre2Texts.any (·.contains "Type mismatch") do
        Lean.throwError m!"dynamic preamble change under one registration served stale cache: {repr pre2Texts}"

      -- (f) Incomplete CloseReport during automatic client replacement is propagated as a warning.
      let holderRelease := base / "release-holder"
      let holderDone := base / "holder-done"
      let leakReq (ctx key text : String) : Rosetta.Request := {
        context := ctx, key, kind := .code, text
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      -- (f1) Uncancelled cleanup failure on block 2 logs cleanup warning AND retains block 2 in livePrefixExt
      -- so the recovered prover on block 3 receives all three blocks in order.
      let holderRelease1 := dirA / "release-holder-1"
      let holderDone1 := dirA / "holder-done-1"
      let leakRoot1 ← IO.mkRef dirA
      let recoveredTexts ← IO.mkRef (#[] : Array String)
      let actLeak1 : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "leak-replace-active" {
          resolve := do
            let root ← leakRoot1.get
            let hold := if root == dirA then "1" else "0"
            return (TestSupport.mockProfile "leak-replace-active" "mock" "hold_stdio" mockLsp root
              (env := #[("ROSETTA_RELEASE", some holderRelease1.toString),
                        ("ROSETTA_DONE", some holderDone1.toString),
                        ("ROSETTA_HOLD", some hold)])
              (onText? := some fun t => recoveredTexts.modify (·.push t)), some "") }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "leak-replace-active" "b1" "def first := 1\n") Lean.Syntax.missing
        leakRoot1.set dirB
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "leak-replace-active" "b2" "def second := first\n") Lean.Syntax.missing
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "leak-replace-active" "b3" "#check second\n") Lean.Syntax.missing
      let (_, stLeak1) ← try
          (actLeak1.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
        finally
          discard <| VersoRosetta.closeLiveSession "leak-replace-active"
          IO.FS.writeFile holderRelease1 "go\n"
          discard <| TestSupport.waitForPath holderDone1 3000
      let leak1Texts ← stLeak1.messages.toList.mapM (·.data.toString)
      unless leak1Texts.any (fun t => t.contains "live analysis failed:" && t.contains "cleanup") do
        Lean.throwError m!"incomplete CloseReport during uncancelled automatic replacement was dropped: {repr leak1Texts}"
      let seenOverlays ← recoveredTexts.get
      unless seenOverlays.size == 2 do
        Lean.throwError m!"expected 2 analyzed overlays (b1 and recovered b3), got {seenOverlays.size}"
      let recovered := seenOverlays[1]!
      match TestSupport.indexOf? recovered "def first := 1",
          TestSupport.indexOf? recovered "def second := first",
          TestSupport.indexOf? recovered "#check second" with
      | some i1, some i2, some i3 =>
        unless i1 < i2 && i2 < i3 do
          Lean.throwError m!"recovered overlay blocks out of order: {repr recovered}"
      | _, _, _ =>
        Lean.throwError m!"recovered overlay omitted block(s) after uncancelled cleanup failure: {repr recovered}"
      -- (f1b) Post-admission `matchesConfig` failure (e.g. root with embedded NUL throwing during
      -- canonicalization) logs a warning AND retains block 2 in `livePrefixExt` so block 3 recovers
      -- with all three blocks in order.
      let cfgRootRef ← IO.mkRef dirA
      let cfgOverlays ← IO.mkRef (#[] : Array String)
      let passMockCheck : Rosetta.ContextProfile → Except String Unit := fun p =>
        if p.languageId == "mock" then .ok () else .error s!"unexpected language {p.languageId}"
      let actCfgFail : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "matches-config-recover" {
          resolve := do
            let root ← cfgRootRef.get
            return (TestSupport.mockProfile "matches-config-recover" "mock" "ws_tag" mockLsp root
              (onText? := some fun t => cfgOverlays.modify (·.push t)), some "") }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "matches-config-recover" "b1" "first\n")
            Lean.Syntax.missing (checkProfile? := some passMockCheck)
        cfgRootRef.set (System.FilePath.mk "ws\x00bad")
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "matches-config-recover" "b2" "second\n")
            Lean.Syntax.missing (checkProfile? := some passMockCheck)
        cfgRootRef.set dirA
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (leakReq "matches-config-recover" "b3" "third\n")
            Lean.Syntax.missing (checkProfile? := some passMockCheck)
      let (_, stCfgFail) ← try
          (actCfgFail.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
        finally
          discard <| VersoRosetta.closeLiveSession "matches-config-recover"
      let cfgFailMsgs ← stCfgFail.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless cfgFailMsgs.any (fun (s, t) => s == .warning && t.contains "live analysis failed:") do
        Lean.throwError m!"post-admission matchesConfig failure did not emit warning: {repr cfgFailMsgs}"
      let cfgSeen ← cfgOverlays.get
      unless cfgSeen.size == 2 do
        Lean.throwError m!"expected 2 analyzed overlays for matchesConfig recovery (b1 and b3), got {cfgSeen.size}: {repr cfgSeen}"
      let cfgRecovered := cfgSeen[1]!
      match TestSupport.indexOf? cfgRecovered "first\n",
          TestSupport.indexOf? cfgRecovered "second\n",
          TestSupport.indexOf? cfgRecovered "third\n" with
      | some i1, some i2, some i3 =>
        unless i1 < i2 && i2 < i3 do
          Lean.throwError m!"matchesConfig recovered overlay blocks out of order: {repr cfgRecovered}"
      | _, _, _ =>
        Lean.throwError m!"matchesConfig recovered overlay omitted block(s): {repr cfgSeen}"
      -- (f2) Cancelled cleanup failure during replacement still surfaces the cleanup warning.
      let leakRootRef ← IO.mkRef dirA
      let leakCancel ← Std.CancellationToken.new
      let actLeak : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "leak-replace" {
          resolve := do
            let root ← leakRootRef.get
            if root == dirB then
              -- Cancel while replacement is closing the old client; cleanup failure must still surface.
              let _ ← BaseIO.asTask (prio := .dedicated) do
                IO.sleep 150
                leakCancel.cancel
            return (TestSupport.mockProfile "leak-replace" "mock" "hold_stdio" mockLsp root
              (env := #[("ROSETTA_RELEASE", some holderRelease.toString),
                        ("ROSETTA_DONE", some holderDone.toString),
                        ("ROSETTA_HOLD", some "1")]), some "")
          options := { cancel? := some leakCancel } }
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "leak-replace") Lean.Syntax.missing
        leakRootRef.set dirB
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "leak-replace") Lean.Syntax.missing
      let (_, stLeak) ← try
          (actLeak.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
        finally
          IO.FS.writeFile holderRelease "go\n"
          discard <| TestSupport.waitForPath holderDone 3000
      let leakTexts ← stLeak.messages.toList.mapM (·.data.toString)
      unless leakTexts.any (fun t => t.contains "live analysis failed:" && t.contains "cleanup") do
        Lean.throwError m!"incomplete CloseReport during cancelled automatic replacement was dropped: {repr leakTexts}"

      -- (g) Provider failure arriving after cancellation suppresses warning and prefix pollution.
      let lateCancel ← Std.CancellationToken.new
      let actLateCancel : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "late-cancel" {
          resolve := do
            lateCancel.cancel
            throw <| Rosetta.ClientError.invalidInput "late provider error"
          options := { cancel? := some lateCancel } }
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest (req "late-cancel") Lean.Syntax.missing
      let (_, stLate) ← (actLateCancel.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless stLate.messages.toList.isEmpty do
        let ts ← stLate.messages.toList.mapM (·.data.toString)
        Lean.throwError m!"provider failure after cancellation still emitted warning: {repr ts}"

    -- (d) Fresh-overlay profiles (e.g. Isabelle unversioned PIDE/decoration) allocate a new URI per edit
    -- and never consume an earlier edit's trailer evidence.
    IO.FS.withTempDir fun temporary => do
      let dir := (← IO.FS.realPath temporary) / "root+dir"
      IO.FS.createDir dir
      let isabelleMock ← IO.FS.realPath "../tests/lsp/mock_server.py"
      let fileMap := Lean.FileMap.ofString "typedecl running\n"
      let cmdCtx : Lean.Elab.Command.Context := {
        fileName := "<isabelle-live>", fileMap, snap? := none, cancelTk? := none }
      let isaProfile : EIO Rosetta.ClientError Rosetta.ContextProfile := do
        let p ← Rosetta.ProverProfiles.isabelleProfile "isa-live" {
          executable := "isabelle", root := dir, readinessTimeoutMs := 400, timeoutMs := 5000 }
        return { p with client := { p.client with
          command := "python3", args := #[isabelleMock.toString]
          initializationOptions := Lean.Json.mkObj [("mode", "isabelle")] } }
      let r1 : Rosetta.Request := {
        key := "b", context := "isa-live", kind := .code, text := "typedecl ready\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let r2 : Rosetta.Request := {
        key := "b", context := "isa-live", kind := .code, text := "typedecl running\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      -- Register ONCE and reuse that single registration across both edits.
      let regIsa : Lean.Elab.Command.CommandElabM Unit :=
        VersoRosetta.registerLiveContext "isa-live" <|
          LiveContextConfig.ofProfile isaProfile
      let (_, stRegIsa) ← (regIsa.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let runOne (r : Rosetta.Request) : Lean.Elab.Command.CommandElabM (List String) := do
        let act : Lean.Elab.Command.CommandElabM Unit :=
          Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest r Lean.Syntax.missing
        let (_, st') ← (act.run cmdCtx).run (Lean.Elab.Command.mkState stRegIsa.env {} liveServerOpts)
        st'.messages.toList.mapM (·.data.toString)
      let m1 ← runOne r1
      unless m1.any (·.contains "plus diagnostic") && m1.all (!·.contains "live analysis failed:") do
        Lean.throwError m!"first Isabelle live edit failed unexpectedly: {repr m1}"
      let m2 ← runOne r2
      unless m2.any (fun t => t.contains "live analysis failed:" && t.contains "PIDE/decoration") do
        Lean.throwError m!"second Isabelle live edit falsely consumed edit 1 trailer evidence: {repr m2}"

      -- (i) Event-driven IO.CancelToken (Core.Context.cancelTk?) via onSet + dual-token cancellation
      -- + re-registration clearing a latched startup failure + focus-only live query verification.
      let coreTk ← IO.CancelToken.new
      let coreCtx : Lean.Elab.Command.Context := {
        fileName := "<core-cancel>", fileMap := Lean.FileMap.ofString "def ok : Nat := 1\n"
        snap? := none, cancelTk? := some coreTk }
      let okReq : Rosetta.Request := {
        key := "ok", context := "core-cancel", kind := .code, text := "def ok : Nat := 1\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actCoreReg : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "core-cancel" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
          document? := some "_CoreCancel.lean" })
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest okReq Lean.Syntax.missing
      let (_, stCoreWarm) ← (actCoreReg.run coreCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless stCoreWarm.messages.toList.isEmpty do
        Lean.throwError m!"core-cancel warm run emitted unexpected messages: {repr (← stCoreWarm.messages.toList.mapM (·.data.toString))}"
      -- Cache hit with live coreCancel? must succeed quickly without polling delay (10 hits < 50ms).
      let t0 ← IO.monoMsNow
      for _ in List.range 10 do
        let (_, stCoreHit) ← ((Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest okReq Lean.Syntax.missing).run coreCtx).run
          (Lean.Elab.Command.mkState stCoreWarm.env {} liveServerOpts)
        unless stCoreHit.messages.toList.isEmpty do
          Lean.throwError "core-cancel cache hit emitted unexpected messages"
      let hitMs := (← IO.monoMsNow) - t0
      unless hitMs < 80 do
        Lean.throwError s!"10 core-cancel cache hits took {hitMs}ms (expected < 80ms with zero-sleep onSet bridge)"
      -- Mid-flight cancellation via Core.Context.cancelTk? (onSet) and dual-token bridge.
      let coreTkMid ← IO.CancelToken.new
      let midObserved ← IO.mkRef false
      let midCtx : Lean.Elab.Command.Context := { coreCtx with cancelTk? := some coreTkMid }
      let actMidCore : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "mid-core-cancel" (fun k => pure {
          key := k, languageId := "mock"
          client := { command := "python3", args := #[isabelleMock.toString], root := dir, timeoutMs := 5000 }
          overlay := Rosetta.AnalysisOverlay.static "MidCore.mock"
          collectDiagnostics := fun _ cancel? => do
            let _ ← BaseIO.asTask (prio := .dedicated) do
              IO.sleep 30
              coreTkMid.set
            let deadline := (← IO.monoMsNow) + 3000
            while (← IO.monoMsNow) < deadline do
              if let some tk := cancel? then
                if ← tk.isCancelled then
                  midObserved.set true
                  throw <| Rosetta.ClientError.cancelled "mid-core"
              IO.sleep 5
            throw <| Rosetta.ClientError.deadline "coreTk.onSet did not cancel bridged token" })
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with context := "mid-core-cancel" } Lean.Syntax.missing
      let (_, stMidCore) ← (actMidCore.run midCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless (← midObserved.get) && stMidCore.messages.toList.isEmpty do
        Lean.throwError m!"mid-flight coreTk.onSet cancellation failed (observed={← midObserved.get}, msgs={repr (← stMidCore.messages.toList.mapM (·.data.toString))})"
      let coreTk2 ← IO.CancelToken.new
      let userTk2 ← Std.CancellationToken.new
      let dualObserved ← IO.mkRef false
      let dualCtx : Lean.Elab.Command.Context := { coreCtx with cancelTk? := some coreTk2 }
      let actDual : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "dual-cancel" <|
          LiveContextConfig.ofProfile (pure {
            key := "dual-cancel", languageId := "mock"
            client := { command := "python3", args := #[isabelleMock.toString], root := dir, timeoutMs := 5000 }
            overlay := Rosetta.AnalysisOverlay.static "Dual.mock"
            collectDiagnostics := fun _ cancel? => do
              let _ ← BaseIO.asTask (prio := .dedicated) do
                IO.sleep 30
                userTk2.cancel
              let deadline := (← IO.monoMsNow) + 3000
              while (← IO.monoMsNow) < deadline do
                if let some tk := cancel? then
                  if ← tk.isCancelled then
                    dualObserved.set true
                    throw <| Rosetta.ClientError.cancelled "dual-user"
                IO.sleep 5
              throw <| Rosetta.ClientError.deadline "dual-token bridge did not cancel bridged token" })
            { cancel? := some userTk2 }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with context := "dual-cancel" } Lean.Syntax.missing
      let (_, stDual) ← (actDual.run dualCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless (← dualObserved.get) && stDual.messages.toList.isEmpty do
        Lean.throwError m!"mid-flight dual-token cancellation failed (observed={← dualObserved.get}, msgs={repr (← stDual.messages.toList.mapM (·.data.toString))})"
      -- Re-registering after a latched startup failure clears the latch AND preserves intermediate blocks
      -- (b2 defines latchVal while latched; recovered b3 depends on latchVal).
      let actRecoverLatch : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "latch-rec" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "/nonexistent/rosetta-latch-rec", args := #["--server"], root := dir } })
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b1", context := "latch-rec" } Lean.Syntax.missing
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b2", context := "latch-rec", text := "def latchVal : Nat := 42\n" } Lean.Syntax.missing
        VersoRosetta.registerLiveProfile "latch-rec" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
          document? := some "_LatchRec.lean" })
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b3", context := "latch-rec", text := "def bad : String := latchVal\n" } Lean.Syntax.missing
      let (_, stLatch) ← (actRecoverLatch.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let latchMsgs ← stLatch.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      let latchStartupWarns := latchMsgs.filter fun (s, t) =>
        s == .warning && t.contains "/nonexistent/rosetta-latch-rec"
      let latchRecoveredErr := latchMsgs.any fun (s, t) =>
        s == .error && t.contains "[rosetta:latch-rec]" && t.contains "Type mismatch" && !t.contains "Unknown identifier"
      unless latchStartupWarns.length == 1 && latchRecoveredErr do
        Lean.throwError m!"startup failure latch/recovery mismatch: {repr latchMsgs}"
      -- Focus-only live query check: adding a second block must NOT send hover or definition RPCs for block 1.
      let countLog := dir / "rpc_counts.jsonl"
      let focusProfile (k : String) : EIO Rosetta.ClientError Rosetta.ContextProfile := pure <|
        TestSupport.mockProfile k "mock" "count_rpc" mockLsp dir
          (docPath := "Focus.mock") (env := #[("ROSETTA_COUNT_LOG", some countLog.toString)])
          (tokens? := some (.ok #[]))
      let fRef1 : Rosetta.Request := {
        key := "r1", context := "focus-live", kind := .reference, text := "alpha"
        origins := #[⟨"authored:///<editor>", 0, 0⟩] }
      let fRef2 : Rosetta.Request := {
        key := "r2", context := "focus-live", kind := .reference, text := "beta"
        origins := #[⟨"authored:///<editor>", 0, 0⟩] }
      let actFocus : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "focus-live" focusProfile
        -- Rejected `checkProfile?` must warn before client startup, cache lookup, or prefix mutation.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { fRef1 with text := "rejected-text" } Lean.Syntax.missing
            (checkProfile? := some fun p =>
              if p.languageId == "rocq" then .ok () else .error s!"expected rocq, got {p.languageId}")
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest fRef1 Lean.Syntax.missing
            (checkProfile? := some fun p =>
              if p.languageId == "mock" then .ok () else .error "unexpected language")
        -- Even after `fRef1` is cached, a mismatched `checkProfile?` still warns without serving cache.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest fRef1 Lean.Syntax.missing
            (checkProfile? := some fun _ => .error "post-cache mismatch")
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest fRef2 Lean.Syntax.missing
      let (_, stFocus) ← (actFocus.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let focusMsgs ← stFocus.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      let focusWarns := focusMsgs.filter (·.1 == .warning)
      unless focusWarns.length == 2 &&
          focusWarns.any (·.2.contains "[rosetta:focus-live] expected rocq, got mock") &&
          focusWarns.any (·.2.contains "[rosetta:focus-live] post-cache mismatch") do
        Lean.throwError m!"checkProfile? warnings mismatch on focus-live: {repr focusMsgs}"
      let rpcLines := (← IO.FS.readFile countLog).splitOn "\n" |>.filter (!·.isEmpty)
      -- Exactly 2 hovers total (1 for r1 on pass 1, 1 for r2 on pass 2) and 0 definitions.
      unless rpcLines.length == 2 && rpcLines.all (·.contains "textDocument/hover") do
        Lean.throwError m!"live mode sent redundant hover or definition RPCs: {repr rpcLines}"
      -- Live options (`LiveAnalysisOptions`, whether omitted or with partial overrides like
      -- `{ requestTimeoutMs? := some 2000 }`) always send ZERO speculative hover/definition RPCs
      -- for multi-identifier `.code` blocks.
      let codeCountLog := dir / "code_rpc_counts.jsonl"
      let codeCountProfile (k : String) : EIO Rosetta.ClientError Rosetta.ContextProfile := pure <|
        TestSupport.mockProfile k "mock" "count_rpc" mockLsp dir
          (docPath := "CodeCount.mock") (env := #[("ROSETTA_COUNT_LOG", some codeCountLog.toString)])
          (tokens? := some (.ok #[
            { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := "function", modifiers := #[] },
            { range := ⟨⟨0, 6⟩, ⟨0, 10⟩⟩, tokenType := "variable", modifiers := #[] },
            { range := ⟨⟨0, 11⟩, ⟨0, 16⟩⟩, tokenType := "type", modifiers := #[] }]))
      let fCode : Rosetta.Request := {
        key := "c1", context := "code-no-eager", kind := .code, text := "alpha beta gamma\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let fCodeTimeout : Rosetta.Request := {
        key := "c1", context := "code-timeout-only", kind := .code, text := "alpha beta gamma\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actCodeZero : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "code-no-eager" codeCountProfile
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest fCode Lean.Syntax.missing
        VersoRosetta.registerLiveProfile "code-timeout-only" codeCountProfile { requestTimeoutMs? := some 2000 }
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest fCodeTimeout Lean.Syntax.missing
      let (_, stCodeZero) ← (actCodeZero.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless stCodeZero.messages.toList.isEmpty do
        Lean.throwError m!"code-no-eager emitted unexpected messages: {repr (← stCodeZero.messages.toList.mapM (·.data.toString))}"
      let mut codeRpcLines : List String := []
      if ← codeCountLog.pathExists then
        codeRpcLines := (← IO.FS.readFile codeCountLog).splitOn "\n" |>.filter (!·.isEmpty)
      unless codeRpcLines.isEmpty do
        Lean.throwError m!"live mode (omitted or timeout-only LiveAnalysisOptions) sent speculative code-block RPCs: {repr codeRpcLines}"
      -- Language switch on the same context (both static re-registration and dynamic `resolve`,
      -- including after a latched startup failure) must reset `livePrefixExt` so prior-language
      -- requests are never mixed into the new language's overlay.
      let rustLikeReq : Rosetta.Request := {
        key := "card1", context := "lang-switch", kind := .code, text := "fn rust_only() -> u32 { 1 }\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let leanCardReq : Rosetta.Request := {
        key := "card2", context := "lang-switch", kind := .code, text := "def okLean : Nat := 1\n"
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actStaticLangSwitch : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "lang-switch" focusProfile
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest rustLikeReq Lean.Syntax.missing
            (checkProfile? := some fun p => if p.languageId == "mock" then .ok () else .error "expected mock")
        VersoRosetta.registerLiveProfile "lang-switch" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
          document? := some "_LangSwitchStatic.lean" })
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest leanCardReq Lean.Syntax.missing
            (checkProfile? := some fun p => if p.languageId == "lean4" then .ok () else .error "expected lean4")
      let (_, stStaticSwitch) ← (actStaticLangSwitch.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless stStaticSwitch.messages.toList.isEmpty do
        Lean.throwError m!"static language switch leaked prior-language prefix: {repr (← stStaticSwitch.messages.toList.mapM (·.data.toString))}"
      let dynLangRef ← IO.mkRef "mock"
      let actDynLangSwitch : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "dyn-lang-switch" {
          resolve := do
            let lang ← dynLangRef.get
            if lang == "mock" then
              return (← focusProfile "dyn-lang-switch", some "mock")
            else
              let p ← Rosetta.ProverProfiles.leanProfile "dyn-lang-switch" {
                client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
                document? := some "_LangSwitchDyn.lean" }
              return (p, some "lean4") }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { rustLikeReq with context := "dyn-lang-switch" } Lean.Syntax.missing
        dynLangRef.set "lean4"
        -- Reusing the same key `card1` under the new language must NOT conflict or retain the old mock card.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { leanCardReq with key := "card1", context := "dyn-lang-switch" } Lean.Syntax.missing
      let (_, stDynSwitch) ← (actDynLangSwitch.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless stDynSwitch.messages.toList.isEmpty do
        Lean.throwError m!"dynamic language switch leaked prior-language prefix: {repr (← stDynSwitch.messages.toList.mapM (·.data.toString))}"
      -- Dynamic language switch after a latched startup failure unlatches, drops the failed language's
      -- prefix, and resolves the dynamic provider only ONCE per request (both with and without `checkProfile?`).
      for withHook in #[true, false] do
        let ctxName := if withHook then "dyn-latch-switch" else "dyn-latch-no-hook"
        let dynLatchRef ← IO.mkRef "rust"
        let resolveCountRef ← IO.mkRef (0 : Nat)
        let actDynLatchSwitch : Lean.Elab.Command.CommandElabM Unit := do
          VersoRosetta.registerLiveContext ctxName {
            resolve := do
              resolveCountRef.modify (· + 1)
              let lang ← dynLatchRef.get
              if lang == "rust" then
                return ({
                  key := ctxName, languageId := "rust"
                  client := { command := "/nonexistent/dyn-latch-rust", args := #[], root := dir }
                  overlay := Rosetta.AnalysisOverlay.static "Dead.rs"
                  collectDiagnostics := fun _ _ => pure { coverage := "rust", diagnostics := #[] } }, some "rust")
              else
                let p ← Rosetta.ProverProfiles.leanProfile ctxName {
                  client := { command := "lean", args := #["--server"], root := dir, timeoutMs := 60000 }
                  document? := some s!"_LangSwitchLatch_{withHook}.lean" }
                return (p, some "lean4") }
          let checkRust? := if withHook then some (fun p : Rosetta.ContextProfile => if p.languageId == "rust" then .ok () else .error "expected rust") else none
          let checkLean? := if withHook then some (fun p : Rosetta.ContextProfile => if p.languageId == "lean4" then .ok () else .error "expected lean4") else none
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest { rustLikeReq with key := "card1", context := ctxName } Lean.Syntax.missing
              (checkProfile? := checkRust?)
          dynLatchRef.set "lean4"
          -- Reuse the exact same key `"card1"` to prove no false key conflict against the failed Rust card.
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest { leanCardReq with key := "card1", context := ctxName } Lean.Syntax.missing
              (checkProfile? := checkLean?)
        let (_, stDynLatch) ← (actDynLatchSwitch.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
        let dynLatchMsgs ← stDynLatch.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
        let resolveCount ← resolveCountRef.get
        unless resolveCount == 2 && dynLatchMsgs.length == 1 &&
            dynLatchMsgs.all (fun (s, t) => s == .warning && t.contains "/nonexistent/dyn-latch-rust") do
          Lean.throwError m!"dynamic language switch after startup latch (withHook={withHook}, resolves={resolveCount}) mismatch: {repr dynLatchMsgs}"
      -- Rejected `checkProfile?` on a cold context with a nonexistent command must NOT spawn the prover.
      let actNoStart : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveProfile "check-no-start" (Rosetta.ProverProfiles.leanProfile · {
          client := { command := "/nonexistent/must-not-spawn", args := #["--server"], root := dir } })
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with context := "check-no-start" } Lean.Syntax.missing
            (checkProfile? := some fun p =>
              if p.languageId == "rocq" then .ok () else .error s!"expected rocq, got {p.languageId}")
      let (_, stNoStart) ← (actNoStart.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let noStartMsgs ← stNoStart.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless noStartMsgs.length == 1 &&
          noStartMsgs.all (fun (s, t) =>
            s == .warning && t.contains "[rosetta:check-no-start] expected rocq, got lean" &&
            !t.contains "must-not-spawn") do
        Lean.throwError m!"checkProfile? spawned prover on mismatch: {repr noStartMsgs}"
      -- Resolver failures before `checkProfile?` (both normal and latched) must NOT record the
      -- unchecked request into `livePrefixExt`.
      let failResolveRef ← IO.mkRef true
      let actResolveErr : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "check-resolve-err" {
          resolve := do
            if ← failResolveRef.get then
              throw <| Rosetta.ClientError.invalidInput "transient resolver failure"
            return (← focusProfile "check-resolve-err", some "v1") }
        let checkMock (p : Rosetta.ContextProfile) : Except String Unit :=
          if p.languageId == "mock" then .ok () else .error "mismatch"
        -- Call 1 fails in `resolve` before `checkProfile?` runs -> must NOT enter prefix.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { fRef1 with context := "check-resolve-err", text := "unchecked" }
            Lean.Syntax.missing (checkProfile? := some checkMock)
        failResolveRef.set false
        -- Call 2 reuses key `r1` with valid text -> must succeed without key conflict.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { fRef1 with context := "check-resolve-err" }
            Lean.Syntax.missing (checkProfile? := some checkMock)
      let (_, stResErr) ← (actResolveErr.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let resErrMsgs ← stResErr.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless resErrMsgs.length == 1 &&
          resErrMsgs.all (fun (s, t) => s == .warning && t.contains "transient resolver failure") do
        Lean.throwError m!"resolver error before checkProfile? polluted prefix: {repr resErrMsgs}"
      let latchedFailRef ← IO.mkRef false
      let actLatchedCheck : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "check-latched" {
          resolve := do
            if ← latchedFailRef.get then
              throw <| Rosetta.ClientError.invalidInput "latched resolver failure"
            let p ← Rosetta.ProverProfiles.leanProfile "check-latched" {
              client := { command := "/nonexistent/check-latched-bin", args := #["--server"], root := dir } }
            return (p, some "v1") }
        let checkLean (p : Rosetta.ContextProfile) : Except String Unit :=
          if p.languageId == "lean4" then .ok () else .error "expected lean4"
        -- Latch startup failure after passing `checkProfile?`.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b1", context := "check-latched" }
            Lean.Syntax.missing (checkProfile? := some checkLean)
        -- While latched, resolver failure before `checkProfile?` must NOT record `b2`.
        latchedFailRef.set true
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b2", context := "check-latched", text := "bad_unchecked\n" }
            Lean.Syntax.missing (checkProfile? := some checkLean)
        -- Re-register with a working profile and reuse `b2` with valid text -> no conflict.
        VersoRosetta.registerLiveProfile "check-latched" focusProfile
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { fRef1 with key := "b2", context := "check-latched" }
            Lean.Syntax.missing (checkProfile? := some fun p =>
              if p.languageId == "mock" then .ok () else .error "expected mock")
      let (_, stLatchedCheck) ← (actLatchedCheck.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let latchedCheckMsgs ← stLatchedCheck.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless latchedCheckMsgs.length == 2 &&
          latchedCheckMsgs.any (fun (s, t) => s == .warning && t.contains "/nonexistent/check-latched-bin") &&
          latchedCheckMsgs.any (fun (s, t) => s == .warning && t.contains "latched resolver failure") do
        Lean.throwError m!"latched resolver error before checkProfile? polluted prefix: {repr latchedCheckMsgs}"
      -- Cancellation triggered inside latched `checkProfile?` (both `.ok` and `.error` outcomes)
      -- must actually invoke the hook, suppress spurious warnings, and NOT record into `livePrefixExt`.
      let cancelOnLatchedOk ← Std.CancellationToken.new
      let cancelOnLatchedErr ← Std.CancellationToken.new
      let latchedOkHookRan ← IO.mkRef false
      let latchedErrHookRan ← IO.mkRef false
      let actLatchedCancelReal : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "check-latched-cancel-ok" {
          resolve := do
            let p ← Rosetta.ProverProfiles.leanProfile "check-latched-cancel-ok" {
              client := { command := "/nonexistent/check-latched-cancel-ok-bin", args := #["--server"], root := dir } }
            return (p, some "v1")
          options := { cancel? := some cancelOnLatchedOk } }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b1", context := "check-latched-cancel-ok" }
            Lean.Syntax.missing
        -- Latched validation reaches `checkProfile?`, which cancels the token while returning `.ok ()` -> must NOT record `b2`.
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b2", context := "check-latched-cancel-ok", text := "cancelled_b2\n" }
            Lean.Syntax.missing (checkProfile? := some fun _ =>
              withTestSideEffect (do latchedOkHookRan.set true; cancelOnLatchedOk.cancel) (.ok ()))
        -- Re-register working profile and reuse `b2` with different text -> must NOT conflict.
        VersoRosetta.registerLiveProfile "check-latched-cancel-ok" focusProfile
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { fRef1 with key := "b2", context := "check-latched-cancel-ok" }
            Lean.Syntax.missing
        -- Also verify `.error` returned by `checkProfile?` after in-hook cancellation logs no warning and records nothing.
        VersoRosetta.registerLiveContext "check-latched-cancel-err" {
          resolve := do
            let p ← Rosetta.ProverProfiles.leanProfile "check-latched-cancel-err" {
              client := { command := "/nonexistent/check-latched-cancel-err-bin", args := #["--server"], root := dir } }
            return (p, some "v1")
          options := { cancel? := some cancelOnLatchedErr } }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b1", context := "check-latched-cancel-err" }
            Lean.Syntax.missing
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b2", context := "check-latched-cancel-err", text := "cancelled_err_b2\n" }
            Lean.Syntax.missing (checkProfile? := some fun _ =>
              withTestSideEffect (do latchedErrHookRan.set true; cancelOnLatchedErr.cancel)
                (.error "cancelled hook warning must be suppressed"))
      let (_, stLatchedCancel) ← (actLatchedCancelReal.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let latchedCancelMsgs ← stLatchedCancel.messages.toList.mapM fun m => return (m.severity, ← m.data.toString)
      unless (← latchedOkHookRan.get) && (← latchedErrHookRan.get) do
        Lean.throwError "latched cancellation regression never entered checkProfile?"
      unless latchedCancelMsgs.length == 2 &&
          latchedCancelMsgs.any (fun (s, t) => s == .warning && t.contains "/nonexistent/check-latched-cancel-ok-bin") &&
          latchedCancelMsgs.any (fun (s, t) => s == .warning && t.contains "/nonexistent/check-latched-cancel-err-bin") do
        Lean.throwError m!"cancelled latched checkProfile? polluted prefix or logged spuriously: {repr latchedCancelMsgs}"
      -- Latched `resolve` must stay serialized per context under the session slot (no overlap).
      let inResolveRef ← IO.mkRef false
      let overlapRef ← IO.mkRef false
      let latchedSerStep ← IO.mkRef (0 : Nat)
      let actLatchInit : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "check-latched-ser" {
          resolve := do
            let step ← latchedSerStep.modifyGet fun n => (n, n + 1)
            if step > 0 then
              if ← inResolveRef.modifyGet fun b => (b, true) then
                overlapRef.set true
              IO.sleep 30
              inResolveRef.set false
            let p ← Rosetta.ProverProfiles.leanProfile "check-latched-ser" {
              client := { command := "/nonexistent/check-latched-ser-bin", args := #["--server"], root := dir } }
            return (p, some "v1") }
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest { okReq with key := "b1", context := "check-latched-ser" }
            Lean.Syntax.missing
      let (_, stLatchBase) ← (actLatchInit.run cmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let runLatchedCheck (k : String) : IO Unit := do
        let act : Lean.Elab.Command.CommandElabM Unit :=
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest { okReq with key := k, context := "check-latched-ser" }
              Lean.Syntax.missing (checkProfile? := some fun _ => .ok ())
        discard <| ((act.run cmdCtx).run stLatchBase).toBaseIO
      let tSer1 ← IO.asTask (prio := .dedicated) (runLatchedCheck "s1")
      let tSer2 ← IO.asTask (prio := .dedicated) (runLatchedCheck "s2")
      discard <| IO.ofExcept (← IO.wait tSer1)
      discard <| IO.ofExcept (← IO.wait tSer2)
      if ← overlapRef.get then
        Lean.throwError "latched resolve bypassed per-context slot serialization (overlapping calls observed)"
      -- Single-worker (`-j1`) slot cancellation + post-resolve no-spawn regression:
      -- 1) cancelling a waiter on the sole Lean worker must complete BEFORE the slot owner releases the slot,
      --    including when both `Core.Context.cancelTk?` and `AnalysisOptions.cancel?` are present and either fires.
      -- 2) when `resolve` cancels `userTk` under `-j1` with both tokens present, neither `checkProfile?`
      --    nor `Client.start` may run.
      let j1Script := dir / "j1_slot_cancel.lean"
      let spawnMarker := dir / "j1_should_not_spawn.marker"
      let spawnCmd := dir / "j1_spawn_marker.sh"
      IO.FS.writeFile spawnCmd s!"#!/bin/sh\necho spawned > {spawnMarker}\nexit 1\n"
      let chmodOut ← IO.Process.output { cmd := "chmod", args := #["+x", spawnCmd.toString] }
      unless chmodOut.exitCode == 0 do
        Lean.throwError m!"failed to chmod {spawnCmd}: {chmodOut.stderr}"
      IO.FS.writeFile j1Script <|
        "import VersoRosetta.Live\n" ++
        "open Lean VersoRosetta\n" ++
        "private unsafe def withSideImpl {α : Type} (act : BaseIO Unit) (r : α) : α := unsafeBaseIO (do act; return r)\n" ++
        "@[implemented_by withSideImpl] private def withSide {α : Type} (_act : BaseIO Unit) (r : α) : α := r\n" ++
        "def runCase (env : Lean.Environment) (opts : Lean.Options) (label : String)\n" ++
        "    (useCore : Bool) (fireCore : Bool) : IO Unit := do\n" ++
        "  let entered ← IO.Promise.new\n" ++
        "  let release ← IO.Promise.new\n" ++
        "  let mkCtx (tk? : Option IO.CancelToken) : Lean.Core.Context :=\n" ++
        "    { fileName := \"j1.lean\", fileMap := Lean.FileMap.ofString \"\", options := opts, cancelTk? := tk? }\n" ++
        "  let req : Rosetta.Request := {\n" ++
        "    key := \"k\", context := label, kind := .code, text := \"x\"\n" ++
        "    origins := #[⟨\"authored:///<editor>\", 0, 0⟩] }\n" ++
        "  let runCore (env : Lean.Environment) (act : Lean.CoreM Unit) : IO Lean.Environment := do\n" ++
        "    match ← (act.run (mkCtx none) { env }).toBaseIO with\n" ++
        "    | .ok (_, st) => return st.env\n" ++
        "    | .error err => throw (IO.userError (← err.toMessageData.toString))\n" ++
        "  let regEnv ← runCore env <| registerLiveContext label {\n" ++
        "    resolve := do\n" ++
        "      entered.resolve ()\n" ++
        "      discard <| IO.wait release.result?\n" ++
        "      throw <| Rosetta.ClientError.invalidInput \"done\"\n" ++
        "  }\n" ++
        "  let userTk ← Std.CancellationToken.new\n" ++
        "  let coreTk? ← if useCore then pure (some (← IO.CancelToken.new)) else pure none\n" ++
        "  let waitEnv ← runCore env <| registerLiveContext label {\n" ++
        "    resolve := throw <| Rosetta.ClientError.invalidInput \"waiter should cancel\"\n" ++
        "    options := { cancel? := some userTk }\n" ++
        "  }\n" ++
        "  let ownerTask ← IO.asTask (prio := .dedicated) do\n" ++
        "    discard <| ((projectLiveRequest (m := Lean.CoreM) req Lean.Syntax.missing).run (mkCtx none) { env := regEnv }).toBaseIO\n" ++
        "  discard <| IO.wait entered.result?\n" ++
        "  let waiterTask ← IO.asTask (prio := .default) do\n" ++
        "    discard <| ((projectLiveRequest (m := Lean.CoreM) req Lean.Syntax.missing).run (mkCtx coreTk?) { env := waitEnv }).toBaseIO\n" ++
        "  IO.sleep 30\n" ++
        "  if fireCore then\n" ++
        "    if let some tk := coreTk? then tk.set\n" ++
        "  else\n" ++
        "    userTk.cancel\n" ++
        "  let mut finishedEarly := false\n" ++
        "  for _ in [:40] do\n" ++
        "    if ← IO.hasFinished waiterTask then\n" ++
        "      finishedEarly := true\n" ++
        "      break\n" ++
        "    IO.sleep 10\n" ++
        "  release.resolve ()\n" ++
        "  discard <| IO.wait ownerTask\n" ++
        "  discard <| IO.wait waiterTask\n" ++
        "  unless finishedEarly do\n" ++
        "    throw (IO.userError s!\"cancelled slot waiter stayed blocked under -j1 ({label})\")\n" ++
        "def runResolveCancelNoSpawn (env : Lean.Environment) (opts : Lean.Options) : IO Unit := do\n" ++
        "  let mkCtx (tk? : Option IO.CancelToken) : Lean.Core.Context :=\n" ++
        "    { fileName := \"j1.lean\", fileMap := Lean.FileMap.ofString \"\", options := opts, cancelTk? := tk? }\n" ++
        "  let mkReg (label : String) (cancelInResolve : Bool) (userTk : Std.CancellationToken) : IO Lean.Environment := do\n" ++
        "    match ← ((registerLiveContext (m := Lean.CoreM) label {\n" ++
        "      resolve := do\n" ++
        "        if cancelInResolve then userTk.cancel\n" ++
        "        let profile : Rosetta.ContextProfile := {\n" ++
        "          key := label, languageId := \"mock\"\n" ++
        "          client := { command := " ++ reprStr spawnCmd.toString ++ ", args := #[], root := " ++ reprStr dir.toString ++ " }\n" ++
        "          overlay := Rosetta.AnalysisOverlay.static \"a.mock\"\n" ++
        "          collectDiagnostics := fun _ _ => pure { coverage := \"\", diagnostics := #[] } }\n" ++
        "        return (profile, none)\n" ++
        "      options := { cancel? := some userTk }\n" ++
        "    }).run (mkCtx none) { env }).toBaseIO with\n" ++
        "      | .ok (_, st) => pure st.env\n" ++
        "      | .error err => throw (IO.userError (← err.toMessageData.toString))\n" ++
        "  let runOne (label : String) (cancelInResolve : Bool) (expectHook : Bool)\n" ++
        "      (mkHook : Std.CancellationToken → IO.Ref Bool → Rosetta.ContextProfile → Except String Unit) : IO Unit := do\n" ++
        "    let coreTk ← IO.CancelToken.new\n" ++
        "    let userTk ← Std.CancellationToken.new\n" ++
        "    let hookRan ← IO.mkRef false\n" ++
        "    let regEnv ← mkReg label cancelInResolve userTk\n" ++
        "    let req : Rosetta.Request := {\n" ++
        "      key := \"k\", context := label, kind := .code, text := \"x\"\n" ++
        "      origins := #[⟨\"authored:///<editor>\", 0, 0⟩] }\n" ++
        "    let task ← IO.asTask (prio := .default) do\n" ++
        "      let res ← ((projectLiveRequest (m := Lean.CoreM) req Lean.Syntax.missing\n" ++
        "        (checkProfile? := some (mkHook userTk hookRan))).run (mkCtx (some coreTk)) { env := regEnv }).toBaseIO\n" ++
        "      match res with\n" ++
        "      | .ok (_, st) => return st.messages.toList.length\n" ++
        "      | .error _ => return 99\n" ++
        "    let msgCount ← IO.ofExcept (← IO.wait task)\n" ++
        "    let didRun ← hookRan.get\n" ++
        "    unless didRun == expectHook do\n" ++
        "      throw (IO.userError s!\"{label}: unexpected checkProfile? invocation (ran={didRun}, expected={expectHook})\")\n" ++
        "    unless msgCount == 0 do\n" ++
        "      throw (IO.userError s!\"{label}: logged unexpected messages despite cancellation (msgs={msgCount})\")\n" ++
        s!"    if ← (System.FilePath.mk {repr spawnMarker.toString}).pathExists then\n" ++
        "      throw (IO.userError s!\"{label}: prover spawned under -j1 despite cancellation\")\n" ++
        "  -- 1) resolve cancels userTk + rejecting hook: hook must NOT run and prover must NOT spawn.\n" ++
        "  runOne \"j1-no-spawn-reject\" true false fun _ ran _ =>\n" ++
        "    withSide (ran.set true) (.error \"hook should not run\")\n" ++
        "  -- 2) resolve cancels userTk + accepting hook: hook must NOT run and prover must NOT spawn.\n" ++
        "  runOne \"j1-no-spawn-accept\" true false fun _ ran _ =>\n" ++
        "    withSide (ran.set true) (.ok ())\n" ++
        "  -- 3) resolve succeeds, accepting hook cancels userTk: hook MUST run and prover must NOT spawn.\n" ++
        "  runOne \"j1-no-spawn-in-hook\" false true fun userTk ran _ =>\n" ++
        "    withSide (do ran.set true; userTk.cancel) (.ok ())\n" ++
        "def main : IO Unit := do\n" ++
        "  Lean.initSearchPath (← Lean.findSysroot)\n" ++
        "  let env ← Lean.importModules #[{ module := `VersoRosetta.Live }] {} 0\n" ++
        "  let opts := (rosetta.live.set ({} : Lean.Options) true).setBool `Elab.inServer true\n" ++
        "  runCase env opts \"j1-user-only\" false false\n" ++
        "  runCase env opts \"j1-dual-fire-user\" true false\n" ++
        "  runCase env opts \"j1-dual-fire-core\" true true\n" ++
        "  runResolveCancelNoSpawn env opts\n"
      let j1Out ← IO.Process.output { cmd := "lean", args := #["-j1", "--run", j1Script.toString] }
      unless j1Out.exitCode == 0 do
        Lean.throwError m!"-j1 slot cancellation regression failed (exit {j1Out.exitCode}):\nstdout: {j1Out.stdout}\nstderr: {j1Out.stderr}"

      -- Dual-token synchronous `userTk.cancel` inside `profile.overlay` must abort BEFORE
      -- `DocumentSession.syncOverlay` sends `didChange`, keeping the warm v1 Document readable.
      for iter in List.range 10 do
        let dualCoreTk ← IO.CancelToken.new
        let dualUserTk ← Std.CancellationToken.new
        let firstDocRef ← IO.mkRef (none : Option Rosetta.Document)
        let prepRef ← IO.mkRef (0 : Nat)
        let analyzedRef ← IO.mkRef (#[] : Array String)
        let baseProf := TestSupport.mockProfile "dual-overlay-cancel" "mock" "ws_tag" mockLsp dir
        let overlayCancelProf : Rosetta.ContextProfile := { baseProf with
          overlay := do
            let n ← prepRef.get
            prepRef.set (n + 1)
            if n == 1 then
              dualUserTk.cancel
            baseProf.overlay
          collectDiagnostics := fun doc _ => do
            if (← firstDocRef.get).isNone then
              firstDocRef.set (some doc)
            let src ← doc.text
            analyzedRef.modify (·.push src)
            return { coverage := "mock", diagnostics := #[], tokens? := some .unsupported } }
        let dualOverlayCtx : Lean.Elab.Command.Context := { coreCtx with cancelTk? := some dualCoreTk }
        let mkDualReq (key text : String) : Rosetta.Request := {
          key, context := "dual-overlay-cancel", kind := .code, text
          origins := #[⟨"authored:///<editor>", 0, 0⟩] }
        let actDualOverlay : Lean.Elab.Command.CommandElabM Unit := do
          VersoRosetta.registerLiveContext "dual-overlay-cancel"
            (LiveContextConfig.ofProfile (pure overlayCancelProf) { cancel? := some dualUserTk })
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest (mkDualReq "first" "first") Lean.Syntax.missing
          Lean.Elab.Command.liftCoreM <|
            VersoRosetta.projectLiveRequest (mkDualReq "second" "second") Lean.Syntax.missing
        let (_, stDualOverlay) ← (actDualOverlay.run dualOverlayCtx).run
          (Lean.Elab.Command.mkState env {} liveServerOpts)
        unless stDualOverlay.messages.toList.isEmpty do
          Lean.throwError m!"dual-overlay-cancel iter {iter} logged unexpected messages: {repr (← stDualOverlay.messages.toList.mapM (·.data.toString))}"
        let some firstDoc ← firstDocRef.get
          | Lean.throwError s!"dual-overlay-cancel iter {iter}: missing first document"
        let analyzed ← analyzedRef.get
        let docTextRes ← firstDoc.text.toBaseIO
        discard <| VersoRosetta.closeLiveSession "dual-overlay-cancel"
        unless (← prepRef.get) == 2 && analyzed.size == 1 && (docTextRes matches .ok _) do
          Lean.throwError m!"dual-overlay-cancel iter {iter}: cancelled second overlay mutated warm document (preps={← prepRef.get}, analyzed={repr analyzed}, firstDoc={repr docTextRes})"

    -- 4. Transactional deferred live projections (`withDeferredLiveProjections`):
    --    (a) Mixed foreign card + `{lspRef}` + `lspCode` inside a Verso directive flush in exact authored order
    --        on outer commit, while a preceding rolled-back directive with the exact same keys runs zero prover work.
    --    (b) Nested commit followed by outer rollback runs zero prover work.
    --    (c) Inner exception caught by outer discards inner work while preserving outer work; outer exception
    --        restores `deferredLiveExt` to `none` with zero prover work.
    --    (d) Retry with the exact same keys after rollback succeeds without key conflicts.
    IO.FS.withTempDir fun txTmp => do
      let txDir ← IO.FS.realPath txTmp
      let txDoc := String.intercalate "\n" [
        "open Verso Verso.Doc Verso.Doc.Elab Verso.Genre Verso.Genre.Manual VersoRosetta Rosetta",
        s!"run_cmd VersoRosetta.registerLiveProfile \"tx-lean\" (Rosetta.ProverProfiles.leanProfile · \{",
        s!"  client := \{ command := \"lean\", args := #[\"--server\"], root := {repr txDir.toString}, timeoutMs := 60000 }",
        "  document? := some \"_TxDeferred.lean\" })",
        "@[code_block]",
        "def txForeignCard : CodeBlockExpanderOf CodeConfig",
        "  | config, contents => do",
        "    let req ← pendingCodeRequest config contents",
        "    projectLivePendingRequest req (← Lean.getRef)",
        "    ``(Block.other (Block.lspCode $(Lean.quote req)) #[])",
        "private def runTxDirective (rollback : Bool) (blocks : Array Lean.Doc.VersoBlock) : DocElabM Lean.Term := do",
        "  let res? ← VersoRosetta.withDeferredLiveProjections do",
        "    let savedEnv ← Lean.getEnv",
        "    let elaborated ← blocks.mapM elabBlock",
        "    if rollback then",
        "      Lean.setEnv savedEnv",
        "      return none",
        "    return some elaborated",
        "  match res? with",
        "  | some elaborated => ``(Block.concat #[$elaborated,*])",
        "  | none => ``(Block.concat #[])",
        "@[directive]",
        "def txRollback : DirectiveExpanderOf Unit",
        "  | (), blocks => runTxDirective true blocks",
        "@[directive]",
        "def txCommit : DirectiveExpanderOf Unit",
        "  | (), blocks => runTxDirective false blocks",
        "#docs (Genre.Manual) txManual \"Transactional Live\" :=",
        ":::::::",
        ":::txRollback",
        "```txForeignCard \"c1\" (context := \"tx-lean\")",
        "def cardVal : String := \"rolled_back_broken\"",
        "```",
        "",
        "Broken ref: {lspRef \"r1\" (context := \"tx-lean\")}[`missing_rolled_back`].",
        "",
        "```lspCode \"c2\" (context := \"tx-lean\")",
        "theorem brokenCard : cardVal = 0 := rfl",
        "```",
        ":::",
        "",
        ":::txCommit",
        "```txForeignCard \"c1\" (context := \"tx-lean\")",
        "def cardVal : Nat := 41",
        "```",
        "",
        "Ref: {lspRef \"r1\" (context := \"tx-lean\")}[`cardVal`].",
        "",
        "```lspCode \"c2\" (context := \"tx-lean\")",
        "theorem checkCard : cardVal + 1 = 42 := rfl",
        "```",
        ":::",
        ":::::::",
        ""]
      let (txMsgs, txInfo, txEnv) ← elabOpts liveServerOpts txDoc
      unless txMsgs.toList.isEmpty do
        let ts ← txMsgs.toList.mapM (·.data.toString)
        Lean.throwError m!"withDeferredLiveProjections Verso directive test emitted unexpected messages: {repr ts}"
      let txHovers := txInfo.trees.foldl (init := #[]) fun acc t => collectHovers txInfo t acc
      unless txHovers.any (fun (_, md) => md.contains "cardVal : Nat") do
        Lean.throwError m!"missing live CustomHover for cardVal after committed deferred directive: {repr (txHovers.map (·.2))}"
      let txSemToks := VersoRosetta.Internal.editorSemanticTokens txEnv
      if txSemToks.isEmpty then
        Lean.throwError "missing live semantic tokens after committed deferred directive"
      -- Unit tests with a counting mock verifying exact flush timing (only outer commit runs prover work),
      -- nested commit + outer rollback, inner/outer exceptions, and retry with identical keys after rollback.
      let proverRuns ← IO.mkRef (#[] : Array String)
      let txFileMap := Lean.FileMap.ofString "def good1 := 1\n"
      let txCmdCtx : Lean.Elab.Command.Context := {
        fileName := "<tx-deferred>", fileMap := txFileMap, snap? := none, cancelTk? := none }
      let mkTxReq (key text : String) : Rosetta.Request := {
        context := "tx-mock", key, kind := .code, text
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      let actTxMock : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "tx-mock" <|
          LiveContextConfig.ofProfile (pure <|
            TestSupport.mockProfile "tx-mock" "mock" "ws_tag" mockLsp txDir
              (onText? := some fun t => proverRuns.modify (·.push t)))
        -- (b) Nested commit followed by outer rollback -> 0 prover runs at every step.
        let rNested? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkTxReq "nested-outer" "outer_discarded\n") Lean.Syntax.missing
          let innerRes? ← VersoRosetta.withDeferredLiveProjections do
            VersoRosetta.projectLiveRequest (mkTxReq "nested-inner" "inner_discarded\n") Lean.Syntax.missing
            return some ()
          unless innerRes?.isSome do
            Lean.throwError "inner deferred scope failed to commit"
          unless (← proverRuns.get).isEmpty do
            Lean.throwError "inner commit ran prover work before outer scope committed"
          return (none : Option Unit)
        unless rNested?.isNone && (← proverRuns.get).isEmpty do
          Lean.throwError m!"outer rollback after nested commit ran prover work: {repr (← proverRuns.get)}"
        -- (c1) Inner exception caught by outer: inner request discarded, outer request flushed on outer commit.
        let rCatch? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkTxReq "catch-outer" "outer_kept\n") Lean.Syntax.missing
          try
            discard <| VersoRosetta.withDeferredLiveProjections (α := Unit) do
              VersoRosetta.projectLiveRequest (mkTxReq "catch-inner" "inner_thrown\n") Lean.Syntax.missing
              Lean.throwError "inner boom"
          catch _ =>
            pure ()
          unless (← proverRuns.get).isEmpty do
            Lean.throwError "outer scope ran prover work before committing"
          return some ()
        let runsAfterCatch ← proverRuns.get
        unless rCatch?.isSome && runsAfterCatch.size == 1 &&
            runsAfterCatch[0]!.contains "outer_kept" && !runsAfterCatch[0]!.contains "inner_thrown" do
          Lean.throwError m!"caught inner exception mismatch: {repr runsAfterCatch}"
        -- (c2) Outer exception: discards queued work, restores `deferredLiveExt` to `none`,
        -- so a subsequent direct `projectLiveRequest` runs immediately.
        let mut outerThrew := false
        try
          discard <| Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections (α := Unit) do
            VersoRosetta.projectLiveRequest (mkTxReq "outer-boom" "outer_thrown\n") Lean.Syntax.missing
            Lean.throwError "outer boom"
        catch _ =>
          outerThrew := true
        unless outerThrew && (← proverRuns.get).size == 1 do
          Lean.throwError m!"outer exception ran prover work or did not propagate: {repr (← proverRuns.get)}"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkTxReq "after-throw" "post_throw_direct\n") Lean.Syntax.missing
        let runsAfterDirect ← proverRuns.get
        unless runsAfterDirect.size == 2 &&
            runsAfterDirect[1]!.contains "post_throw_direct" && !runsAfterDirect[1]!.contains "outer_thrown" do
          Lean.throwError m!"deferredLiveExt was not restored after outer exception: {repr runsAfterDirect}"
        -- (d) Rollback then retry with the EXACT SAME keys (`retry-k1`, `retry-k2`) and different text:
        -- zero prover work on rollback, zero key conflicts on retry, exact authored order on commit.
        let rRoll? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkTxReq "retry-k1" "rolled_back_k1\n") Lean.Syntax.missing
          VersoRosetta.projectLiveRequest (mkTxReq "retry-k2" "rolled_back_k2\n") Lean.Syntax.missing
          return (none : Option Unit)
        unless rRoll?.isNone && (← proverRuns.get).size == 2 do
          Lean.throwError m!"rolled-back retry attempt ran prover work: {repr (← proverRuns.get)}"
        let rRetry? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkTxReq "retry-k1" "committed_k1\n") Lean.Syntax.missing
          VersoRosetta.projectLiveRequest (mkTxReq "retry-k2" "committed_k2\n") Lean.Syntax.missing
          return some ()
        let runsFinal ← proverRuns.get
        unless rRetry?.isSome && runsFinal.size == 4 do
          Lean.throwError m!"committed retry did not flush both deferred requests: {repr runsFinal}"
        let finalOverlay := runsFinal[3]!
        unless !finalOverlay.contains "rolled_back" do
          Lean.throwError m!"rolled-back text leaked into committed retry overlay: {repr finalOverlay}"
        match TestSupport.indexOf? finalOverlay "committed_k1\n",
            TestSupport.indexOf? finalOverlay "committed_k2\n" with
        | some i1, some i2 =>
          unless i1 < i2 do
            Lean.throwError m!"committed retry flushed out of authored order: {repr finalOverlay}"
        | _, _ =>
          Lean.throwError m!"committed retry missing expected blocks: {repr finalOverlay}"
        -- (e) CoreM internal/runtime exception (`throwMaxRecDepthAt`) caught by outer `tryCatchRuntimeEx`:
        -- `finally` must restore `deferredLiveExt` so queued work is discarded and the next direct call runs immediately.
        let countBeforeRt := (← proverRuns.get).size
        let rtCaughtRef ← IO.mkRef false
        Lean.Elab.Command.liftCoreM <|
          Lean.Core.tryCatchRuntimeEx
            (discard <| VersoRosetta.withDeferredLiveProjections (α := Unit) do
              VersoRosetta.projectLiveRequest (mkTxReq "rt-discarded" "runtime_ex_discarded\n") Lean.Syntax.missing
              Lean.throwMaxRecDepthAt Lean.Syntax.missing)
            (fun _ => rtCaughtRef.set true)
        let caughtRt ← rtCaughtRef.get
        unless caughtRt && (← proverRuns.get).size == countBeforeRt do
          Lean.throwError m!"runtime exception ran prover work or was not caught (caught={caughtRt}, runs={repr (← proverRuns.get)})"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkTxReq "after-rt-ex" "post_runtime_ex_direct\n") Lean.Syntax.missing
        let runsAfterRt ← proverRuns.get
        unless runsAfterRt.size == countBeforeRt + 1 &&
            runsAfterRt[countBeforeRt]!.contains "post_runtime_ex_direct" &&
            !runsAfterRt[countBeforeRt]!.contains "runtime_ex_discarded" do
          Lean.throwError m!"deferredLiveExt was not restored after CoreM runtime exception: {repr runsAfterRt}"
        -- (f1) Registration isolation within a transaction:
        -- unregistered requests never activate retroactively, and cross-language re-registration
        -- discards stale deferred entries queued under the superseded registration.
        let reregRuns ← IO.mkRef (#[] : Array String)
        let mkReregReq (key text : String) : Rosetta.Request := {
          context := "tx-rereg", key, kind := .code, text
          origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
        let rRereg? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          -- Unregistered at enqueue -> skipped (must not retroactively activate after registration below).
          VersoRosetta.projectLiveRequest (mkReregReq "unreg" "unregistered_never_runs\n") Lean.Syntax.missing
          VersoRosetta.registerLiveContext "tx-rereg" <|
            LiveContextConfig.ofProfile (pure <|
              TestSupport.mockProfile "tx-rereg" "rust" "ws_tag" mockLsp txDir
                (onText? := some fun t => reregRuns.modify (·.push s!"rust:{t}")))
          VersoRosetta.projectLiveRequest (mkReregReq "r1" "rust_code\n") Lean.Syntax.missing
          VersoRosetta.registerLiveContext "tx-rereg" <|
            LiveContextConfig.ofProfile (pure <|
              TestSupport.mockProfile "tx-rereg" "lean4" "ws_tag" mockLsp txDir
                (onText? := some fun t => reregRuns.modify (·.push s!"lean:{t}")))
          VersoRosetta.projectLiveRequest (mkReregReq "l1" "lean_code\n") Lean.Syntax.missing
          return some ()
        let reregSeen ← reregRuns.get
        unless rRereg?.isSome && reregSeen.size == 1 &&
            reregSeen[0]!.startsWith "lean:" &&
            reregSeen[0]!.contains "lean_code" &&
            !reregSeen[0]!.contains "rust_code" &&
            !reregSeen[0]!.contains "unregistered_never_runs" do
          Lean.throwError m!"deferred registration isolation failed: {repr reregSeen}"
        -- (f2) Same-language re-registration preserves already-analyzed prefix requests.
        let sameRuns ← IO.mkRef (#[] : Array String)
        let mkSameReq (key text : String) : Rosetta.Request := {
          context := "tx-same-lang", key, kind := .code, text
          origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
        VersoRosetta.registerLiveContext "tx-same-lang" <|
          LiveContextConfig.ofProfile (pure <|
            TestSupport.mockProfile "tx-same-lang" "mock" "ws_tag" mockLsp txDir
              (onText? := some fun t => sameRuns.modify (·.push t)))
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkSameReq "s1" "prior_same\n") Lean.Syntax.missing
        let rSame? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.registerLiveContext "tx-same-lang" <|
            LiveContextConfig.ofProfile (pure <|
              TestSupport.mockProfile "tx-same-lang" "mock" "ws_tag" mockLsp txDir
                (onText? := some fun t => sameRuns.modify (·.push t)))
          VersoRosetta.projectLiveRequest (mkSameReq "s2" "after_same\n") Lean.Syntax.missing
          return some ()
        let sameSeen ← sameRuns.get
        unless rSame?.isSome && sameSeen.size == 2 &&
            sameSeen[1]!.contains "prior_same" && sameSeen[1]!.contains "after_same" do
          Lean.throwError m!"same-language re-registration dropped already-analyzed prefix: {repr sameSeen}"
        -- (g) Originating `Core.Context.cancelTk?` retained & honored at flush even in an uncancelled outer scope:
        -- cancelled deferred item does not invoke `resolve`, does not pollute `livePrefixExt`,
        -- and allows a later retry with the exact same key.
        let originResolves ← IO.mkRef (0 : Nat)
        let originRuns ← IO.mkRef (#[] : Array String)
        let mkOriginReq (key text : String) : Rosetta.Request := {
          context := "tx-origin-cancel", key, kind := .code, text
          origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
        VersoRosetta.registerLiveContext "tx-origin-cancel" {
          resolve := do
            originResolves.modify (· + 1)
            return (TestSupport.mockProfile "tx-origin-cancel" "mock" "ws_tag" mockLsp txDir
              (onText? := some fun t => originRuns.modify (·.push t)), some "v1") }
        let originTk ← IO.CancelToken.new
        let rOriginCancel? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          withReader (fun c : Lean.Core.Context => { c with cancelTk? := some originTk }) do
            VersoRosetta.projectLiveRequest (mkOriginReq "origin-k1" "cancelled_origin\n") Lean.Syntax.missing
          originTk.set
          return some ()
        unless rOriginCancel?.isSome && (← originResolves.get) == 0 && (← originRuns.get).isEmpty do
          Lean.throwError m!"originating cancelTk? was ignored at deferred flush (resolves={← originResolves.get}, runs={repr (← originRuns.get)})"
        -- Subsequent retry with the exact same key `"origin-k1"` under an uncancelled context must succeed with no conflict.
        let rOriginRetry? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkOriginReq "origin-k1" "retried_origin\n") Lean.Syntax.missing
          return some ()
        let originRunsAfter ← originRuns.get
        unless rOriginRetry?.isSome && (← originResolves.get) == 1 && originRunsAfter.size == 1 &&
            originRunsAfter[0]!.contains "retried_origin" && !originRunsAfter[0]!.contains "cancelled_origin" do
          Lean.throwError m!"retry after originating cancelTk? failed: {repr originRunsAfter}"
        -- (h) Save/restore of `env` taken INSIDE `withDeferredLiveProjections`:
        -- restoring discards pre-restore projections while preserving the active deferred scope
        -- for subsequent projections (both on rollback and on commit).
        let countBeforeSave := (← proverRuns.get).size
        let rSaveRoll? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          let saved ← Lean.getEnv
          VersoRosetta.projectLiveRequest (mkTxReq "save-a" "save_discarded_1\n") Lean.Syntax.missing
          Lean.setEnv saved
          VersoRosetta.projectLiveRequest (mkTxReq "save-b" "save_still_deferred\n") Lean.Syntax.missing
          return (none : Option Unit)
        unless rSaveRoll?.isNone && (← proverRuns.get).size == countBeforeSave do
          Lean.throwError m!"in-scope save/restore + rollback ran prover work: {repr (← proverRuns.get)}"
        let rSaveCommit? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          let saved ← Lean.getEnv
          VersoRosetta.projectLiveRequest (mkTxReq "save-c" "save_rolled_back_only\n") Lean.Syntax.missing
          Lean.setEnv saved
          VersoRosetta.projectLiveRequest (mkTxReq "save-d" "save_kept_after_restore\n") Lean.Syntax.missing
          return some ()
        let runsAfterSave ← proverRuns.get
        unless rSaveCommit?.isSome && runsAfterSave.size == countBeforeSave + 1 &&
            runsAfterSave[countBeforeSave]!.contains "save_kept_after_restore" &&
            !runsAfterSave[countBeforeSave]!.contains "save_rolled_back_only" &&
            !runsAfterSave[countBeforeSave]!.contains "save_discarded_1" &&
            !runsAfterSave[countBeforeSave]!.contains "save_still_deferred" do
          Lean.throwError m!"in-scope save/restore + commit mismatch: {repr runsAfterSave}"
        -- (i1) Restoring an inner-scope `env` savepoint AFTER `withDeferredLiveProjections` returns
        -- must NOT leave a dead queue swallowing subsequent direct or deferred projections.
        let countBeforeDead := (← proverRuns.get).size
        let innerSavedRef ← IO.mkRef (none : Option Lean.Environment)
        let rDead? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkTxReq "dead-inner" "dead_inner_rolled_back\n") Lean.Syntax.missing
          innerSavedRef.set (some (← Lean.getEnv))
          return (none : Option Unit)
        unless rDead?.isNone && (← proverRuns.get).size == countBeforeDead do
          Lean.throwError "dead-scope setup ran prover work unexpectedly"
        let some leakedInnerEnv ← innerSavedRef.get | Lean.throwError "missing captured inner env"
        Lean.Elab.Command.liftCoreM do
          Lean.setEnv leakedInnerEnv
          VersoRosetta.projectLiveRequest (mkTxReq "after-dead" "post_dead_env_direct\n") Lean.Syntax.missing
        let runsAfterDead ← proverRuns.get
        unless runsAfterDead.size == countBeforeDead + 1 &&
            runsAfterDead[countBeforeDead]!.contains "post_dead_env_direct" &&
            !runsAfterDead[countBeforeDead]!.contains "dead_inner_rolled_back" do
          Lean.throwError m!"restored dead-scope env swallowed subsequent direct projection: {repr runsAfterDead}"
        Lean.Elab.Command.liftCoreM do
          Lean.setEnv leakedInnerEnv
          let rAfterDeadScope? ← VersoRosetta.withDeferredLiveProjections do
            VersoRosetta.projectLiveRequest (mkTxReq "after-dead-scope" "post_dead_env_scope\n") Lean.Syntax.missing
            return some ()
          unless rAfterDeadScope?.isSome do
            Lean.throwError "deferred scope after restored dead env did not commit"
        let runsAfterDeadScope ← proverRuns.get
        unless runsAfterDeadScope.size == countBeforeDead + 2 &&
            runsAfterDeadScope[countBeforeDead + 1]!.contains "post_dead_env_scope" &&
            !runsAfterDeadScope[countBeforeDead + 1]!.contains "dead_inner_rolled_back" do
          Lean.throwError m!"restored dead-scope env swallowed subsequent deferred scope: {repr runsAfterDeadScope}"
        -- (i2) Restoring an outer-scope savepoint INSIDE a committing inner scope:
        -- must NOT duplicate outer entries (verified via uncached resolve count) AND
        -- any projection emitted after the restore inside the committing inner scope is preserved.
        let nodupResolves ← IO.mkRef (0 : Nat)
        let nodupRuns ← IO.mkRef (#[] : Array String)
        let mkNoDupReq (key text : String) : Rosetta.Request := {
          context := "tx-nodup", key, kind := .code, text
          origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
        VersoRosetta.registerLiveContext "tx-nodup" {
          resolve := do
            nodupResolves.modify (· + 1)
            return (TestSupport.mockProfile "tx-nodup" "mock" "ws_tag" mockLsp txDir
              (onText? := some fun t => nodupRuns.modify (·.push t)), none) }
        let rNoDup? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkNoDupReq "nodup-outer" "nodup_outer_once\n") Lean.Syntax.missing
          let outerSaved ← Lean.getEnv
          discard <| VersoRosetta.withDeferredLiveProjections do
            VersoRosetta.projectLiveRequest (mkNoDupReq "nodup-inner" "nodup_inner_dropped\n") Lean.Syntax.missing
            Lean.setEnv outerSaved
            VersoRosetta.projectLiveRequest (mkNoDupReq "nodup-post" "nodup_post_restore\n") Lean.Syntax.missing
            return some ()
          return some ()
        let nodupSeen ← nodupRuns.get
        unless rNoDup?.isSome && (← nodupResolves.get) == 2 && nodupSeen.size == 2 &&
            nodupSeen[0]!.contains "nodup_outer_once" &&
            !nodupSeen[0]!.contains "nodup_inner_dropped" &&
            nodupSeen[1]!.contains "nodup_outer_once" &&
            nodupSeen[1]!.contains "nodup_post_restore" &&
            !nodupSeen[1]!.contains "nodup_inner_dropped" do
          Lean.throwError m!"outer savepoint restore in committing inner scope mismatch (resolves={← nodupResolves.get}, runs={repr nodupSeen})"
        -- (i2b) Three-level (grandparent) savepoint restore: A saves after `before`, B queues `middle`,
        -- C queues `inner`, restores A, queues `after`, and C/B/A commit (or A rolls back).
        for commit in #[false, true] do
          let gpCtx := if commit then "tx-gp-commit" else "tx-gp-rollback"
          let gpResolves ← IO.mkRef (0 : Nat)
          let gpRuns ← IO.mkRef (#[] : Array String)
          let mkGpReq (key text : String) : Rosetta.Request := {
            context := gpCtx, key, kind := .code, text
            origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
          VersoRosetta.registerLiveContext gpCtx {
            resolve := do
              gpResolves.modify (· + 1)
              return (TestSupport.mockProfile gpCtx "mock" "ws_tag" mockLsp txDir
                (onText? := some fun t => gpRuns.modify (·.push t)), none) }
          let rGp? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
            VersoRosetta.projectLiveRequest (mkGpReq "gp-before" "gp_before\n") Lean.Syntax.missing
            let savedA ← Lean.getEnv
            discard <| VersoRosetta.withDeferredLiveProjections do
              VersoRosetta.projectLiveRequest (mkGpReq "gp-middle" "gp_middle\n") Lean.Syntax.missing
              discard <| VersoRosetta.withDeferredLiveProjections do
                VersoRosetta.projectLiveRequest (mkGpReq "gp-inner" "gp_inner\n") Lean.Syntax.missing
                Lean.setEnv savedA
                VersoRosetta.projectLiveRequest (mkGpReq "gp-after" "gp_after\n") Lean.Syntax.missing
                return some ()
              return some ()
            unless (← gpRuns.get).isEmpty do
              Lean.throwError s!"grandparent restore commit={commit}: ran prover work during outer action"
            return if commit then some () else none
          if commit then
            let gpSeen ← gpRuns.get
            unless rGp?.isSome && (← gpResolves.get) == 2 && gpSeen.size == 2 &&
                gpSeen[1]!.contains "gp_before" && gpSeen[1]!.contains "gp_after" &&
                !gpSeen[1]!.contains "gp_middle" && !gpSeen[1]!.contains "gp_inner" do
              Lean.throwError m!"grandparent savepoint commit mismatch (resolves={← gpResolves.get}, runs={repr gpSeen})"
            Lean.Elab.Command.liftCoreM <|
              VersoRosetta.projectLiveRequest (mkGpReq "gp-direct" "gp_direct\n") Lean.Syntax.missing
            let gpAfterDirect ← gpRuns.get
            unless gpAfterDirect.size == 3 &&
                gpAfterDirect[2]!.contains "gp_before" && gpAfterDirect[2]!.contains "gp_after" &&
                gpAfterDirect[2]!.contains "gp_direct" &&
                !gpAfterDirect[2]!.contains "gp_middle" && !gpAfterDirect[2]!.contains "gp_inner" do
              Lean.throwError m!"grandparent savepoint post-commit direct mismatch: {repr gpAfterDirect}"
          else
            unless rGp?.isNone && (← gpResolves.get) == 0 && (← gpRuns.get).isEmpty do
              Lean.throwError m!"grandparent savepoint rollback ran prover work: {repr (← gpRuns.get)}"
            Lean.Elab.Command.liftCoreM <|
              VersoRosetta.projectLiveRequest (mkGpReq "gp-direct" "gp_direct\n") Lean.Syntax.missing
            let gpAfterRoll ← gpRuns.get
            unless gpAfterRoll.size == 1 && gpAfterRoll[0]!.contains "gp_direct" &&
                !gpAfterRoll[0]!.contains "gp_before" && !gpAfterRoll[0]!.contains "gp_middle" &&
                !gpAfterRoll[0]!.contains "gp_after" do
              Lean.throwError m!"grandparent savepoint rollback direct leaked work: {repr gpAfterRoll}"
        -- (i3) Restoring a completed inner scope's savepoint WHILE an enclosing outer scope is still live:
        -- must stay inside the live outer transaction (0 prover work during outer action, clean rollback
        -- without leaking `after`, and `before` then `after` in authored order on outer commit).
        for commit in #[false, true] do
          let nestedCtx := if commit then "tx-nested-commit" else "tx-nested-rollback"
          let nestedRuns ← IO.mkRef (#[] : Array String)
          let mkNestedReq (key text : String) : Rosetta.Request := {
            context := nestedCtx, key, kind := .code, text
            origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
          VersoRosetta.registerLiveContext nestedCtx <|
            LiveContextConfig.ofProfile (pure <|
              TestSupport.mockProfile nestedCtx "mock" "ws_tag" mockLsp txDir
                (onText? := some fun t => nestedRuns.modify (·.push t)))
          let rOuter? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
            VersoRosetta.projectLiveRequest (mkNestedReq "n-before" "nested_before\n") Lean.Syntax.missing
            let some innerSaved ← VersoRosetta.withDeferredLiveProjections (do return some (← Lean.getEnv))
              | Lean.throwError "empty inner scope failed"
            Lean.setEnv innerSaved
            VersoRosetta.projectLiveRequest (mkNestedReq "n-after" "nested_after\n") Lean.Syntax.missing
            unless (← nestedRuns.get).isEmpty do
              Lean.throwError s!"commit={commit}: restoring dead inner savepoint bypassed live outer transaction"
            return if commit then some () else none
          if commit then
            let runsCommit ← nestedRuns.get
            unless rOuter?.isSome && runsCommit.size == 2 &&
                runsCommit[1]!.contains "nested_before" && runsCommit[1]!.contains "nested_after" do
              Lean.throwError m!"nested dead-savepoint commit mismatch: {repr runsCommit}"
            match TestSupport.indexOf? runsCommit[1]! "nested_before\n",
                TestSupport.indexOf? runsCommit[1]! "nested_after\n" with
            | some i1, some i2 =>
              unless i1 < i2 do
                Lean.throwError m!"nested dead-savepoint commit flushed out of order: {repr runsCommit[1]!}"
            | _, _ =>
              Lean.throwError m!"nested dead-savepoint commit missing blocks: {repr runsCommit[1]!}"
          else
            unless rOuter?.isNone && (← nestedRuns.get).isEmpty do
              Lean.throwError m!"nested dead-savepoint rollback ran prover work: {repr (← nestedRuns.get)}"
            Lean.Elab.Command.liftCoreM <|
              VersoRosetta.projectLiveRequest (mkNestedReq "n-after" "nested_retry_direct\n") Lean.Syntax.missing
            let runsRoll ← nestedRuns.get
            unless runsRoll.size == 1 &&
                runsRoll[0]!.contains "nested_retry_direct" &&
                !runsRoll[0]!.contains "nested_before" &&
                !runsRoll[0]!.contains "nested_after" do
              Lean.throwError m!"nested dead-savepoint retry leaked rolled-back work: {repr runsRoll}"
        -- (j) Non-live fast path: when `rosetta.live = false`, `withDeferredLiveProjections` runs `action`
        -- directly without starting provers or mutating `deferredLiveExt`.
        let countBeforeInert := (← proverRuns.get).size
        let rInert? ← Lean.Elab.Command.liftCoreM <|
          Lean.withOptions (fun o => VersoRosetta.rosetta.live.set o false) do
            VersoRosetta.withDeferredLiveProjections do
              VersoRosetta.projectLiveRequest (mkTxReq "inert-k" "inert_never_runs\n") Lean.Syntax.missing
              return some (42 : Nat)
        unless rInert? == some 42 && (← proverRuns.get).size == countBeforeInert do
          Lean.throwError m!"non-live withDeferredLiveProjections mismatch: res={repr rInert?}, runs={repr (← proverRuns.get)}"
      let (_, stTxMock) ← (actTxMock.run txCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let txMockWarns ← stTxMock.messages.toList.filterMapM fun m => do
        if m.severity == .warning || m.severity == .error then
          let t ← m.data.toString
          -- Ignore expected `from-` diagnostic from ws_tag mock; reject any Rosetta conflict/failure warning.
          if t.contains "conflicting" || t.contains "live analysis failed:" then
            return some t
        return none
      unless txMockWarns.isEmpty do
        Lean.throwError m!"withDeferredLiveProjections mock tests emitted unexpected warnings: {repr txMockWarns}"

    -- 5. Single-cache opaque `AnalysisId` identity:
    --    (a) Alternating focus-only prefixes (`A, B, A, B`) within the same live session
    --        share one `AnalysisId` (with fresh publication `generation` on non-cached focus miss)
    --        so live hover stays valid across all four passes.
    --    (b) Equal composed overlay text with differing placements/keys, differing `providerKey`,
    --        uncached dynamic providers (`providerCacheKey? := none`), re-registration, or session
    --        close/restart ALWAYS allocates distinct `AnalysisId`s and never cross-matches.
    --    (c) A rolled-back nested deferred prefix creates zero cache entries / zero `AnalysisId`,
    --        and a subsequent commit with identical keys and different text allocates a fresh ID.
    IO.FS.withTempDir fun idTmp => do
      let idDir ← IO.FS.realPath idTmp
      let idFileMap := Lean.FileMap.ofString "alpha\nbeta\n"
      let idCmdCtx : Lean.Elab.Command.Context := {
        fileName := "<analysis-id>", fileMap := idFileMap, snap? := none, cancelTk? := none }
      let mkIdReq (ctx key text : String) : Rosetta.Request := {
        context := ctx, key, kind := .code, text
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩] }
      -- (a) A, B, A, B focus-only prefix preservation.
      let abRuns ← IO.mkRef (0 : Nat)
      let actAB : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "id-ab" <|
          LiveContextConfig.ofProfile (pure <|
            TestSupport.mockProfile "id-ab" "mock" "ws_tag" mockLsp idDir
              (onText? := some fun _ => abRuns.modify (· + 1)))
        let reqA := mkIdReq "id-ab" "A" "alpha\n"
        let reqB := mkIdReq "id-ab" "B" "beta\n"
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest reqA Lean.Syntax.missing
        let some idOnlyA := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-ab"
          | Lean.throwError "missing AnalysisId after [A]"
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest reqB Lean.Syntax.missing
        let some idAB_B1 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-ab"
          | Lean.throwError "missing AnalysisId after [A, B] focus B"
        let some (actIdB1, genB1) ← VersoRosetta.Internal.liveActiveOverlayIds? "id-ab"
          | Lean.throwError "missing ActiveOverlay after [A, B] focus B"
        unless idAB_B1 != idOnlyA && actIdB1 == idAB_B1 do
          Lean.throwError m!"[A, B] did not allocate distinct AnalysisId from [A]: onlyA={repr idOnlyA}, ab={repr idAB_B1}, active={repr actIdB1}"
        -- Focus A on identical prefix [A, B] (cache miss on focusKey -> reuses idAB_B1 with fresh generation).
        Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest reqA Lean.Syntax.missing
        let some idAB_A1 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-ab"
          | Lean.throwError "missing AnalysisId after [A, B] focus A (1)"
        let some (actIdA1, genA1) ← VersoRosetta.Internal.liveActiveOverlayIds? "id-ab"
          | Lean.throwError "missing ActiveOverlay after [A, B] focus A (1)"
        unless idAB_A1 == idAB_B1 && actIdA1 == idAB_B1 && genA1 != genB1 do
          Lean.throwError m!"focus A on [A, B] failed to share AnalysisId or advance generation: b1={repr (idAB_B1, genB1)}, a1={repr (idAB_A1, actIdA1, genA1)}"
        let runsBeforeHits ← abRuns.get
        -- Alternating focus B -> A -> B all hit cache and retain identical AnalysisId matching ActiveOverlay.
        for req in #[reqB, reqA, reqB] do
          Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing
          let some idCur := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-ab"
            | Lean.throwError "missing AnalysisId during A/B/A/B cache hits"
          let some (actIdCur, _) ← VersoRosetta.Internal.liveActiveOverlayIds? "id-ab"
            | Lean.throwError "missing ActiveOverlay during A/B/A/B cache hits"
          unless idCur == idAB_B1 && actIdCur == idAB_B1 do
            Lean.throwError m!"A/B/A/B cache hit broke AnalysisId match: cur={repr idCur}, active={repr actIdCur}, expected={repr idAB_B1}"
        unless (← abRuns.get) == runsBeforeHits do
          Lean.throwError m!"A/B/A/B cache hits unexpectedly re-ran prover (before={runsBeforeHits}, after={← abRuns.get})"
      let (_, stAB) ← (actAB.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let abErrs ← stAB.messages.toList.filterMapM fun m => do
        if m.severity == .warning || m.severity == .error then
          let t ← m.data.toString
          if t.contains "conflicting" || t.contains "live analysis failed:" then return some t
        return none
      unless abErrs.isEmpty do
        Lean.throwError m!"A/B/A/B AnalysisId test emitted unexpected messages: {repr abErrs}"
      -- (b) Negative non-reuse on equal composed overlay text across placements/keys, provider keys,
      -- uncached dynamic providers (`none`), re-registration, and session restart.
      let provKeyRef ← IO.mkRef (some "v1" : Option String)
      let mkDynCfg (ctx : String) : LiveContextConfig := {
        resolve := do
          let pk? ← provKeyRef.get
          return (TestSupport.mockProfile ctx "mock" "ws_tag" mockLsp idDir, pk?) }
      -- (b1) Equal composed overlay text with different placements/keys within the EXACT SAME
      -- registration and warm live session must still allocate strictly distinct `AnalysisId`s.
      let negPlaceTexts ← IO.mkRef (#[] : Array String)
      let actRegPlace : Lean.Elab.Command.CommandElabM Unit :=
        VersoRosetta.registerLiveContext "id-neg-place" {
          resolve := do
            let pk? ← provKeyRef.get
            return (TestSupport.mockProfile "id-neg-place" "mock" "ws_tag" mockLsp idDir
              (onText? := some fun t => negPlaceTexts.modify (·.push t)), pk?) }
      let (_, stRegPlace) ← (actRegPlace.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      let runInSharedReg (reqs : Array Rosetta.Request) :
          Lean.Elab.Command.CommandElabM Nat := do
        let act : Lean.Elab.Command.CommandElabM Unit := do
          for r in reqs do
            Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest r Lean.Syntax.missing
        let (_, st) ← (act.run idCmdCtx).run (Lean.Elab.Command.mkState stRegPlace.env {} liveServerOpts)
        let some id := VersoRosetta.Internal.livePrefixAnalysisId? st.env "id-neg-place"
          | Lean.throwError m!"missing AnalysisId for id-neg-place: {repr (← st.messages.toList.mapM (·.data.toString))}"
        return id
      let mkTwoLine (key text : String) : Rosetta.Request := {
        context := "id-neg-place", key, kind := .code, text
        origins := #[⟨"authored:///<editor>", 0, 0⟩, ⟨"authored:///<editor>", 1, 0⟩, ⟨"authored:///<editor>", 2, 0⟩] }
      let mkOneLineNoLf (key text : String) : Rosetta.Request := {
        context := "id-neg-place", key, kind := .code, text
        origins := #[⟨"authored:///<editor>", 0, 0⟩] }
      let idSingleK1 ← runInSharedReg #[mkTwoLine "k1" "alpha\nbeta\n"]
      let idSingleK2 ← runInSharedReg #[mkTwoLine "k2" "alpha\nbeta\n"]
      -- `compose` adds a separator newline between requests, so `"alpha"` + `"beta\n"`
      -- composes to the exact same overlay text as single-block `"alpha\nbeta\n"`.
      let idSplitK1K2 ← runInSharedReg #[mkOneLineNoLf "k1" "alpha", mkIdReq "id-neg-place" "k2" "beta\n"]
      let seenPlaceTexts ← negPlaceTexts.get
      unless idSingleK1 != idSingleK2 && idSingleK1 != idSplitK1K2 && idSingleK2 != idSplitK1K2 do
        Lean.throwError m!"equal composed text with different placements reused AnalysisId: k1={repr idSingleK1}, k2={repr idSingleK2}, split={repr idSplitK1K2}"
      -- Verify ALL THREE final overlays (k1, k2, and split [k1, k2]) had byte-for-byte identical
      -- composed overlay text yet still received strictly distinct AnalysisIds.
      let some splitFinalText := seenPlaceTexts.back?
        | Lean.throwError "missing captured overlay texts for id-neg-place"
      unless seenPlaceTexts.size == 4 && seenPlaceTexts[0]! == seenPlaceTexts[1]! &&
          seenPlaceTexts[0]! == splitFinalText do
        Lean.throwError m!"expected identical composed overlay text across k1, k2, and split [k1, k2], got: {repr seenPlaceTexts}"
      -- (b2) Different `providerCacheKey?` (`some "v1"` vs `some "v2"`) within the same session/registration.
      let actProvSwitch : Lean.Elab.Command.CommandElabM (Nat × Nat) := do
        VersoRosetta.registerLiveContext "id-neg-prov" (mkDynCfg "id-neg-prov")
        provKeyRef.set (some "v1")
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-prov" "k1" "alpha\n") Lean.Syntax.missing
        let some idV1 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-prov"
          | Lean.throwError "missing AnalysisId for v1"
        provKeyRef.set (some "v2")
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-prov" "k1" "alpha\n") Lean.Syntax.missing
        let some idV2 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-prov"
          | Lean.throwError "missing AnalysisId for v2"
        return (idV1, idV2)
      let ((idV1, idV2), _) ← (actProvSwitch.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless idV1 != idV2 do
        Lean.throwError m!"different providerCacheKey? reused AnalysisId: v1={repr idV1}, v2={repr idV2}"
      -- (b3) Uncached dynamic provider (`providerCacheKey? := none`) allocates a fresh ID on identical repeat.
      let actUncached : Lean.Elab.Command.CommandElabM (Nat × Nat) := do
        VersoRosetta.registerLiveContext "id-neg-uncached" (mkDynCfg "id-neg-uncached")
        provKeyRef.set none
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-uncached" "k1" "alpha\n") Lean.Syntax.missing
        let some idU1 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-uncached"
          | Lean.throwError "missing AnalysisId for uncached 1"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-uncached" "k1" "alpha\n") Lean.Syntax.missing
        let some idU2 := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-uncached"
          | Lean.throwError "missing AnalysisId for uncached 2"
        return (idU1, idU2)
      let ((idU1, idU2), _) ← (actUncached.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      unless idU1 != idU2 do
        Lean.throwError m!"uncached dynamic provider reused AnalysisId: u1={repr idU1}, u2={repr idU2}"
      -- (b4) Re-registration and session close/restart allocate fresh AnalysisIds.
      provKeyRef.set (some "v1")
      let actReregRestart : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "id-neg-rr" (mkDynCfg "id-neg-rr")
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-rr" "k1" "alpha\n") Lean.Syntax.missing
        let some idBefore := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-rr"
          | Lean.throwError "missing AnalysisId before re-registration"
        VersoRosetta.registerLiveContext "id-neg-rr" (mkDynCfg "id-neg-rr")
        unless (VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-rr").isNone do
          Lean.throwError "re-registration did not clear active AnalysisId in livePrefixExt"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-rr" "k1" "alpha\n") Lean.Syntax.missing
        let some idAfterRereg := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-rr"
          | Lean.throwError "missing AnalysisId after re-registration"
        unless idAfterRereg != idBefore do
          Lean.throwError m!"re-registration reused AnalysisId: before={repr idBefore}, after={repr idAfterRereg}"
        discard <| VersoRosetta.closeLiveSession "id-neg-rr"
        Lean.Elab.Command.liftCoreM <|
          VersoRosetta.projectLiveRequest (mkIdReq "id-neg-rr" "k1" "alpha\n") Lean.Syntax.missing
        let some idAfterRestart := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-neg-rr"
          | Lean.throwError "missing AnalysisId after session close/restart"
        unless idAfterRestart != idAfterRereg && idAfterRestart != idBefore do
          Lean.throwError m!"session close/restart reused AnalysisId: rereg={repr idAfterRereg}, restart={repr idAfterRestart}"
      discard <| (actReregRestart.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      -- (c) Rolled-back nested deferred prefix creates zero cache entries / zero AnalysisId;
      -- subsequent commit with identical keys and different text creates a single fresh entry.
      let actRollNoCache : Lean.Elab.Command.CommandElabM Unit := do
        VersoRosetta.registerLiveContext "id-tx-roll" (mkDynCfg "id-tx-roll")
        let rRoll? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkIdReq "id-tx-roll" "k1" "rolled_a\n") Lean.Syntax.missing
          discard <| VersoRosetta.withDeferredLiveProjections do
            VersoRosetta.projectLiveRequest (mkIdReq "id-tx-roll" "k2" "rolled_b\n") Lean.Syntax.missing
            return some ()
          return (none : Option Unit)
        unless rRoll?.isNone &&
            (VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-tx-roll").isNone &&
            (← VersoRosetta.Internal.liveSessionCacheSize "id-tx-roll") == 0 do
          Lean.throwError s!"rolled-back nested deferred prefix created cache entry or AnalysisId (cacheSize={← VersoRosetta.Internal.liveSessionCacheSize "id-tx-roll"})"
        let rCommit? ← Lean.Elab.Command.liftCoreM <| VersoRosetta.withDeferredLiveProjections do
          VersoRosetta.projectLiveRequest (mkIdReq "id-tx-roll" "k1" "committed_a\n") Lean.Syntax.missing
          VersoRosetta.projectLiveRequest (mkIdReq "id-tx-roll" "k2" "committed_b\n") Lean.Syntax.missing
          return some ()
        let some idCommitted := VersoRosetta.Internal.livePrefixAnalysisId? (← Lean.getEnv) "id-tx-roll"
          | Lean.throwError "missing AnalysisId after committed deferred prefix"
        let some (actCommitted, _) ← VersoRosetta.Internal.liveActiveOverlayIds? "id-tx-roll"
          | Lean.throwError "missing ActiveOverlay after committed deferred prefix"
        unless rCommit?.isSome && idCommitted == actCommitted &&
            (← VersoRosetta.Internal.liveSessionCacheSize "id-tx-roll") == 2 do
          Lean.throwError m!"committed deferred prefix cache/AnalysisId mismatch (id={repr idCommitted}, active={repr actCommitted}, cacheSize={← VersoRosetta.Internal.liveSessionCacheSize "id-tx-roll"})"
      discard <| (actRollNoCache.run idCmdCtx).run (Lean.Elab.Command.mkState env {} liveServerOpts)
      -- (d) Module visibility: ordinary `import VersoRosetta` must NOT expose `AnalysisId`,
      -- `liveSessionSlots`, `SessionSlot`, or `releaseSlot` under `Internal` or `SessionPrivate`.
      for probe in #[
          "open VersoRosetta.Internal\nexample : AnalysisId := ⟨0⟩",
          "open VersoRosetta.Internal\n#check liveSessionSlots",
          "open VersoRosetta.Internal\n#check SessionSlot",
          "open VersoRosetta.Internal\n#check releaseSlot",
          "open VersoRosetta.SessionPrivate\nexample : AnalysisId := ⟨0⟩",
          "open VersoRosetta.SessionPrivate\n#check liveSessionSlots",
          "open VersoRosetta.SessionPrivate\n#check liveSessionPool",
          "open VersoRosetta.SessionPrivate\n#check SessionSlot",
          "open VersoRosetta.SessionPrivate\n#check releaseSlot",
          "open VersoRosetta.SessionPrivate\n#check PendingRestore",
          "open VersoRosetta.SessionPrivate\n#check restoreCachedOverlay",
          "open VersoRosetta.SessionPrivate\n#check cancelPendingRestore"] do
        let (probeMsgs, _, _) ← elabOpts baseOpts probe
        unless probeMsgs.hasErrors do
          Lean.throwError m!"ordinary downstream consumer unexpectedly accessed private live session API:\n{probe}"
  finally
    let reports ← VersoRosetta.closeLiveSessions
    for (ctxName, report) in reports do
      unless report.complete do
        Lean.throwError m!"live session {ctxName} did not close cleanly: {repr report.errors}"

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

end VersoRosettaTests

open Lean Rosetta

namespace VersoRosettaTests

#docs (Genre.Manual) unicodeDocument "Unicode and indentation" :=
:::::::
* A nested code block:

  ```lspCode "unicode" (context := "unicode")
  😀sample <>&
    βeta
  ```
:::::::

#docs (Genre.Manual) shiftedUnicodeDocument "Unicode after editing prose" :=
:::::::
A new introduction adds lines before the unchanged code.

* A nested code block:

  ```lspCode "unicode" (context := "unicode")
  😀sample <>&
    βeta
  ```
:::::::

#docs (Genre.Manual) nestedFences "Code blocks after list and blockquote prefixes" :=
:::::::
- ```lspCode "ul" (context := "demo")
  ul1
  ```

1. ```lspCode "ol" (context := "demo")
   ol1
   ```

> ```lspCode "bq" (context := "demo")
  bq1
  ```

>```lspCode "bq-tight" (context := "demo")
 bq2
 ```
:::::::

#docs (Genre.Manual) referenceOrigins "Exact reference origins" :=
:::::::
😀 {lspRef (context := "isabelle")}[`\<forall> "β"`].
😀 {lspRef "fact" (context := "isabelle")}[`HOL.if_True`].
😀 {lspRef "plain" (context := "isabelle")}[λstep].
😀 {lspRef (context := "isabelle")}[`` β`tail ``].
😀 {lspRef "bracketless" (context := "isabelle")}`step`.
:::::::

open TestSupport (check)

private def checkOrigins (path : System.FilePath) (request : Request) : IO Unit := do
  let text ← IO.ofExcept request.checkedSourceIndex
  let source := SourceIndex.ofString (← IO.FS.readFile path)
  let uri := System.Uri.pathToUri path
  for line in [:text.lineCount] do
    let origin := request.origins[line]!
    check (origin.uri == uri) s!"expected authored origin {uri}, got {origin.uri}"
    let lineText := text.lineByteRange? line |>.map fun (start, stop) =>
      String.Pos.Raw.extract request.text ⟨start⟩ ⟨stop⟩
    let some lineText := lineText | throw <| IO.userError "missing request line"
    let some (start, stop) := source.byteRange? {
      start := ⟨origin.line, origin.character⟩
      «end» := ⟨origin.line, origin.character + lineText.utf16Length⟩ }
      | throw <| IO.userError "authored origin is outside its source"
    check (String.Pos.Raw.extract source.text ⟨start⟩ ⟨stop⟩ == lineText)
      "deindentation lost an exact authored line"

private def rejects (messageStart : String) : Except String α → Bool
  | .error message => message.startsWith messageStart
  | .ok _ => false

private def validationChecks : IO Unit := IO.FS.withTempDir fun temporary => do
  let root ← IO.FS.realPath temporary
  let emptyBundle : Bundle := { requests := #[], contexts := #[] }
  let pending : PendingRequest := {
    key := "fixture", context := "demo", kind := .code, text := "code"
    source? := some { module := `Nested.Book, contentHash := sourceContentHash "code" }
    lineStarts := "0:0" }
  let part (request : PendingRequest) := { document.toPart with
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
  let conflictingPart := { document.toPart with content := #[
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

def checkCompiledOrigins (sourceRoot : System.FilePath) : IO Unit := do
  for (relative, part) in #[("tests/VersoRosettaTests.lean", document.toPart),
      ("tests/VersoRosettaTests.lean", unicodeDocument.toPart),
      ("tests/VersoRosettaTests.lean", nestedFences.toPart),
      ("tests/VersoRosettaTests.lean", referenceOrigins.toPart),
      ("examples/RosettaWorkflow.lean", RosettaWorkflow.document)] do
    let dirs := #[sourceRoot / "tests", sourceRoot / "examples"]
    let resolveSource ← IO.ofExcept (← (resolveModuleSources dirs part).run)
    let requests ← IO.ofExcept <| collect resolveSource part
    check (!requests.isEmpty) "compiled Manual should contain requests"
    for request in requests do
      checkOrigins (sourceRoot / relative) request
  IO.println s!"Checked compiled origins under {System.Uri.pathToUri sourceRoot}"

private def referenceOriginChecks (root : System.FilePath) : IO Unit := do
  let part := referenceOrigins.toPart
  let resolveSource ← WorkflowSupport.sourceResolver #[root / "tests"] part
  let requests ← IO.ofExcept (collect resolveSource part)
  check (requests.map (·.text) == #["\\<forall> \"β\"", "HOL.if_True", "λstep", "β`tail", "step"])
    "reference body lost escapes, quotes, Unicode, or a literal backtick"
  for request in requests do
    checkOrigins (root / "tests/VersoRosettaTests.lean") request
  let nestedResolver ← WorkflowSupport.sourceResolver #[root / "tests"] nestedFences.toPart
  let nestedRequests ← IO.ofExcept (collect nestedResolver nestedFences.toPart)
  check (nestedRequests.map (·.text) == #["ul1\n", "ol1\n", "bq1\n", "bq2\n"])
    "nested list/blockquote code blocks did not resolve and verify on disk"

private def snapshotHtmlChecks : IO Unit := do
  let extent : Lsp.Range := ⟨⟨1, 0⟩, ⟨1, 3⟩⟩
  let snapshot : SourceSnapshot := {
    uri := "file:///workspace/sample.cpp", range := ⟨⟨8, 2⟩, ⟨9, 3⟩⟩, text := "😀\nfoo", languageId := "cpp"
    tokens := .ok #[{ range := extent, tokenType := "function", modifiers := #[] }]
    diagnostics := #[{ range := extent, message := "sample warning in /home/alice/proj/sample.cpp:10", severity? := some .error }]
    queries := #[{ range := extent, hover := .ok (some ⟨"plaintext", "type <info> at /home/alice/proj/sample.cpp:10"⟩), definitions := .ok #[] }] }
  IO.ofExcept snapshot.validate
  let (html, state) := ((snapshotHtml (g := Genre.Manual) snapshot #[("id", "sample")]).run {
    linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
  let rendered := html.render
  for expected in #["id=\"sample\"", "class=\"lsp-panel\"", "lsp-function lsp-error",
      "data-verso-hover=\"0\"", "sample warning in sample.cpp:10 (line 10)"] do
    check ((rendered.splitOn expected).length > 1) s!"snapshot panel lost {expected}: {rendered}"
  check (!rendered.contains "/home/alice/") s!"snapshotHtml leaked host path: {rendered}"
  let hoverRendered := (state.dedup.get? 0).map Html.render |>.getD ""
  check (hoverRendered.contains "type &lt;info&gt; at sample.cpp:10" && !hoverRendered.contains "/home/alice/")
    s!"snapshot hover did not escape and sanitize host path: {hoverRendered}"
  let failedSnapshot : SourceSnapshot := {
    snapshot with
    tokens := .failed "token error in /home/alice/proj/sample.cpp:2"
    queries := #[{
      range := extent
      hover := .failed "hover error in file:///home/alice/proj/sample.cpp"
      definitions := .failed "def error in C:\\Users\\alice\\sample.cpp:4" }] }
  let (failedHtml, failedState) := ((snapshotHtml (g := Genre.Manual) failedSnapshot).run {
    linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
  let failedRendered := failedHtml.render
  let failedHover := (failedState.dedup.get? 0).map Html.render |>.getD ""
  check (failedRendered.contains "Highlighting failed: token error in sample.cpp:2" &&
      !failedRendered.contains "/home/alice/")
    s!"snapshotHtml did not sanitize token failure: {failedRendered}"
  check (failedHover.contains "Hover unavailable: hover error in sample.cpp" &&
      failedHover.contains "Definition lookup failed: def error in sample.cpp:4" &&
      !failedHover.contains "/home/alice/" && !failedHover.contains "Users\\alice")
    s!"snapshotHtml did not sanitize hover/definition failures: {failedHover}"

private def hoverRenderingChecks : IO Unit := do
  let extent : Lsp.Range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩
  let target : DefinitionTarget := {
    uri := "file:///workspace/target.cpp", range := extent, selectionRange := extent }
  let query : QuerySnapshot := {
    range := extent, hover := .ok none, definitions := .ok #[target], localTargets := #["body"] }
  let request : Request := {
    key := "ref", context := "demo", kind := .reference, text := "foo", origins := #[⟨"file:///book", 0, 0⟩] }
  let snapshot (query : QuerySnapshot) : RequestSnapshot := {
    key := request.key, context := request.context, kind := request.kind, text := request.text
    languageId := "cpp", tokens := .ok #[], diagnostics := #[], queries := #[query] }
  let source (query : QuerySnapshot) : SourceSnapshot := {
    uri := "file:///workspace/source.cpp", range := extent, text := request.text, languageId := "cpp"
    tokens := .ok #[], diagnostics := #[], queries := #[{ query with localTargets := #[] }] }
  let render (action : Code.HighlightHtmlM Genre.Manual Html) : String × String :=
    let (html, state) := (action.run {
      linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
    (html.render, (state.dedup.get? 0).map Html.render |>.getD "")
  let code (query : QuerySnapshot) := render (codeHtml request.text (some (snapshot query)))
  let reference (query : QuerySnapshot) := render (referenceHtml request.text (some (snapshot query)))
  let markdown := "```cpp\n<script>alert(1)</script>&\n```\n\n---\n\n" ++
    "Docs for `foo` and <script>alert(1)</script>&.\n\n***\n\nUnmatched ` tick."
  let markdownQuery := { query with hover := .ok (some ⟨"markdown", markdown⟩) }
  let (html, tooltip) := code markdownQuery
  check (html.contains "data-verso-hover") "the rendered Markdown hover is unreachable"
  for expected in #[
      "<div class=\"lsp-hover\">",
      "<pre><code>&lt;script&gt;alert(1)&lt;/script&gt;&amp;</code></pre>",
      "<hr/>", "<p>Docs for <code>foo</code>",
      "Docs for <code>foo</code> and &lt;script&gt;alert(1)&lt;/script&gt;&amp;.",
      "Unmatched ` tick."] do
    check (tooltip.contains expected) s!"Markdown hover lost {expected}: {tooltip}"
  check (!tooltip.contains "<script>" && !tooltip.contains "Definition found" &&
      !(reference markdownQuery).2.contains "Definition found")
    "Markdown hover emitted unescaped HTML or an unnecessary definition footer"
  let inlineTriple := (code { query with hover := .ok (some ⟨"markdown", "```foo```"⟩) }).2
  check (inlineTriple.contains "<code>foo</code>" && !inlineTriple.contains "<pre>")
    s!"one-line triple-backtick code span lost content: {inlineTriple}"
  let fourTicks := "````markdown\n```rust\n<script>1</script>\n```\n````\n\ntrailing prose with ``a ` b``"
  let nestedTooltip := (code { query with hover := .ok (some ⟨"markdown", fourTicks⟩) }).2
  for expected in #[
      "<pre><code>```rust\n&lt;script&gt;1&lt;/script&gt;\n```</code></pre>",
      "<p>trailing prose with <code>a ` b</code></p>"] do
    check (nestedTooltip.contains expected) s!"four-backtick Markdown fence lost {expected}: {nestedTooltip}"
  check (!nestedTooltip.contains "<script>") "four-backtick Markdown fence emitted unescaped HTML"
  let indentedFence := "```text\n    ```\n```\n\ntrailing paragraph"
  let indentedTooltip := (code { query with hover := .ok (some ⟨"markdown", indentedFence⟩) }).2
  for expected in #[
      "<pre><code>    ```</code></pre>",
      "<p>trailing paragraph</p>"] do
    check (indentedTooltip.contains expected) s!"indented backtick line broke fenced hover ({expected}): {indentedTooltip}"
  let tabRule := (code { query with hover := .ok (some ⟨"markdown", "\t---"⟩) }).2
  check (tabRule.contains "<pre><code>---</code></pre>" && !tabRule.contains "<hr")
    s!"leading tab turned literal dashes into a horizontal rule: {tabRule}"
  let richMarkdown := "# Heading\n\n- *em* **strong** ~~del~~ &amp;\n- [click](javascript:alert(1)) ![alt](https://evil.invalid/x.png)\n\n3. third\n\n> quoted\n\n~~~rust\nfn f()\n~~~"
  let richTooltip := (code { query with hover := .ok (some ⟨"markdown", richMarkdown⟩) }).2
  for expected in #[
      "<p><strong>Heading</strong></p>",
      "<ul>",
      "<em>em</em> <strong>strong</strong> <del>del</del> &amp;",
      "<li>click alt</li>",
      "<ol start=\"3\"><li>third</li></ol>",
      "<blockquote><p>quoted</p></blockquote>",
      "<pre><code>fn f()</code></pre>"] do
    check (richTooltip.contains expected) s!"CommonMark hover lost {expected}: {richTooltip}"
  for forbidden in #["<h1", "<a ", "<img", "javascript:", "evil.invalid", "&amp;amp;"] do
    check (!richTooltip.contains forbidden) s!"CommonMark hover emitted forbidden markup {forbidden}: {richTooltip}"
  let headerOnlyTable := (code { query with hover := .ok (some ⟨"markdown", "| Col |\n| --- |\n"⟩) }).2
  check (headerOnlyTable.contains "<p>| Col |" && !headerOnlyTable.contains "<table")
    s!"header-only Markdown table did not render safely as text: {headerOnlyTable}"
  let nulHover := "```text\na\x00b\n```\n\ninline `c\x00d` and e\x00f"
  let nulTooltip := (code { query with hover := .ok (some ⟨"markdown", nulHover⟩) }).2
  for expected in #[
      "<pre><code>a\uFFFDb</code></pre>",
      "inline <code>c\uFFFDd</code> and e\uFFFDf"] do
    check (nulTooltip.contains expected) s!"NUL hover did not replace U+0000 with U+FFFD ({expected}): {nulTooltip}"
  -- Markdown hovers sanitize host paths in text, formatting, links, entities, and code leaves.
  let pathMarkdown :=
    "bold **/home/ana/project/F.lean**, strike ~~/home/ana/G.lean~~, under __/home/ana/H.lean__\n\n" ++
    "link [See https://docs.example/api](/home/ana/Secret.lean), entity &#x2f;home&#x2f;ana&#x2f;Ent.lean\n\n" ++
    "tight foo**file:///home/ana/Tight.lean** bar`/home/ana/Tight2.lean`, " ++
    "punct See `/home/ana/Punct.lean`.\n\n" ++
    "inline `in /home/ana/.cache/pkg~v2/src/Book.lean:7` and packages/__tests__/fixtures/example.rs\n\n" ++
    "split /home[/alice](https://docs.example)/Book.lean:12, /home/**alice**/Other.lean:9, and /home/alice/**Keep.lean**:12\n\n" ++
    "encoded file:///home%2Falice%2FBook.lean\n\n" ++
    "```text\nat /home/ana/proj/Code.rs:9:2\n```"
  let pathTooltip := (code { query with hover := .ok (some ⟨"markdown", pathMarkdown⟩) }).2
  for expected in #[
      "<strong>F.lean</strong>",
      "<del>G.lean</del>",
      "<strong>H.lean</strong>",
      "link See https://docs.example/api, entity Ent.lean",
      "tight foo<strong>Tight.lean</strong> bar<code>Tight2.lean</code>, punct See <code>Punct.lean</code>.",
      "<code>in Book.lean:7</code>",
      "packages/<strong>tests</strong>/fixtures/example.rs",
      "<p>split Book.lean:12, Other.lean:9, and <strong>Keep.lean</strong>:12</p>",
      "<p>encoded Book.lean</p>",
      "<pre><code>at Code.rs:9:2</code></pre>"] do
    check (pathTooltip.contains expected) s!"Markdown hover sanitization lost {expected}: {pathTooltip}"
  check (!pathTooltip.contains "/home/ana/" && !pathTooltip.contains "/home/alice/" &&
      !pathTooltip.contains "home%2Falice" && !pathTooltip.contains "Secret.lean")
    s!"Markdown hover leaked host path: {pathTooltip}"
  -- Image-only / empty-link Markdown hovers produce no empty hover box.
  let emptyImgHover := (code { query with hover := .ok (some ⟨"markdown", "![](https://evil.invalid/x.png)"⟩) })
  check (!emptyImgHover.1.contains "data-verso-hover" && emptyImgHover.2.isEmpty)
    s!"image-only hover emitted empty hover box: {emptyImgHover}"
  for definitions in #[.ok #[target], .ok #[], .unsupported] do
    let query := { query with definitions }
    let (html, tooltip) := code query
    let (standalone, _) := render (snapshotHtml (source query))
    check (!html.contains "data-verso-hover" && tooltip.isEmpty && !standalone.contains "data-verso-hover")
      "code with no useful evidence rendered an empty hover"
  for (definitions, expected, showInCode) in #[
      (.ok #[target], "Definition found", false),
      (.ok #[], "Unresolved reference", false),
      (.unsupported, "Definition lookup unsupported", false),
      (.failed "offline", "Definition lookup failed: offline", true),
      (.ok #[target, { target with uri := "file:///other" }], "Multiple definition targets: 2", true)] do
    let query := { query with definitions }
    check ((reference query).2.contains expected && ((code query).2.contains expected) == showInCode)
      s!"incorrect hover footer for {expected}"
  let external (definition : DefinitionTarget) := if definition.uri == target.uri then some "/external" else none
  let localLink := fun key => if key == "body" then some "#body" else none
  let snapshot := some (snapshot query)
  for fallback in #[sourceHtml request.text snapshot (externalLink := external),
      referenceHtml request.text snapshot (externalLink := external),
      snapshotHtml (source query) (externalLink := external)] do
    check ((render fallback).1.contains "href=\"/external\"") "missing external definition link"
  for linked in #[sourceHtml request.text snapshot localLink external,
      referenceHtml request.text snapshot (localLink := localLink) (externalLink := external)] do
    let (html, _) := render linked
    check (html.contains "href=\"#body\"" && !html.contains "/external")
      "external definition link replaced the resolved local link"

private def sanitizationChecks : IO Unit := do
  for (input, expected) in #[
      ("at file:///home/alice/proj/Foo.thy:1149:3.", "at Foo.thy:1149:3."),
      ("see FILE:///C:/Users/alice/my%20file.rs#L10 and file:///home/alice/Outer.lean#L1:12:4",
       "see my file.rs and Outer.lean:12:4"),
      ("encoded file:///home%2Falice%2FBook.lean:7", "encoded Book.lean:7"),
      ("noncanonical file:%2Fhome%2Falice%2FF.lean and file:%5Chome%5Calice%5CG.lean",
       "noncanonical F.lean and G.lean"),
      ("star-dir /home/alice/one*secret/F.lean and file:///home/alice/one*secret/G.lean",
       "star-dir F.lean and G.lean"),
      ("glob packages/**/fixtures/example.rs and **/fixtures/example.rs and */fixtures/example.rs and **/fixtures/* and **/fixtures/** and **/fixtures/foo*",
       "glob packages/**/fixtures/example.rs and **/fixtures/example.rs and */fixtures/example.rs and **/fixtures/* and **/fixtures/** and **/fixtures/foo*"),
      ("dir file:///tmp/dir/", "dir <path>"),
      ("Open **/home/alice/Book.lean**, **/home/alice/Outer.lean**:12:4, **file:///home/alice/Outer.lean**:12#L1, **file:///home/alice/Outer.lean**#L1:12:4, **file:///home/alice/Outer.lean**?pattern=*:12:4, **file:///home/alice/Outer.lean**?pattern=**:12:4, **file:///home/alice/Outer.lean**?pattern=***:12:4, **file:///home/alice/Outer.lean**?pattern=**#more**:12:4, **file:///home/alice/Outer.lean**:12:4?pattern=**, **file:///home/alice/private/**?pattern=**:12:4, **file:///home/alice/private/**, **file:///home/alice/Outer.lean?raw=true**:12#L1, **file:///home/alice/Outer.lean**:12?raw=true#L1, **file:///home/alice/Inner.lean#L2**:12, __/home/alice/Book.lean__, ~~/home/alice/Strike.lean~~, and _/home/alice/my_dir/my~file.lean:4_.",
       "Open **Book.lean**, **Outer.lean**:12:4, **Outer.lean**:12, **Outer.lean**:12:4, **Outer.lean**:12:4, **Outer.lean**:12:4, **Outer.lean**:12:4, **Outer.lean**:12:4, **Outer.lean**:12:4, **<path>**:12:4, **<path>**, **Outer.lean**:12, **Outer.lean**:12, **Inner.lean**:12, __Book.lean__, ~~Strike.lean~~, and _my~file.lean:4_."),
      ("Open **/home/alice/Book.lean**! Check **/home/alice/Book.lean**? See **/home/alice/Book.lean**:12:4! And **/home/alice/Book.lean:12:4**! Also **file:///home/alice/Book.lean**! **file:///home/alice/Book.lean**? **file:///home/alice/Book.lean**:12:4! **file:///home/alice/Book.lean**:12:4? **file:///home/alice/Book.lean**?secret=1! **file:///home/alice/Book.lean?secret=1**! **file:///home/alice/Book.lean**#L1? **file:///home/alice/Book.lean**?!",
       "Open **Book.lean**! Check **Book.lean**? See **Book.lean**:12:4! And **Book.lean:12:4**! Also **Book.lean**! **Book.lean**? **Book.lean**:12:4! **Book.lean**:12:4? **Book.lean**! **Book.lean**! **Book.lean**? **Book.lean**?!"),
      ("keep home-relative Open ~/src/F.lean", "keep home-relative Open ~/src/F.lean"),
      ("in /home/alice/proj/Foo.thy:12:4 and /Users/bob/src/lib.rs", "in Foo.thy:12:4 and lib.rs"),
      ("error in \"/home/alice/my project/Foo.thy\":42.", "error in \"Foo.thy\":42."),
      ("from `/Users/bob/my dir/bar.rs:7`", "from `bar.rs:7`"),
      ("curly “/home/ana/my dir/F.lean” and ‘/home/ana/G.lean’ and «/home/ana/H.lean»",
       "curly “F.lean” and ‘G.lean’ and «H.lean»"),
      ("tilde-dir /home/ana/.cache/pkg~v2/src/Book.lean",
       "tilde-dir Book.lean"),
      ("relative packages/__tests__/fixtures/example.rs",
       "relative packages/__tests__/fixtures/example.rs"),
      ("hash \"/tmp/α#β.lean:12:4\" and url https://docs.example/~alice/api?next=/a/b#ref",
       "hash \"α#β.lean:12:4\" and url https://docs.example/~alice/api?next=/a/b#ref"),
      ("semi https://docs.example/api;version=1?next=/a/b#ref; /home/ana/F.lean",
       "semi https://docs.example/api;version=1?next=/a/b#ref; F.lean"),
      ("ipv6 https://[::1]/docs?next=/a/b#ref and comma https://docs.example/api?fields=x,y&next=/a/b#ref, /home/ana/G.lean",
       "ipv6 https://[::1]/docs?next=/a/b#ref and comma https://docs.example/api?fields=x,y&next=/a/b#ref, G.lean"),
      ("link [See https://docs.example/api](/home/ana/F.lean) and (see https://docs.example/api(1))",
       "link [See https://docs.example/api](F.lean) and (see https://docs.example/api(1))"),
      ("win C:\\Users\\alice\\proj\\foo.rs:10 and D:/work/bar.c", "win foo.rs:10 and bar.c"),
      ("unc \\\\fileserver\\share\\dir\\foo.rs, //buildserver/teamshare/private/Project.thy:8, and //buildserver/teamshare",
       "unc foo.rs, Project.thy:8, and teamshare"),
      ("keep \\<forall> \\\\<open> https://example.com/a/b/c src/lib.rs a / b // note //nospace /* x */ </p> 😀😀",
       "keep \\<forall> \\\\<open> https://example.com/a/b/c src/lib.rs a / b // note //nospace /* x */ </p> 😀😀")] do
    let actual := sanitizeDiagnosticText input
    check (actual == expected) s!"sanitizeDiagnosticText mismatch:\n  input:    {repr input}\n  expected: {repr expected}\n  actual:   {repr actual}"
  -- Repeated unclosed curly quotes on one line must run in linear time.
  let manyUnclosed := String.join (List.replicate 4000 "“/home/a/b.rs ")
  let cleanedUnclosed := sanitizeDiagnosticText manyUnclosed
  check (cleanedUnclosed == String.join (List.replicate 4000 "“b.rs "))
    "sanitizeDiagnosticText failed on repeated unclosed curly-quoted paths"
  -- Repeated delimiter-only and delimiter-prefix link labels must sanitize in linear time.
  let manyStarLabels := String.join (List.replicate 4000 "[\\*](x)")
  let starDoc := Internal.sanitizeHoverMarkdown? manyStarLabels
  check (starDoc == some (String.join (List.replicate 4000 "\\*")))
    "sanitizeHoverMarkdown? failed on repeated escaped-star link labels"
  let manyStarPathLabels := String.join (List.replicate 4000 "[\\*/a](x)")
  let starPathDoc := Internal.sanitizeHoverMarkdown? manyStarPathLabels
  check (starPathDoc == some (String.join (List.replicate 4000 "\\*/a")))
    "sanitizeHoverMarkdown? failed on repeated escaped-star-path link labels"
  let extent : Lsp.Range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩
  let source : SourceSnapshot := {
    uri := "file:///home/alice/proj/sample.rs", range := extent, text := "foo", languageId := "rust"
    tokens := .failed "failed at /home/alice/proj/sample.rs:1"
    diagnostics := #[{ range := extent, message := "error in /home/alice/proj/sample.rs:1:2" }]
    queries := #[{
      range := extent
      hover := .ok (some ⟨"markdown", "defined in `/home/alice/proj/sample.rs:1`"⟩)
      definitions := .failed "lookup failed in file:///home/alice/proj/sample.rs" }] }
  let cleaned := sanitizeSourceSnapshot source
  check (cleaned.uri == source.uri) "sanitizeSourceSnapshot should preserve structured URI"
  check (cleaned.tokens matches .failed "failed at sample.rs:1") "sanitizeSourceSnapshot missed token failure"
  check (cleaned.diagnostics[0]?.any (·.message == "error in sample.rs:1:2")) "sanitizeSourceSnapshot missed diagnostic"
  check (cleaned.queries[0]?.any fun q => match q.hover, q.definitions with
    | .ok (some h), .failed defErr => h.text == "defined in `sample.rs:1`" && defErr == "lookup failed in sample.rs"
    | _, _ => false) "sanitizeSourceSnapshot missed query hover or definition error"
  let req : Request := {
    key := "k", context := "demo", kind := .code, text := "foo"
    origins := #[⟨"file:///home/alice/proj/Book.lean", 0, 0⟩] }
  let defTarget : DefinitionTarget := {
    uri := "file:///home/alice/proj/def.rs", range := extent, selectionRange := extent }
  let relatedLoc : Lsp.Location := { uri := "file:///home/alice/B.lean", range := extent }
  let rawBundle : Bundle := {
    contexts := #[{
      key := "demo", languageId := "rust", diagnosticCoverage := "full from /home/alice/proj/Cargo.toml", completion := .null
      generatedDiagnostics := #[{
        range := extent, message := "ctx at /home/alice/proj/env.rs:5"
        relatedInformation? := some #[{ location := relatedLoc, message := "related ctx /home/alice/C.lean:2" }] }] }]
    requests := #[{
      key := req.key, context := req.context, kind := req.kind, text := req.text
      languageId := "rust"
      tokens := .failed "tok at /home/alice/proj/sample.rs:1"
      diagnostics := #[{
        range := extent, message := "diag at /home/alice/proj/sample.rs:2"
        relatedInformation? := some #[{ location := relatedLoc, message := "see /home/alice/B.lean:7" }] }]
      queries := #[{
        range := extent
        hover := .ok (some ⟨"markdown",
          "Opened **/home/alice/Book.lean**, __/home/alice/Under.lean__, ~~/home/alice/Strike~v2.lean~~, file:///home%2Falice%2FEnc.lean, /home[/alice](https://docs.example)/Split.lean:12, packages/__tests__/fixtures/example.rs, and [See docs](/home/alice/Secret.lean)"⟩)
        definitions := .ok #[defTarget] }] }]
    excerpts := #[{
      key := "ex-sample", context := "demo", target := .file "sample.rs" (some extent)
      snapshot := source }] }
  let cleanBundle := sanitizeBundle rawBundle
  let serialized ← IO.ofExcept cleanBundle.toJsonString
  check (!serialized.contains "origins" && !serialized.contains "file:///home/alice/proj/Book.lean")
    "saved bundle rev 3 should not embed authored origins"
  check (serialized.contains "**Book.lean**" && serialized.contains "**Under.lean**" &&
      serialized.contains "Strike\\\\~v2.lean" && serialized.contains "Enc.lean" &&
      serialized.contains "Split.lean:12" && serialized.contains "packages/**tests**/fixtures/example.rs" &&
      !serialized.contains "home%2Falice" && !serialized.contains "docs.example" &&
      !serialized.contains "/home/alice/Under.lean" && !serialized.contains "/home/alice/Strike~v2.lean" &&
      !serialized.contains "Secret.lean")
    s!"sanitizeBundle leaked emphasized/split/encoded hover path in serialized JSON: {serialized}"
  -- End-to-end sanitized bundle replay: sanitizeBundle -> JSON -> parseJson -> codeHtml.
  let replayedBundle ← IO.ofExcept (Bundle.parseJson serialized)
  let (_, replayState) := ((codeHtml (g := Genre.Manual) req.text replayedBundle.requests[0]?).run {
    linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
  let replayedTooltip := (replayState.dedup.get? 0).map Html.render |>.getD ""
  check (replayedTooltip.contains "Split.lean:12" &&
      replayedTooltip.contains "<del>Strike~v2.lean</del>" &&
      replayedTooltip.contains "packages/<strong>tests</strong>/fixtures/example.rs" &&
      !replayedTooltip.contains "docs.example" && !replayedTooltip.contains "/home" &&
      !replayedTooltip.contains "Secret.lean")
    s!"sanitized bundle replay leaked link/path in codeHtml: {replayedTooltip}"
  -- Direct rendering and sanitized bundle replay must produce identical HTML across edge cases.
  let deepOpen := String.join (List.replicate 30 "*")
  for hoverMd in #[
      "`Nat.`[](/private/doc)`add`",
      "\\---",
      "[1. item](https://evil.example)",
      "Use \\[guide\\](https://docs.example) literally",
      "spaces ` ` and padded `  a  ` and tick `` ` ``",
      "entities &amp;lt; and literal \\*star\\* and \\~tilde\\~",
      "\\- not a list\n\n3\\. not ordered\n\n\\# not header\n\npara\n\\===",
      "_one_*two* and _a_**b** and **c**_d_ and `a`[](/x)`b`",
      "_open_*/home/alice/Book.lean* and `open`[](/x)`/home/alice/Code.lean`",
      "[open](https://docs.example)[/home/alice/Book.lean](file:///home/alice/Book.lean)",
      "[https://docs.example](https://docs.example)[/home/alice/Book.lean](file:///home/alice/Book.lean)",
      "[https://docs.example](https://docs.example)/home/alice/Book.lean",
      "Use **&#32;Book** and **&nbsp;Book** and **&#12;Book** and **End&#32;** and soft&#32;&#32;\nbreak and hard&#32;&#32;  \nbreak and end&#32;&#32;",
      "- one\n\n+ two\n\n1. _one_\n\n1) _one again_",
      "- a\n\n# ![](https://evil.example/x.png)\n\n- b",
      "- ![](https://evil.example/x.png)\n\n- only",
      "- > first\n  # ![](https://evil.example/x.png)\n  > second",
      "- > first\n  # ![](https://evil.example/x.png)\n  > second\n- plain",
      "- > # Header\n  paragraph\n- next",
      "- first\n  # ![](https://evil.example/x.png)\n  second",
      "- first\n  # ![](https://evil.example/x.png)\n  ---",
      "foo&#10;&#10;bar",
      "999999999. first\n999999999. second",
      "/home/alice/one*secret/F.lean and packages/**/fixtures/example.rs",
      "/home/alice/one*secret/F.lean and file:///home/alice/one*secret/G.lean",
      "file:///home/alice/one*secret/G.lean and `**/fixtures/example.rs` and `**/fixtures/*` and `**/fixtures/**`",
      "file:///home/alice/**Book.lean**:12 and file:///home/alice/`Code.lean`:12 and file:///home/alice/**Frag.lean**:12#L1 and file:///home/alice/**Book%20Name.lean**:12 and file:///home/alice/`Code%20Name.lean`:12 and file:///home/alice/Book%20`Name.lean`:12 and file:///home/alice/Book%20`%4Eame.lean`:12 and `**/home/alice/Outer.lean**:12` and `**file:///home/alice/Outer.lean**:12#L1` and `**file:///home/alice/Outer.lean?raw=true**:12#L1`",
      "**file:///home/alice/Book%2E**suffix and A[*'x'*](x)B and A[~~file:///home/alice/Book%2E~~](x)B and **file:///home/alice/Outer.lean?raw=true**:12",
      "From `/Users/bob/my dir/bar.rs:7` and `C:\\Program Files\\My App\\foo.rs:10` and `file:///Users/bob/my dir/baz.rs?secret=1` and ``  /Users/bob/my dir/pad.rs:3  `` and `foo`/home/alice/Book.lean and `https://example.com/a/b`/home/alice/Book.lean",
      "`/tmp`/Book.lean:12 and `/home/alice`/Book.lean and `/home`[](/x)`/Book.lean` and `/home`[](/x)`/my dir/Book.lean` and [`/home`](https://docs.example)`/my dir/Book.lean` and [`path=`](https://docs.example)`/Users/Alice Smith/work/Book.lean:12` and `/Users/bob/my dir/`Book.lean:12",
      "&#32;&#32;&#32;&#32;indented\n\npara\n&#32;&#32;&#32;&#32;line2",
      "[https://docs.example/**v1**/api?next=/a/b](https://docs.example)",
      "/home/alice/**Book.lean**:12 and /home[/alice](https://docs.example)/Split.lean:9",
      "```/home/alice/lang\nat /home/alice/src/lib.rs:5\n```",
      deepOpen ++ "/home/alice/Deep.lean" ++ deepOpen,
      deepOpen ++ "plain text without paths" ++ deepOpen] do
    let b : Bundle := {
      contexts := #[{ key := "demo", languageId := "lean", diagnosticCoverage := "", completion := .null, generatedDiagnostics := #[] }]
      requests := #[{
        key := "replay-md", context := "demo", kind := .code, text := "foo", languageId := "lean"
        tokens := .ok #[], diagnostics := #[]
        queries := #[{
          range := extent, hover := .ok (some ⟨"markdown", hoverMd⟩), definitions := .ok #[] }] }] }
    let renderTip (snap? : Option RequestSnapshot) : String :=
      let (_, st) := ((codeHtml (g := Genre.Manual) "foo" snap?).run {
        linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
      (st.dedup.get? 0).map Html.render |>.getD ""
    let direct := renderTip b.requests[0]?
    let json ← IO.ofExcept (sanitizeBundle b).toJsonString
    let parsed ← IO.ofExcept (Bundle.parseJson json)
    let replayed := renderTip parsed.requests[0]?
    check (direct == replayed)
      s!"sanitizeBundle replay diverged from direct HTML:\n  input:    {repr hoverMd}\n  direct:   {repr direct}\n  replayed: {repr replayed}"
    check (!direct.contains "/home/alice/" && !replayed.contains "/home/alice/" &&
        !direct.contains "/tmp/" && !replayed.contains "/tmp/" &&
        !direct.contains "/home/" && !replayed.contains "/home/" &&
        !direct.contains "/Users/bob/" && !replayed.contains "/Users/bob/" &&
        !direct.contains "Alice Smith" && !replayed.contains "Alice Smith" &&
        !direct.contains "my dir" && !replayed.contains "my dir" &&
        !direct.contains "Program Files" && !replayed.contains "Program Files" &&
        !direct.contains "one*secret" && !replayed.contains "one*secret")
      s!"Markdown round-trip leaked host path for {repr hoverMd}"
  -- Formatted file: URI basenames preserve inline markup and drop fragments.
  let renderHoverHtml (hoverMd : String) : String :=
    let snap : RequestSnapshot := {
      key := "fmt-uri", context := "demo", kind := .code, text := "foo", languageId := "lean"
      tokens := .ok #[], diagnostics := #[]
      queries := #[{ range := extent, hover := .ok (some ⟨"markdown", hoverMd⟩), definitions := .ok #[] }] }
    let (_, st) := ((codeHtml (g := Genre.Manual) "foo" (some snap)).run {
      linkTargets := {}, traverseContext := {}, definitionIds := {}, options := {} }).run {}
    (st.dedup.get? 0).map Html.render |>.getD ""
  let fmtUriHtml := renderHoverHtml
    "file:///home/alice/**Book.lean**:12 and file:///home/alice/`Code.lean`:12 and file:///home/alice/**Frag.lean**:12#L1 and file:///home/alice/**Book%20Name.lean**:12 and file:///home/alice/`Code%20Name.lean`:12 and file:///home/alice/Book%20`Name.lean`:12 and file:///home/alice/Book%20`%4Eame.lean`:12"
  check (fmtUriHtml == "<div class=\"lsp-hover\"><p><strong>Book.lean</strong>:12 and <code>Code.lean</code>:12 and <strong>Frag.lean</strong>:12 and <strong>Book Name.lean</strong>:12 and <code>Code Name.lean</code>:12 and Book <code>Name.lean</code>:12 and Book <code>Name.lean</code>:12</p></div>")
    s!"formatted file: URI basename lost inline markup: {repr fmtUriHtml}"
  let outerLocCodeHtml := renderHoverHtml "`**/home/alice/Outer.lean**:12` and `Open **/home/alice/Book.lean**!` and `**file:///home/alice/Outer.lean**:12#L1` and `**file:///home/alice/Outer.lean?raw=true**:12#L1` and `**file:///home/alice/Outer.lean**#L1:12:4` and `**file:///home/alice/Outer.lean**?pattern=*:12:4` and `**file:///home/alice/Outer.lean**?pattern=**:12:4` and `**file:///home/alice/Outer.lean**?pattern=***:12:4` and `**file:///home/alice/Outer.lean**?pattern=**#more**:12:4` and `**file:///home/alice/Outer.lean**:12:4?pattern=**` and `**file:///home/alice/private/**?pattern=**:12:4` and `**file:///home/alice/private/**`"
  check (outerLocCodeHtml == "<div class=\"lsp-hover\"><p><code>**Outer.lean**:12</code> and <code>Open **Book.lean**!</code> and <code>**Outer.lean**:12</code> and <code>**Outer.lean**:12</code> and <code>**Outer.lean**:12:4</code> and <code>**Outer.lean**:12:4</code> and <code>**Outer.lean**:12:4</code> and <code>**Outer.lean**:12:4</code> and <code>**Outer.lean**:12:4</code> and <code>**Outer.lean**:12:4</code> and <code>**&lt;path&gt;**:12:4</code> and <code>**&lt;path&gt;**</code></p></div>")
    s!"code span emphasized path with outer :line/#fragment leaked host path: {repr outerLocCodeHtml}"
  let spacedCodeHtml := renderHoverHtml "`/Users/bob/my dir/bar.rs:7` and `C:\\Program Files\\My App\\foo.rs:10` and `file:///Users/bob/my dir/baz.rs?secret=1` and ``  /Users/bob/my dir/pad.rs:3  `` and `foo`/home/alice/Book.lean and `https://example.com/a/b`/home/alice/Book.lean"
  check (spacedCodeHtml == "<div class=\"lsp-hover\"><p><code>bar.rs:7</code> and <code>foo.rs:10</code> and <code>baz.rs</code> and <code> pad.rs:3 </code> and <code>foo</code>Book.lean and <code>https://example.com/a/b</code>Book.lean</p></div>")
    s!"code span path with spaces or adjacent boundary mismatch: {repr spacedCodeHtml}"
  let splitCodePathHtml := renderHoverHtml "`/tmp`/Book.lean:12 and `/home/alice`/Book.lean and `/home`[](/x)`/Book.lean` and `/home`[](/x)`/my dir/Book.lean` and [`/home`](https://docs.example)`/my dir/Book.lean` and [`path=`](https://docs.example)`/Users/Alice Smith/work/Book.lean:12` and `/Users/bob/my dir/`Book.lean:12"
  check (splitCodePathHtml == "<div class=\"lsp-hover\"><p>Book.lean:12 and Book.lean and <code>Book.lean</code> and <code>Book.lean</code> and <code>Book.lean</code> and <code>path=Book.lean:12</code> and Book.lean:12</p></div>")
    s!"split path crossing code-span boundary mismatch: {repr splitCodePathHtml}"
  -- Serialized bundle diagnostics must redact emphasized paths followed by punctuation.
  let punctDiagBundle : Bundle := {
    contexts := #[{ key := "demo", languageId := "lean", diagnosticCoverage := "", completion := .null, generatedDiagnostics := #[] }]
    requests := #[{
      key := "punct-diag", context := "demo", kind := .code, text := "foo", languageId := "lean"
      tokens := .ok #[]
      diagnostics := #[{
        range := extent
        message := "Open **/home/alice/Book.lean**! Check **file:///home/alice/Outer.lean**:12:4?" }]
      queries := #[] }] }
  let punctDiagJson ← IO.ofExcept (sanitizeBundle punctDiagBundle).toJsonString
  let punctDiagParsed ← IO.ofExcept (Bundle.parseJson punctDiagJson)
  check (punctDiagParsed.requests[0]?.bind (·.diagnostics[0]?) |>.any fun d =>
      d.message == "Open **Book.lean**! Check **Outer.lean**:12:4?")
    s!"serialized diagnostic with emphasized path + punctuation mismatch: {repr punctDiagJson}"
  let punctEmphHtml := renderHoverHtml "**file:///home/alice/Book%2E**suffix and A[*'x'*](x)B and A[~~file:///home/alice/Book%2E~~](x)B and **file:///home/alice/Outer.lean?raw=true**:12"
  check (punctEmphHtml == "<div class=\"lsp-hover\"><p><strong>Book.</strong>suffix and A<em>'x'</em>B and A<del>Book.</del>B and <strong>Outer.lean</strong>:12</p></div>")
    s!"punctuation-edged emphasis/strikethrough or URI metadata replay mismatch: {repr punctEmphHtml}"
  -- Repeated percent-encoded URIs and many-block hovers must scale linearly.
  let manyEncodedUris := String.join (List.replicate 4000 "file:///home/alice/Book%20Name.lean ")
  check (sanitizeDiagnosticText manyEncodedUris == String.join (List.replicate 4000 "Book Name.lean "))
    "sanitizeDiagnosticText failed on repeated percent-encoded file: URIs"
  let manyBlocks := String.intercalate "\n\n" (List.replicate 4000 "para")
  check (Internal.sanitizeHoverMarkdown? manyBlocks == some manyBlocks)
    "sanitizeHoverMarkdown? failed on many-block input"
  let bqHtml := renderHoverHtml "- > first\n  # ![](https://evil.example/x.png)\n  > second"
  check (bqHtml == "<div class=\"lsp-hover\"><ul><li><blockquote><p>first</p></blockquote><blockquote><p>second</p></blockquote></li></ul></div>")
    s!"tight list with dropped separator merged blockquotes: {repr bqHtml}"
  let tightBqHtml := renderHoverHtml "- > # Header\n  paragraph\n- next"
  check (tightBqHtml == "<div class=\"lsp-hover\"><ul><li><blockquote><p><strong>Header</strong></p></blockquote>paragraph</li><li>next</li></ul></div>")
    s!"tight list with heading blockquote was needlessly loosened: {repr tightBqHtml}"
  let globHtml := renderHoverHtml "`**/fixtures/example.rs` and `**/fixtures/*` and `**/fixtures/**`"
  check (globHtml == "<div class=\"lsp-hover\"><p><code>**/fixtures/example.rs</code> and <code>**/fixtures/*</code> and <code>**/fixtures/**</code></p></div>")
    s!"root-relative glob truncated in code span: {repr globHtml}"
  let twoStarPaths := renderHoverHtml "/home/alice/one*secret/F.lean and file:///home/alice/one*secret/G.lean"
  check (!twoStarPaths.contains "one*secret" && twoStarPaths.contains "F.lean" && twoStarPaths.contains "G.lean")
    s!"paired star-dir paths leaked secret segment: {repr twoStarPaths}"
  check (cleanBundle.excerpts[0]?.any fun ex =>
      ex.snapshot.uri == source.uri &&
      (ex.snapshot.tokens matches .failed "failed at sample.rs:1") &&
      ex.snapshot.diagnostics[0]?.any (·.message == "error in sample.rs:1:2") &&
      ex.snapshot.queries[0]?.any fun q => match q.hover with
        | .ok (some h) => h.text == "defined in `sample.rs:1`"
        | _ => false)
    "sanitizeBundle did not sanitize bundle.excerpts"
  -- Path-sanitized file: URI / definition location formatters.
  for (uri, line0, expected) in #[
      ("file:///home/alice/work/Nat.thy", 0, some "Nat.thy:1"),
      ("file://localhost/home/alice/Foo.lean", 41, some "Foo.lean:42"),
      ("file:/a/b/Bar.lean", 9, some "Bar.lean:10"),
      ("file:///home/alice/My%20File.lean?v=1#L12", 4, some "My File.lean:5"),
      ("file:///home/alice/dir%2Fsub%5Cevil.lean", 0, some "evil.lean:1"),
      ("file:///home/alice/%C3%A9.lean", 2, some "é.lean:3"),
      ("file:///home/alice/é.lean", 2, some "é.lean:3"),
      ("file:///home/alice/100%25.lean", 0, some "100%.lean:1"),
      ("file:///C:/Users/alice/Foo.lean", 7, some "Foo.lean:8"),
      ("file:///C%3A/Users/alice/Foo.lean", 7, some "Foo.lean:8"),
      ("file:///C:%5CUsers%5Calice%5CHOL.thy", 0, some "HOL.thy:1"),
      ("file://server/share/Foo.thy", 11, some "Foo.thy:12"),
      ("file://例/Foo.lean", 0, some "Foo.lean:1"),
      ("file:///home/alice/dir/", 0, none),
      ("file:///home/alice/foo%2F", 0, none),
      ("file:///home/alice/dir%2F..", 0, none),
      ("file:///home/alice/.", 0, none),
      ("file:///C%3A", 0, none),
      ("file:///C:Foo.lean", 0, none),
      ("file:///home/alice/a:b.lean", 0, none),
      ("file://server", 0, none),
      ("file:///home/alice/%FF.lean", 0, none),
      ("file:///home/alice/bad%00.lean", 0, none),
      ("file:///home/alice/bad%0A.lean", 0, none),
      ("file:///home/alice/bad%C2%85.lean", 0, none),
      ("file:///home/alice/bad\u0085.lean", 0, none),
      ("file:///home/alice/bad\u009f.lean", 0, none),
      ("authored:///<input>", 0, none),
      ("untitled:Scratch.lean", 0, none),
      ("https://example.com/a/b.lean", 0, none),
      ("/home/alice/Lib.lean", 5, none),
      ("C:\\Users\\alice\\Foo.lean", 3, none),
      ("\\\\server\\share\\dir\\Foo.thy", 11, none),
      ("", 0, none)] do
    let actual := formatUriLocation? uri line0
    check (actual == expected)
      s!"formatUriLocation? mismatch for {repr uri}: expected {repr expected}, got {repr actual}"
  let docCommentTarget : DefinitionTarget := {
    uri := "file:///home/alice/proj/Nat.lean"
    range := ⟨⟨10, 0⟩, ⟨15, 5⟩⟩
    selectionRange := ⟨⟨12, 4⟩, ⟨12, 7⟩⟩ }
  check (formatDefinitionTarget? docCommentTarget == some "Nat.lean:13")
    "formatDefinitionTarget? did not use selectionRange.start.line"
  let localSnap : RequestSnapshot := {
    key := "ref-local", context := "demo", kind := .reference, text := "x", languageId := "lean4"
    tokens := .ok #[], diagnostics := #[]
    queries := #[{
      range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, hover := .ok none
      definitions := .ok #[{
        uri := "file:///tmp/scratch/_RosettaOverlay.lean"
        range := ⟨⟨20, 0⟩, ⟨20, 5⟩⟩, selectionRange := ⟨⟨20, 0⟩, ⟨20, 5⟩⟩ }]
      localTargets := #["defs"] }] }
  check (formatSnapshotDefinitionLocation? localSnap == none)
    "formatSnapshotDefinitionLocation? surfaced a synthetic scratch overlay path despite non-empty localTargets"
  let multiExtSnap : RequestSnapshot := {
    localSnap with
    queries := #[
      { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, hover := .ok none
        definitions := .ok #[
          docCommentTarget,
          { docCommentTarget with uri := "file:///home/bob/other/Nat.lean" },
          { uri := "file:///home/alice/proj/Int.lean", range := ⟨⟨3, 0⟩, ⟨3, 4⟩⟩, selectionRange := ⟨⟨3, 0⟩, ⟨3, 4⟩⟩ },
          { uri := "file:///home/alice/proj/List.lean", range := ⟨⟨9, 0⟩, ⟨9, 4⟩⟩, selectionRange := ⟨⟨9, 0⟩, ⟨9, 4⟩⟩ }]
        localTargets := #[] }] }
  check (formatSnapshotDefinitionLocation? multiExtSnap == some "Nat.lean:13 (+2 more)")
    s!"formatSnapshotDefinitionLocation? mismatch: {repr (formatSnapshotDefinitionLocation? multiExtSnap)}"
  check (cleanBundle.requests[0]?.any fun s =>
      s.matchesRequest req &&
      (s.tokens matches .failed "tok at sample.rs:1") &&
      s.diagnostics[0]?.any (fun d =>
        d.message == "diag at sample.rs:2" &&
        d.relatedInformation?.any fun infos =>
          infos.size == 1 && infos[0]!.location == relatedLoc && infos[0]!.message == "see B.lean:7") &&
      s.queries[0]?.any fun q =>
        (q.hover matches .ok (some ⟨"markdown",
          "Opened **Book.lean**, **Under.lean**, ~~Strike\\~v2.lean~~, Enc.lean, Split.lean:12, packages/**tests**/fixtures/example.rs, and See docs"⟩)) &&
        match q.definitions with | .ok defs => defs == #[defTarget] | _ => false)
    "sanitizeBundle did not sanitize Markdown hover or relatedInformation while preserving request identity and structured locations"
  check (cleanBundle.contexts[0]?.any fun c =>
      c.diagnosticCoverage == "full from Cargo.toml" &&
      c.generatedDiagnostics[0]?.any fun d =>
        d.message == "ctx at env.rs:5" &&
        d.relatedInformation?.any fun infos =>
          infos.size == 1 && infos[0]!.location == relatedLoc && infos[0]!.message == "related ctx C.lean:2")
    "sanitizeBundle did not sanitize context diagnosticCoverage, generatedDiagnostics, or relatedInformation"
  check (!serialized.contains "/home/alice/Secret.lean" && !serialized.contains "see /home/alice/" &&
      !serialized.contains "Opened **/home/alice/" && serialized.contains "Opened **Book.lean**" &&
      serialized.contains "see B.lean:7")
    s!"serialized sanitizeBundle leaked host path or lost sanitized text: {serialized}"

private def runCachedUndoRecoveryTests (hoverRoot mockLsp dropCancelFlag : System.FilePath)
    (initDoc : Rosetta.OwnedDocument) : IO Unit := do
  let probeLog := hoverRoot / "restore_probe.log"
  let holdDiag := hoverRoot / "hold_diag"
  let releaseDiag := hoverRoot / "release_diag"
  let diagStarted := hoverRoot / "diag_started"
  let diagCancelled := hoverRoot / "diag_cancelled"
  let ignoreCancel := hoverRoot / "ignore_cancel"
  let dynLog := hoverRoot / "restore_dyn.log"
  let dynPreambleFile := hoverRoot / "dyn_preamble.txt"
  let rmIfExists (p : System.FilePath) : IO Unit := do
    if ← p.pathExists then IO.FS.removeFile p
  let resetProbeFlags : IO Unit := do
    rmIfExists holdDiag
    rmIfExists releaseDiag
    rmIfExists diagStarted
    rmIfExists diagCancelled
    rmIfExists ignoreCancel
  let countProbeEvents (logPath : System.FilePath) (eventName : String) : IO Nat := do
    if !(← logPath.pathExists) then return 0
    let content ← IO.FS.readFile logPath
    let pat := s!"\"event\": \"{eventName}\""
    return (content.splitOn "\n").foldl (init := 0) fun acc line =>
      if line.contains pat then acc + 1 else acc
  let waitProbeEvents (logPath : System.FilePath) (eventName : String)
      (target : Nat) (timeoutMs : Nat := 3000) : IO Bool := do
    let deadline := (← IO.monoMsNow) + timeoutMs
    repeat
      if (← countProbeEvents logPath eventName) ≥ target then
        return true
      if (← IO.monoMsNow) ≥ deadline then
        return false
      IO.sleep 10
  let findLine (docText needle : String) : IO Nat := do
    let rec go (i : Nat) : List String → IO Nat
      | [] => throw (IO.userError s!"needle {repr needle} not found in test document")
      | l :: ls => if l.contains needle then pure i else go (i + 1) ls
    go 0 (docText.splitOn "\n")
  let mkProbeDoc (optsExpr : String) (blocks : List (String × String))
      (forwardCancel : Bool := true) : String :=
    let cancelParam := if forwardCancel then "cancel?" else "_"
    let cancelArg := if forwardCancel then "cancel?" else "none"
    String.intercalate "\n" ([
      "import VersoManual",
      "import VersoRosetta",
      "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta Rosetta",
      "set_option rosetta.live true",
      "run_cmd VersoRosetta.registerLiveProfile \"restore-probe\" (fun k => pure {",
      "    key := k, languageId := \"mock-restore\",",
      s!"    client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"restore_probe\"], root := {repr hoverRoot.toString}, env := #[(\"ROSETTA_PROBE_LOG\", some {repr probeLog.toString}), (\"ROSETTA_HOLD_DIAG\", some {repr holdDiag.toString}), (\"ROSETTA_RELEASE_DIAG\", some {repr releaseDiag.toString}), (\"ROSETTA_DIAG_STARTED\", some {repr diagStarted.toString}), (\"ROSETTA_DIAG_CANCELLED\", some {repr diagCancelled.toString}), (\"ROSETTA_IGNORE_CANCEL\", some {repr ignoreCancel.toString})], timeoutMs := 15000 },",
      "    overlay := Rosetta.AnalysisOverlay.static \"Probe.mock\",",
      s!"    collectDiagnostics := fun doc {cancelParam} => do",
      s!"      discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 {cancelArg}",
      s!"      return \{ coverage := \"probe\", diagnostics := #[] } }) ({optsExpr})",
      "#docs (Genre.Manual) probeDoc \"Restore Probe\" :=",
      ":::::::"] ++
      (blocks.flatMap fun (key, body) =>
        [s!"```lspCode {repr key} (context := \"restore-probe\")", body, "```", ""]) ++
      [":::::::", ""])
  let mkDynDoc (blocks : List (String × String)) : String :=
    String.intercalate "\n" ([
      "import VersoManual",
      "import VersoRosetta",
      "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta Rosetta",
      "set_option rosetta.live true",
      "run_cmd VersoRosetta.registerLiveContext \"restore-dyn\" {",
      "    resolve := do",
      s!"      let pre := (← IO.FS.readFile {repr dynPreambleFile.toString}).trimAscii.toString",
      "      return ({",
      "        key := \"restore-dyn\", languageId := \"mock-restore\",",
      s!"        client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"restore_probe\"], root := {repr hoverRoot.toString}, env := #[(\"ROSETTA_PROBE_LOG\", some {repr dynLog.toString}), (\"ROSETTA_HOLD_DIAG\", some {repr holdDiag.toString}), (\"ROSETTA_RELEASE_DIAG\", some {repr releaseDiag.toString}), (\"ROSETTA_DIAG_STARTED\", some {repr diagStarted.toString})], timeoutMs := 15000 },",
      "        overlay := pure { document := \"Dyn.mock\", preamble := pre },",
      "        collectDiagnostics := fun doc cancel? => do",
      "          discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 cancel?",
      "          return { coverage := \"probe\", diagnostics := #[] } }, some pre) }",
      "#docs (Genre.Manual) dynDoc \"Dynamic Restore Probe\" :=",
      ":::::::"] ++
      (blocks.flatMap fun (key, body) =>
        [s!"```lspCode {repr key} (context := \"restore-dyn\")", body, "```", ""]) ++
      [":::::::", ""])
  let stepChange (doc : Rosetta.OwnedDocument) (text : String) : IO Rosetta.OwnedDocument := do
    let next ← IO.ofExcept <| (← (doc.change text).toBaseIO).mapError toString
    discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics next.toDocument 60000 none).toBaseIO).mapError toString
    return next
  -- (1) Latest-context-only: hovering `b1` in `[b1, b2]` hits fast path with 0 restores.
  resetProbeFlags
  let p12Text := mkProbeDoc "{}" [("b1", "alpha"), ("b2", "beta")]
  let pDoc12 ← stepChange initDoc p12Text
  let dBefore12 ← countProbeEvents probeLog "diag_start"
  let lAlpha12 ← findLine p12Text "alpha"
  let lBeta12 ← findLine p12Text "beta"
  let hAlpha12 ← IO.ofExcept <| (← (pDoc12.hover ⟨lAlpha12, 2⟩ 15000).toBaseIO).mapError toString
  let hBeta12 ← IO.ofExcept <| (← (pDoc12.hover ⟨lBeta12, 2⟩ 15000).toBaseIO).mapError toString
  check (hAlpha12.any (fun h => h.text.contains "hover:alpha" && h.text.contains "beta") &&
      hBeta12.any (fun h => h.text.contains "hover:alpha" && h.text.contains "beta") &&
      (← countProbeEvents probeLog "diag_start") == dBefore12)
    s!"latest-context-only check triggered restore or mismatched hover: a={repr (hAlpha12.map (·.text))}, b={repr (hBeta12.map (·.text))}"
  -- (2) Truncated undo (`[b1, b2]` -> `[b1]` cache hit) + 3 concurrent hovers coalesce to 1 restore + 4th hover fast path.
  let p1Text := mkProbeDoc "{}" [("b1", "alpha")]
  let pDoc1 ← stepChange pDoc12 p1Text
  check ((← countProbeEvents probeLog "diag_start") == dBefore12)
    "truncated undo to [b1] did not hit prefix cache"
  let lAlpha1 ← findLine p1Text "alpha"
  IO.FS.writeFile holdDiag "1"
  let mut coalTasks := #[]
  for _ in [:3] do
    let t ← IO.asTask (prio := .dedicated) do
      (pDoc1.hover ⟨lAlpha1, 2⟩ 15000).toBaseIO
    coalTasks := coalTasks.push t
  check (← TestSupport.waitForPath diagStarted 5000) "coalesced restore never reached mock collectDiagnostics"
  IO.sleep 100
  check ((← countProbeEvents probeLog "diag_start") == dBefore12 + 1)
    s!"3 concurrent hovers triggered more than 1 restore: {← countProbeEvents probeLog "diag_start"} vs {dBefore12 + 1}"
  IO.FS.writeFile releaseDiag "1"
  for t in coalTasks do
    let hs ← IO.ofExcept <| (← IO.ofExcept (← IO.wait t)).mapError toString
    check (hs.any (fun h => h.text.contains "hover:alpha" && !h.text.contains "beta"))
      s!"coalesced hover waiter did not receive restored [b1] hover: {repr (hs.map (·.text))}"
  resetProbeFlags
  let hAlphaFast ← IO.ofExcept <| (← (pDoc1.hover ⟨lAlpha1, 2⟩ 15000).toBaseIO).mapError toString
  check (hAlphaFast.any (fun h => h.text.contains "hover:alpha" && !h.text.contains "beta") &&
      (← countProbeEvents probeLog "diag_start") == dBefore12 + 1)
    s!"4th hover after restore did not hit fast path: {repr (hAlphaFast.map (·.text))}"
  -- (3) Cancelling 1 of 2 waiters aborts only that waiter without cancelling the shared restore.
  let pDocGamma ← stepChange pDoc1 (mkProbeDoc "{}" [("b1", "gamma")])
  let pDocUndo3 ← stepChange pDocGamma p1Text
  let dBefore3 ← countProbeEvents probeLog "diag_start"
  IO.FS.writeFile holdDiag "1"
  let cancelA ← Std.CancellationToken.new
  let taskA ← IO.asTask (prio := .dedicated) do
    let t0 ← IO.monoMsNow
    let r ← (pDocUndo3.hover ⟨lAlpha1, 2⟩ 15000 (some cancelA)).toBaseIO
    return (r, (← IO.monoMsNow) - t0)
  check (← TestSupport.waitForPath diagStarted 5000) "waiter-A restore did not start"
  let taskB ← IO.asTask (prio := .dedicated) do
    (pDocUndo3.hover ⟨lAlpha1, 2⟩ 15000).toBaseIO
  IO.sleep 100
  cancelA.cancel
  let (resA, elapsedA) ← IO.ofExcept (← IO.wait taskA)
  check (elapsedA < 3000 && (match resA with | .error (.cancelled _) => true | _ => false))
    s!"cancelled waiter A did not abort promptly: elapsed={elapsedA}ms"
  check (!(← diagCancelled.pathExists))
    "cancelling individual waiter A unexpectedly cancelled shared restore"
  IO.FS.writeFile releaseDiag "1"
  let resB ← IO.ofExcept <| (← IO.ofExcept (← IO.wait taskB)).mapError toString
  check (resB.any (fun h => h.text.contains "hover:alpha" && !h.text.contains "gamma") &&
      (← countProbeEvents probeLog "diag_start") == dBefore3 + 1)
    s!"surviving waiter B did not receive restored hover: {repr (resB.map (·.text))}"
  resetProbeFlags
  -- (4) Multi-waiter all-block deletion (`A starts -> B joins -> A gets $/cancelRequest -> didChange deletes all blocks`).
  let pDocDelta ← stepChange pDocUndo3 (mkProbeDoc "{}" [("b1", "delta")])
  let pDocUndo4 ← stepChange pDocDelta p1Text
  IO.FS.writeFile holdDiag "1"
  let pDocEmpty ← try
      let cancelA4 ← Std.CancellationToken.new
      let taskA4 ← IO.asTask (prio := .dedicated) do
        (pDocUndo4.hover ⟨lAlpha1, 2⟩ 15000 (some cancelA4)).toBaseIO
      check (← TestSupport.waitForPath diagStarted 5000) "multi-waiter initiator A never started restore"
      let taskB4 ← IO.asTask (prio := .dedicated) do
        let t0 ← IO.monoMsNow
        let r ← (pDocUndo4.hover ⟨lAlpha1, 2⟩ 15000).toBaseIO
        return (r, (← IO.monoMsNow) - t0)
      IO.sleep 100
      cancelA4.cancel
      let resA4 ← IO.ofExcept (← IO.wait taskA4)
      check (match resA4 with | .error (.cancelled _) => true | _ => false)
        "multi-waiter initiator A did not observe cancellation"
      -- Drop client `$/cancelRequest` in the proxy so ONLY `didChange` (`cancelledByEdit` on B)
      -- can cancel the shared restore, while the edited document removes EVERY foreign block.
      IO.FS.writeFile dropCancelFlag "1"
      let pDocEmpty ← IO.ofExcept <| (← (pDocUndo4.change (mkProbeDoc "{}" [])).toBaseIO).mapError toString
      check (← TestSupport.waitForPath diagCancelled 3000)
        "joiner B's cancelledByEdit did not cancel shared restore on all-block deletion"
      let (_, elapsedB4) ← IO.ofExcept (← IO.wait taskB4)
      check (elapsedB4 < 5000)
        s!"joiner B did not exit promptly after all-block deletion: elapsed={elapsedB4}ms"
      pure pDocEmpty
    finally
      rmIfExists dropCancelFlag
      resetProbeFlags
  -- (5) Wall-clock `restoreTimeoutMs?` deadline + unresponsive-IO waiter bound + post-timeout recovery.
  let p5Opts := "{ restoreTimeoutMs? := some 350 }"
  let p5aText := mkProbeDoc p5Opts [("b1", "t5a")]
  let pDoc5a ← stepChange pDocEmpty p5aText
  let pDoc5b ← stepChange pDoc5a (mkProbeDoc p5Opts [("b1", "t5b")])
  let pDoc5Undo ← stepChange pDoc5b p5aText
  let lT5a ← findLine p5aText "t5a"
  let dDone5a ← countProbeEvents probeLog "diag_done"
  IO.FS.writeFile holdDiag "1"
  IO.FS.writeFile ignoreCancel "1"
  let t5Start ← IO.monoMsNow
  let h5a ← IO.ofExcept <| (← (pDoc5Undo.hover ⟨lT5a, 1⟩ 15000).toBaseIO).mapError toString
  let t5Elapsed := (← IO.monoMsNow) - t5Start
  check (t5Elapsed < 3000 && !(h5a.any (fun h => h.text.contains "hover:t5a" || h.text.contains "hover:t5b")))
    s!"restoreTimeoutMs? deadline did not bound hover fallback: elapsed={t5Elapsed}ms, hovers={repr (h5a.map (·.text))}"
  check (← TestSupport.waitForPath diagCancelled 2000)
    "restoreTimeoutMs? watchdog did not forward $/cancelRequest on deadline"
  IO.FS.writeFile releaseDiag "1"
  check (← waitProbeEvents probeLog "diag_done" (dDone5a + 1))
    "released mock diagnostic (5a) did not finish cleanly"
  resetProbeFlags
  -- Cooperative provider preserved the warm session, so a subsequent hover recovers cleanly.
  let h5aRecover ← IO.ofExcept <| (← (pDoc5Undo.hover ⟨lT5a, 1⟩ 15000).toBaseIO).mapError toString
  check (h5aRecover.any (fun h => h.text.contains "hover:t5a" && !h.text.contains "t5b"))
    s!"cooperative post-timeout hover did not recover on preserved warm session: {repr (h5aRecover.map (·.text))}"
  -- (5b) Truly unresponsive provider (`collectDiagnostics` passes `none`, ignoring `cancel?` completely):
  -- waiter exits promptly at `restoreTimeoutMs?`, and an edit submitted immediately BEFORE releasing
  -- the hung provider detaches/retires the stuck slot and completes promptly on a fresh session.
  let p5uAText := mkProbeDoc p5Opts [("b1", "u5a")] (forwardCancel := false)
  let p5uCText := mkProbeDoc p5Opts [("b1", "u5c")] (forwardCancel := false)
  let pDoc5uA ← stepChange pDoc5Undo p5uAText
  let pDoc5uB ← stepChange pDoc5uA (mkProbeDoc p5Opts [("b1", "u5b")] (forwardCancel := false))
  let pDoc5uUndo ← stepChange pDoc5uB p5uAText
  let lU5a ← findLine p5uAText "u5a"
  IO.FS.writeFile holdDiag "1"
  let t5uStart ← IO.monoMsNow
  let h5u ← IO.ofExcept <| (← (pDoc5uUndo.hover ⟨lU5a, 1⟩ 15000).toBaseIO).mapError toString
  let t5uElapsed := (← IO.monoMsNow) - t5uStart
  check (t5uElapsed < 3000 && !(h5u.any (fun h => h.text.contains "hover:u5a" || h.text.contains "hover:u5b")))
    s!"unresponsive-IO restore did not bound hover waiter: elapsed={t5uElapsed}ms, hovers={repr (h5u.map (·.text))}"
  -- Remove `holdDiag` only for newly started sessions while NEVER writing `releaseDiag` for the hung worker.
  rmIfExists holdDiag
  let tEditStart ← IO.monoMsNow
  let pDoc5uC ← stepChange pDoc5uUndo p5uCText
  let tEditElapsed := (← IO.monoMsNow) - tEditStart
  check (tEditElapsed < 4000)
    s!"subsequent edit was blocked by timed-out unresponsive restore: elapsed={tEditElapsed}ms"
  let lU5c ← findLine p5uCText "u5c"
  let h5uC ← IO.ofExcept <| (← (pDoc5uC.hover ⟨lU5c, 1⟩ 15000).toBaseIO).mapError toString
  check (h5uC.any (fun h => h.text.contains "hover:u5c" && !h.text.contains "u5a"))
    s!"fresh session after retiring unresponsive restore did not serve hover: {repr (h5uC.map (·.text))}"
  resetProbeFlags
  -- (5c) Explicit bulk teardown (`closeLiveSessions`) must NOT hang on a restore worker stuck
  -- in cancellation-insensitive Lean provider code, and must still close other live sessions
  -- while reporting both sessions' `CloseReport`s.
  let stallGate := hoverRoot / "stall_gate"
  let teardownOut := hoverRoot / "teardown_bulk.txt"
  let mkStallTeardownDoc (body1 body2 : String) (runTeardown : Bool) : String :=
    String.intercalate "\n" ([
      "import VersoManual",
      "import VersoRosetta",
      "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta Rosetta",
      "set_option rosetta.live true",
      "run_cmd VersoRosetta.registerLiveProfile \"stuck-teardown\" (fun k => pure {",
      "    key := k, languageId := \"mock-stall\",",
      s!"    client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"restore_probe\"], root := {repr hoverRoot.toString}, timeoutMs := 15000 },",
      "    overlay := Rosetta.AnalysisOverlay.static \"Stall.mock\",",
      "    collectDiagnostics := fun doc _ => do",
      "      discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 none",
      "      let deadline := (← IO.monoMsNow) + 10000",
      s!"      while (← System.FilePath.pathExists {repr stallGate.toString}) && (← IO.monoMsNow) < deadline do",
      "        IO.sleep 20",
      "      return { coverage := \"stall\", diagnostics := #[] } }) { restoreTimeoutMs? := some 250 }",
      "run_cmd VersoRosetta.registerLiveProfile \"second-live\" (fun k => pure {",
      "    key := k, languageId := \"mock-second\",",
      s!"    client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"restore_probe\"], root := {repr hoverRoot.toString}, timeoutMs := 15000 },",
      "    overlay := Rosetta.AnalysisOverlay.static \"Second.mock\",",
      "    collectDiagnostics := fun doc cancel? => do",
      "      discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 cancel?",
      "      return { coverage := \"second\", diagnostics := #[] } })",
      "#docs (Genre.Manual) stallDoc \"Stall Teardown\" :=",
      ":::::::",
      "```lspCode \"b1\" (context := \"stuck-teardown\")",
      body1,
      "```",
      "",
      "```lspCode \"s1\" (context := \"second-live\")",
      body2,
      "```",
      ":::::::"] ++
      (if runTeardown then [
        "run_cmd do",
        "  let t0 ← IO.monoMsNow",
        "  let reports ← VersoRosetta.closeLiveSessions",
        "  let dt := (← IO.monoMsNow) - t0",
        "  let summary := String.intercalate \",\" <| reports.toList.map fun (ctx, r) => s!\"{ctx}:{r.complete}\"",
        s!"  IO.FS.writeFile {repr teardownOut.toString} s!\"\{dt}|\{summary}\""]
      else []) ++ [""])
  let pDoc5cDone ← try
      rmIfExists stallGate
      rmIfExists teardownOut
      let stAText := mkStallTeardownDoc "stalla" "sec1" false
      let stDocA ← stepChange pDoc5uC stAText
      let stDocB ← stepChange stDocA (mkStallTeardownDoc "stallb" "sec1" false)
      let stDocUndo ← stepChange stDocB stAText
      let lStallA ← findLine stAText "stalla"
      IO.FS.writeFile stallGate "1"
      let hStall ← IO.ofExcept <| (← (stDocUndo.hover ⟨lStallA, 1⟩ 15000).toBaseIO).mapError toString
      check (!(hStall.any (fun h => h.text.contains "hover:stalla")))
        s!"stalled provider hover did not fall back on deadline: {repr (hStall.map (·.text))}"
      -- Trigger bulk `closeLiveSessions` IMMEDIATELY while `stallGate` still blocks the abandoned worker!
      let stDocClose ← stepChange stDocUndo (mkStallTeardownDoc "stalla" "sec1" true)
      check (← TestSupport.waitForPath teardownOut 4000)
        "bulk closeLiveSessions did not write teardown result while restore worker was stalled"
      let raw ← IO.FS.readFile teardownOut
      let parts := raw.splitOn "|"
      let dt := (parts[0]?.bind String.toNat?).getD 99999
      let summary := parts[1]?.getD ""
      check (dt < 4000 && summary.contains "stuck-teardown:" && summary.contains "second-live:")
        s!"bulk closeLiveSessions hung or omitted sessions: dt={dt}ms, summary={repr summary}"
      pure stDocClose
    finally
      rmIfExists stallGate
      rmIfExists teardownOut
  -- (5d) Watchdog retirement must preserve incomplete `CloseReport` (`hold_stdio` -> `complete := false`)
  -- so subsequent `closeLiveSession` returns `some report` with `complete == false` instead of `none`.
  let holdRelease := hoverRoot / "hold_release"
  let holdDone := hoverRoot / "hold_done"
  let holdOut := hoverRoot / "hold_teardown.txt"
  let mkHoldTeardownDoc (body : String) (runClose : Bool) : String :=
    String.intercalate "\n" ([
      "import VersoManual",
      "import VersoRosetta",
      "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta Rosetta",
      "set_option rosetta.live true",
      "run_cmd VersoRosetta.registerLiveProfile \"hold-teardown\" (fun k => pure {",
      "    key := k, languageId := \"mock-hold\",",
      s!"    client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"hold_stdio\"], root := {repr hoverRoot.toString}, env := #[(\"ROSETTA_HOLD\", some \"1\"), (\"ROSETTA_RELEASE\", some {repr holdRelease.toString}), (\"ROSETTA_DONE\", some {repr holdDone.toString})], timeoutMs := 15000 },",
      "    overlay := Rosetta.AnalysisOverlay.static \"Hold.mock\",",
      "    collectDiagnostics := fun doc _ => do",
      "      discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 none",
      "      let deadline := (← IO.monoMsNow) + 10000",
      s!"      while (← System.FilePath.pathExists {repr stallGate.toString}) && (← IO.monoMsNow) < deadline do",
      "        IO.sleep 20",
      "      return { coverage := \"hold\", diagnostics := #[] } }) { restoreTimeoutMs? := some 250 }",
      "#docs (Genre.Manual) holdDoc \"Hold Teardown\" :=",
      ":::::::",
      "```lspCode \"b1\" (context := \"hold-teardown\")",
      body,
      "```",
      ":::::::"] ++
      (if runClose then [
        "run_cmd do",
        "  let r? ← VersoRosetta.closeLiveSession \"hold-teardown\"",
        "  let msg := match r? with | some r => s!\"some:{r.complete}\" | none => \"none\"",
        s!"  IO.FS.writeFile {repr holdOut.toString} msg"]
      else []) ++ [""])
  let pDoc5dDone ← try
      rmIfExists stallGate
      rmIfExists holdRelease
      rmIfExists holdDone
      rmIfExists holdOut
      let hAText := mkHoldTeardownDoc "holda" false
      let hDocA ← stepChange pDoc5cDone hAText
      let hDocB ← stepChange hDocA (mkHoldTeardownDoc "holdb" false)
      let hDocUndo ← stepChange hDocB hAText
      let lHoldA ← findLine hAText "holda"
      IO.FS.writeFile stallGate "1"
      discard <| IO.ofExcept <| (← (hDocUndo.hover ⟨lHoldA, 1⟩ 15000).toBaseIO).mapError toString
      -- Wait past the 150ms watchdog grace period so the watchdog detaches the slot BEFORE `closeLiveSession`.
      IO.sleep 300
      let hDocClose ← stepChange hDocUndo (mkHoldTeardownDoc "holda" true)
      check (← TestSupport.waitForPath holdOut 5000)
        "closeLiveSession after watchdog retirement did not write result"
      let holdRes ← IO.FS.readFile holdOut
      check (holdRes == "some:false")
        s!"watchdog-retired hold_stdio session lost incomplete CloseReport: got {repr holdRes}"
      IO.FS.writeFile holdRelease "1"
      check (← TestSupport.waitForPath holdDone 5000) "hold_stdio helper did not exit after release"
      pure hDocClose
    finally
      IO.FS.writeFile holdRelease "1"
      rmIfExists stallGate
      rmIfExists holdOut
  -- (6) Undo restore racing next edit/directive commit: new edit cancels restore and stale never overwrites.
  let p6Opts := "{ restoreTimeoutMs? := some 5000 }"
  let p6r1Text := mkProbeDoc p6Opts [("b1", "r6a")]
  let p6r3Text := mkProbeDoc p6Opts [("b1", "r6c")]
  let pDoc6r1 ← stepChange pDoc5dDone p6r1Text
  let pDoc6r2 ← stepChange pDoc6r1 (mkProbeDoc p6Opts [("b1", "r6b")])
  let pDoc6Undo ← stepChange pDoc6r2 p6r1Text
  let lR61 ← findLine p6r1Text "r6a"
  IO.FS.writeFile holdDiag "1"
  let raceTask ← IO.asTask (prio := .dedicated) do
    (pDoc6Undo.hover ⟨lR61, 1⟩ 15000).toBaseIO
  check (← TestSupport.waitForPath diagStarted 5000) "raced undo restore never started"
  rmIfExists holdDiag
  let pDoc6r3 ← IO.ofExcept <| (← (pDoc6Undo.change p6r3Text).toBaseIO).mapError toString
  check (← TestSupport.waitForPath diagCancelled 3000)
    "next edit did not cancel in-flight undo restore"
  discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics pDoc6r3.toDocument 60000 none).toBaseIO).mapError toString
  discard <| IO.wait raceTask
  let lR63 ← findLine p6r3Text "r6c"
  let h6r3 ← IO.ofExcept <| (← (pDoc6r3.hover ⟨lR63, 1⟩ 15000).toBaseIO).mapError toString
  check (h6r3.any (fun h => h.text.contains "hover:r6c" && !h.text.contains "r6a"))
    s!"stale undo restore overwrote or broke subsequent edit hover: {repr (h6r3.map (·.text))}"
  resetProbeFlags
  -- (7a) Dynamic preamble / `providerCacheKey` drift BEFORE restoration aborts safely with 0 extra diagnostics RPCs.
  IO.FS.writeFile dynPreambleFile "PRE1"
  let d1Text := mkDynDoc [("b1", "dyna")]
  let dDoc1 ← stepChange pDoc6r3 d1Text
  let dDoc2 ← stepChange dDoc1 (mkDynDoc [("b1", "dynb")])
  let dDocUndo ← stepChange dDoc2 d1Text
  let dynDiagBefore ← countProbeEvents dynLog "diag_start"
  IO.FS.writeFile dynPreambleFile "PRE2"
  let lDynA ← findLine d1Text "dyna"
  let hDynDrift ← IO.ofExcept <| (← (dDocUndo.hover ⟨lDynA, 1⟩ 15000).toBaseIO).mapError toString
  check (!(hDynDrift.any (fun h => h.text.contains "hover:")) &&
      (← countProbeEvents dynLog "diag_start") == dynDiagBefore)
    s!"providerKey drift before restore did not abort safely: hovers={repr (hDynDrift.map (·.text))}, diags={← countProbeEvents dynLog "diag_start"} vs {dynDiagBefore}"
  -- (7b) Dynamic preamble / `providerCacheKey` drift DURING restoration must NOT publish stale PRE1 overlay.
  IO.FS.writeFile dynPreambleFile "PRE1"
  IO.FS.writeFile holdDiag "1"
  let dynMidTask ← IO.asTask (prio := .dedicated) do
    (dDocUndo.hover ⟨lDynA, 1⟩ 15000).toBaseIO
  check (← TestSupport.waitForPath diagStarted 5000) "mid-restore drift test never reached collectDiagnostics"
  IO.FS.writeFile dynPreambleFile "PRE2"
  IO.FS.writeFile releaseDiag "1"
  let hDynMid ← IO.ofExcept <| (← IO.ofExcept (← IO.wait dynMidTask)).mapError toString
  resetProbeFlags
  let hDynPost ← IO.ofExcept <| (← (dDocUndo.hover ⟨lDynA, 1⟩ 15000).toBaseIO).mapError toString
  check (!(hDynMid.any (fun h => h.text.contains "hover:")) &&
      !(hDynPost.any (fun h => h.text.contains "hover:")))
    s!"providerKey drift during restore published stale overlay: mid={repr (hDynMid.map (·.text))}, post={repr (hDynPost.map (·.text))}"

private def runJ1CachedUndoTest (hoverRoot versoRoot mockLsp : System.FilePath) : IO Unit := do
  -- (8) `-j1` progress test: lazy cached-undo hover restore succeeds under `lean -j1 --server` without deadlock.
  let j1Client ← IO.ofExcept <| (← (Rosetta.Client.start {
    command := "lake", args := #["env", "lean", "-j1", "--server"], root := versoRoot.toString, timeoutMs := 60000 }).toBaseIO).mapError toString
  try
    let j1Uri := System.Uri.pathToUri (versoRoot / "examples/LiveLeanManual.lean")
    let mkJ1Doc (body : String) : String := String.intercalate "\n" [
      "import VersoManual",
      "import VersoRosetta",
      "open Verso Verso.Doc Verso.Genre.Manual VersoRosetta Rosetta",
      "set_option rosetta.live true",
      "run_cmd VersoRosetta.registerLiveProfile \"j1-restore\" (fun k => pure {",
      "    key := k, languageId := \"mock-j1\",",
      s!"    client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"restore_probe\"], root := {repr hoverRoot.toString}, timeoutMs := 15000 },",
      "    overlay := Rosetta.AnalysisOverlay.static \"J1.mock\",",
      "    collectDiagnostics := fun doc cancel? => do",
      "      discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 cancel?",
      "      return { coverage := \"j1\", diagnostics := #[] } })",
      "#docs (Genre.Manual) j1Doc \"J1 Restore\" :=",
      ":::::::",
      "```lspCode \"b1\" (context := \"j1-restore\")",
      body,
      "```",
      ":::::::",
      ""]
    let j1DocA ← IO.ofExcept <| (← (j1Client.openDocument j1Uri "lean4" (mkJ1Doc "j1alpha")).toBaseIO).mapError toString
    discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics j1DocA.toDocument 60000 none).toBaseIO).mapError toString
    let j1DocB ← IO.ofExcept <| (← (j1DocA.change (mkJ1Doc "j1beta")).toBaseIO).mapError toString
    discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics j1DocB.toDocument 60000 none).toBaseIO).mapError toString
    let j1DocUndo ← IO.ofExcept <| (← (j1DocB.change (mkJ1Doc "j1alpha")).toBaseIO).mapError toString
    discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics j1DocUndo.toDocument 60000 none).toBaseIO).mapError toString
    let j1Hover ← IO.ofExcept <| (← (j1DocUndo.hover ⟨14, 2⟩ 60000).toBaseIO).mapError toString
    check (j1Hover.any (fun h => h.text.contains "hover:j1alpha" && !h.text.contains "j1beta"))
      s!"-j1 cached-undo hover restore failed: {repr (j1Hover.map (·.text))}"
  finally
    let report ← j1Client.close
    check report.complete s!"-j1 live hover LSP server close incomplete: {repr report.errors}"

def run : IO Unit := IO.FS.withTempDir fun output => do
  let sourceRoot ← IO.FS.realPath "."
  validationChecks
  sanitizationChecks
  referenceOriginChecks sourceRoot
  snapshotHtmlChecks
  hoverRenderingChecks
  let executable := (← IO.appPath).parent.getD "." / "rosetta-workflow"
  let emptyPath := output / "empty-path"
  IO.FS.createDir emptyPath
  let runWorkflow (stage : String) (input destination : System.FilePath) : IO Unit := do
    let result ← IO.Process.output {
      cmd := executable.toString
      args := #[stage, input.toString, destination.toString]
      env := if stage == "replay" then #[("PATH", some emptyPath.toString)] else #[] }
    check (result.exitCode == 0) s!"Workflow {stage} failed: {result.stdout}\n{result.stderr}"
  let analyzed := output / "analyzed"
  let saved := analyzed / "analysis.json"
  runWorkflow "analyze" "../tests/lsp/mock_server.py" analyzed
  runWorkflow "replay" saved (output / "replayed")
  let original := RosettaWorkflow.document
  let resolveSource ← WorkflowSupport.sourceResolver #["examples"] original
  let requests ← IO.ofExcept <| collect resolveSource original
  check (requests.size == 4) "repeated inclusions were not collected"
  let bundle ← WorkflowSupport.loadBundle saved
  check (bundle.requests.size == 2) "identical requests did not share analysis"
  check (bundle.contexts[0]?.any fun context => context.completion.getObjValD "kind" == toJson "full")
    "analysis did not save the mock's diagnostic report"
  check (bundle.requests.all fun snapshot => !snapshot.queries.isEmpty) "analysis did not collect queries"
  check (bundle.requests.all fun snapshot => match snapshot.tokens with
    | .ok spans => !spans.isEmpty | _ => false) "analysis did not produce semantic coloring"
  check (bundle.requests.all fun snapshot => snapshot.queries.all fun query => match query.hover with
    | .ok (some hover) => !hover.text.isEmpty | _ => false) "analysis did not produce successful hovers"
  -- Untrusted hover text must remain text even after saved-data replay.
  let hover : Hover := {
    format := "markdown"
    text := "```text\n<script>alert('hover')</script>&\n```\n\n<script>alert('hover')</script>&" }
  let bundle := { bundle with requests := bundle.requests.map fun snapshot =>
    { snapshot with queries := snapshot.queries.map fun query =>
      { query with hover := .ok (some hover) } } }
  let escaped := output / "escaped.json"
  WorkflowSupport.saveBundle escaped bundle
  let replay ← WorkflowSupport.loadBundle escaped
  check (toJson replay == toJson bundle) "bundle round trip changed evidence"
  let some first := requests[0]? | throw <| IO.userError "missing test request"
  for changed in #[{ first with text := first.text.replace "sample" "changed" },
      { first with context := "other" }, { first with kind := .reference }] do
    check (rejects "analysis request changed" (replay.find changed)) "accepted changed request content"
  check (rejects "invalid authored line map" (replay.find { first with origins := #[] }))
    "accepted an invalid live line map"
  for rev in #[1, 2] do
    check (!(enrich resolveSource { replay with formatRevision := rev } original).isOk)
      s!"accepted old bundle revision {rev}"
  let enriched ← IO.ofExcept <| enrich resolveSource replay original
  let mixed := { original with subParts := #[original.subParts[0]!, enriched.subParts[1]!] }
  let alternateUri := "file:///moved/RosettaWorkflow.lean"
  let alternate : SourceResolver := fun _ => .ok alternateUri
  let moved ← IO.ofExcept <| collect alternate original
  check (moved != requests && moved.all (fun request => request.origins.all (·.uri == alternateUri)))
    "alternate resolver did not move the compiled requests"
  for part in #[original, enriched, mixed] do
    check ((← IO.ofExcept <| collect resolveSource part) == requests) "enrichment changed authored requests"
    check ((← IO.ofExcept <| collect alternate part) == moved) "collection did not resolve live origins"
    let relocated ← IO.ofExcept <| enrich alternate replay part
    check ((← IO.ofExcept <| collect alternate relocated) == moved) "same bundle did not replay after relocation"
  runWorkflow "replay" escaped (output / "escaped")
  let resolveUnicode ← IO.ofExcept (← (resolveModuleSources #[sourceRoot / "tests"] unicodeDocument.toPart).run)
  let unicodeRequests ← IO.ofExcept <| collect resolveUnicode unicodeDocument.toPart
  let some unicode := unicodeRequests[0]? | throw <| IO.userError "missing Unicode request"
  check (unicode.text == "😀sample <>&\n  βeta\n") "nested code lost Unicode or indentation"
  checkOrigins (sourceRoot / "tests/VersoRosettaTests.lean") unicode
  let unicodeBundle : Bundle := {
    contexts := #[{
      key := "unicode", languageId := "mock", diagnosticCoverage := "fixture"
      completion := .null, generatedDiagnostics := #[] }]
    requests := #[{
      key := unicode.key, context := unicode.context, kind := unicode.kind, text := unicode.text
      languageId := "mock", queries := #[]
      diagnostics := #[{ range := ⟨⟨0, 2⟩, ⟨0, 8⟩⟩, message := "sample warning" }]
      tokens := .ok #[
        { range := ⟨⟨0, 0⟩, ⟨0, 2⟩⟩, tokenType := "namespace", modifiers := #[] },
        { range := ⟨⟨0, 2⟩, ⟨0, 8⟩⟩, tokenType := "macro", modifiers := #[] },
        { range := ⟨⟨0, 9⟩, ⟨0, 12⟩⟩, tokenType := "operator", modifiers := #[] },
        { range := ⟨⟨1, 2⟩, ⟨1, 6⟩⟩, tokenType := "variable", modifiers := #[] }] }] }
  let unicodePart ← IO.ofExcept <| enrich resolveUnicode unicodeBundle unicodeDocument.toPart
  let code ← manualMain unicodePart (options := []) (config := {
    destination := output / "unicode", emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "Unicode HTML generation failed"
  let shiftedUri := "file:///moved/VersoRosettaTests.lean"
  let resolveShifted : SourceResolver := fun _ => .ok shiftedUri
  let shiftedReplay ← IO.ofExcept (Bundle.parseJson (← IO.ofExcept unicodeBundle.toJsonString))
  let #[shifted] ← IO.ofExcept (collect resolveShifted shiftedUnicodeDocument.toPart)
    | throw (IO.userError "missing prose-shifted request")
  check (unicode.key == shifted.key && unicode.text == shifted.text &&
      unicode.origins[0]!.line != shifted.origins[0]!.line)
    "prose edit did not shift the origin of the same request"
  let shiftedManual := shiftedUnicodeDocument.toPart
  let conflicting := { shiftedManual with subParts := #[unicodeDocument.toPart] }
  check (rejects "conflicting request identity" (enrich resolveShifted shiftedReplay conflicting))
    "enrichment accepted two separately authored blocks with the same logical key"
  let repeated := { shiftedManual with subParts := #[shiftedManual] }
  let repeated ← IO.ofExcept (enrich resolveShifted shiftedReplay repeated)
  check ((← IO.ofExcept (collect resolveShifted repeated)) == #[shifted, shifted])
    "enrichment rejected repeated inclusion after relocating and shifting the authored block"
  let found ← IO.ofExcept (shiftedReplay.find shifted)
  let #[location] ← IO.ofExcept (shifted.authoredLocations found.diagnostics[0]!.range)
    | throw (IO.userError "missing rebound diagnostic location")
  let origin := shifted.origins[0]!
  check (location.uri == shiftedUri && location.range ==
    ⟨⟨origin.line, origin.character + 2⟩, ⟨origin.line, origin.character + 8⟩⟩)
    "diagnostic did not rebind to the new URI and prose-shifted UTF-16 range"
  let shiftedPart ← IO.ofExcept (enrich resolveShifted shiftedReplay shiftedUnicodeDocument.toPart)
  let shiftedOutput := output / "shifted"
  let code ← manualMain shiftedPart (options := []) (config := {
    destination := shiftedOutput, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "prose-shifted HTML generation failed"
  let html ← IO.FS.readFile (shiftedOutput / "html-single/index.html")
  check ((html.splitOn s!"sample warning (source line {origin.line + 1})").length > 1)
    "rendered diagnostic kept the previous authored line number"
  let twoLineDiagSnapshot : RequestSnapshot := {
    key := "diag-origins", context := "demo", kind := .code, text := "alpha\nbeta"
    languageId := "mock", tokens := .ok #[], queries := #[]
    diagnostics := #[
      { range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, message := "first diag" },
      { range := ⟨⟨1, 0⟩, ⟨1, 4⟩⟩, message := "second diag" }] }
  let validDiagHtml := (diagnosticsHtml twoLineDiagSnapshot
    #[⟨"file:///book", 9, 0⟩, ⟨"file:///book", 10, 0⟩]).render
  check ((validDiagHtml.splitOn "first diag (source line 10)").length > 1 &&
      (validDiagHtml.splitOn "second diag (source line 11)").length > 1)
    "diagnosticsHtml omitted source line labels for a valid origin map"
  for badOrigins in #[#[], #[⟨"file:///book", 9, 0⟩],
      #[⟨"file:///book", 9, 0⟩, ⟨"file:///book", 10, 0⟩, ⟨"file:///book", 11, 0⟩]] do
    let badHtml := (diagnosticsHtml twoLineDiagSnapshot badOrigins).render
    check ((badHtml.splitOn "(source line ").length == 1 &&
        (badHtml.splitOn "first diag").length > 1 && (badHtml.splitOn "second diag").length > 1)
      "diagnosticsHtml emitted source line labels for an incomplete or oversized origin map"
  -- Verify externalLink and host-path sanitization wired through Manual.enrich.
  let externalTarget : DefinitionTarget := {
    uri := "file:///home/alice/external/Lib.thy", range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩, selectionRange := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩ }
  let localTarget : DefinitionTarget := {
    uri := "file:///home/alice/workspace/Local.thy", range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩, selectionRange := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩ }
  let docRequests ← IO.ofExcept (collect resolveUnicode document.toPart)
  let #[docCode, docRef] := docRequests | throw (IO.userError "expected code and reference in document")
  let externalBundle : Bundle := {
    contexts := #[{
      key := "demo", languageId := "mock", diagnosticCoverage := "fixture at /home/alice/env/Profile.thy"
      completion := .null
      generatedDiagnostics := #[
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, message := "generated in /home/alice/env/Setup.thy:4" },
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity? := some .information, message := "SUPPRESSED CHECK INFO" },
        { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, severity? := some .hint, message := "SUPPRESSED CHECK HINT" }] }]
    requests := #[
      { key := docCode.key, context := docCode.context, kind := docCode.kind, text := docCode.text
        languageId := "mock", tokens := .ok #[]
        diagnostics := #[{ range := ⟨⟨0, 0⟩, ⟨0, 3⟩⟩, message := "code error at /home/alice/proj/Book.thy:9:2" }]
        queries := #[{
          range := ⟨⟨0, 0⟩, ⟨0, 7⟩⟩
          hover := .ok (some ⟨"markdown", "from **/home/alice/external/Lib.thy** and “/home/alice/external/Lib.thy:12”"⟩)
          definitions := .ok #[externalTarget], localTargets := #[] }] },
      { key := docRef.key, context := docRef.context, kind := docRef.kind, text := docRef.text
        languageId := "mock", tokens := .ok #[], diagnostics := #[]
        queries := #[{
          range := ⟨⟨0, 0⟩, ⟨0, 7⟩⟩
          hover := .failed "hover failed in file:///home/alice/workspace/Local.thy"
          definitions := .ok #[localTarget], localTargets := #[docCode.key] }] }] }
  let resolveExternal (target : DefinitionTarget) : Option String :=
    if target.uri == externalTarget.uri then some "https://docs.example/Lib#def"
    else if target.uri == localTarget.uri then some "https://docs.example/Local#shadowed"
    else none
  let externalPart ← IO.ofExcept <|
    enrich resolveUnicode externalBundle document.toPart (externalLink := resolveExternal)
  let externalOut := output / "external"
  let code ← manualMain externalPart (options := []) (config := {
    destination := externalOut, emitTeX := true, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "external-link Manual HTML and TeX generation failed"
  let externalHtml ← IO.FS.readFile (externalOut / "html-single/index.html")
  let externalDocs ← IO.FS.readFile (externalOut / "html-single/-verso-docs.json")
  let externalTex ← IO.FS.readFile (externalOut / "tex/main.tex")
  check (externalHtml.contains "href=\"https://docs.example/Lib#def\"")
    "Manual.enrich did not render resolved externalLink URL"
  check (!externalHtml.contains "https://docs.example/Local#shadowed")
    "Manual.enrich let externalLink override a resolved local target"
  check (externalHtml.contains "code error at Book.thy:9:2" &&
      externalHtml.contains "generated in Setup.thy:4" &&
      !externalHtml.contains "SUPPRESSED CHECK INFO" &&
      !externalHtml.contains "SUPPRESSED CHECK HINT" &&
      externalHtml.contains "fixture at Profile.thy")
    "Manual rendering did not sanitize diagnostic/context coverage or filter info/hint generated diagnostics"
  check (externalDocs.contains "<strong>Lib.thy</strong>" && externalDocs.contains "“Lib.thy:12”" &&
      externalDocs.contains "hover failed in Local.thy")
    "Manual rendering did not sanitize bold, curly-quoted, or feature-failure hover text"
  check (!externalHtml.contains "/home/alice/" && !externalDocs.contains "/home/alice/" &&
      !externalTex.contains "/home/alice/")
    "Manual rendering leaked host filesystem path into HTML, hover table, or TeX"
  check (externalTex.contains "code error at Book.thy:9:2" &&
      externalTex.contains "fixture at Profile.thy")
    "Manual TeX rendering did not emit sanitized diagnostic or coverage basenames"
  let strippedPart ← IO.ofExcept <| enrich resolveUnicode externalBundle externalPart
  let strippedOut := output / "external-stripped"
  let code ← manualMain strippedPart (options := []) (config := {
    destination := strippedOut, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (code == 0) "re-enriched Manual HTML generation failed"
  let strippedHtml ← IO.FS.readFile (strippedOut / "html-single/index.html")
  check (!strippedHtml.contains "https://docs.example/Lib#def")
    "re-enriching without externalLink kept stale external URLs"
  -- Per-context ordered request validation in Manual.enrich.
  let reorderedBundle : Bundle := { externalBundle with requests := externalBundle.requests.reverse }
  check (rejects "analysis request order or membership changed for context 'demo'"
      (enrich resolveUnicode reorderedBundle document.toPart))
    "enrich accepted reordered requests within the same context"
  let extraSnap : RequestSnapshot := {
    key := "extra-in-demo", context := "demo", kind := .code, text := "unused"
    languageId := "mock", tokens := .ok #[], diagnostics := #[], queries := #[] }
  let truncatedDocBundle : Bundle := { externalBundle with requests := #[extraSnap] ++ externalBundle.requests }
  check (rejects "analysis request order or membership changed for context 'demo'"
      (enrich resolveUnicode truncatedDocBundle document.toPart))
    "enrich accepted a bundle containing a dropped preceding request in the same context"
  let repeatedDoc : Part Verso.Genre.Manual := { document.toPart with subParts := #[document.toPart] }
  discard <| IO.ofExcept <| enrich resolveUnicode externalBundle repeatedDoc
  -- Error precedence: missing / changed request errors still fire before order mismatch.
  let [snap0, snap1] := externalBundle.requests.toList
    | throw (IO.userError "expected two snapshots in externalBundle")
  let missingBundle : Bundle := { externalBundle with requests := #[snap0] }
  check (rejects s!"missing analysis for {docRef.key}" (enrich resolveUnicode missingBundle document.toPart))
    "missing analysis did not fire before order check"
  let changedBundle : Bundle := {
    externalBundle with
    requests := #[snap1, { snap0 with text := "mutated" }] }
  check (rejects s!"analysis request changed: {docCode.key}" (enrich resolveUnicode changedBundle document.toPart))
    "changed request did not fire before order check"
  -- Package-aware AuthoredSource JSON validation, resolveModuleSourcesWith, and resolveModuleSources.
  let validPkgSrc : AuthoredSource := {
    module := `Book, contentHash := sourceContentHash "book body\n"
    packageId? := some "my-pkg" }
  check ((fromJson? (α := AuthoredSource) (toJson validPkgSrc)).toOption == some validPkgSrc)
    "AuthoredSource package metadata did not round-trip through JSON"
  for badJson in #[
      Json.mkObj [("module", toJson #["Book"]), ("contentHash", toJson validPkgSrc.contentHash),
        ("packageId", toJson "   ")],
      Json.mkObj [("module", toJson #["Book"]), ("contentHash", toJson validPkgSrc.contentHash),
        ("packageId", toJson "bad\x00pkg")]] do
    check (!(fromJson? (α := AuthoredSource) badJson).isOk)
      s!"AuthoredSource FromJson accepted invalid package metadata: {badJson.compress}"
  IO.FS.withTempDir fun pkgTmp => do
    let pkgADir := pkgTmp / "pkg-a/manual"
    let pkgBDir := pkgTmp / "pkg-b/manual"
    let outsideDir := pkgTmp / "outside"
    IO.FS.createDirAll pkgADir
    IO.FS.createDirAll pkgBDir
    IO.FS.createDirAll outsideDir
    let realContent := "-- real manual\n"
    let realFile := pkgADir / "Book.lean"
    let decoyFile := pkgBDir / "Book.lean"
    let outsideFile := outsideDir / "Book.lean"
    IO.FS.writeFile realFile realContent
    IO.FS.writeFile decoyFile realContent
    IO.FS.writeFile outsideFile realContent
    let mkPkgPart (src : AuthoredSource) : Part Verso.Genre.Manual :=
      let req : PendingRequest := {
        key := "pkg-k", context := "demo", kind := .code, text := "x"
        source? := some src, lineStarts := "0:0" }
      { title := #[], titleString := "pkg", metadata := none
        content := #[.other (Block.lspCode req) #[]], subParts := #[] }
    let pkgSrc : AuthoredSource := {
      module := `Book, contentHash := sourceContentHash realContent
      packageId? := some "pkg-a" }
    let pkgPart := mkPkgPart pkgSrc
    -- srcDirs-only resolution detects ambiguous decoy Book.lean across directories.
    check (rejects "ambiguous authored source"
        (← (resolveModuleSources #[pkgADir, pkgBDir] pkgPart).run))
      "srcDirs-only resolution did not detect ambiguous decoy Book.lean"
    -- Single srcDir resolves cleanly to realFile and rejects symlink escapes.
    let realUri := System.Uri.pathToUri (← IO.FS.realPath realFile)
    let singleResolver ← IO.ofExcept <| ← (resolveModuleSources #[pkgADir] pkgPart).run
    check ((singleResolver `Book).toOption == some realUri)
      "resolveModuleSources did not resolve Book.lean from single srcDir"
    let linkPath := pkgADir / "Escape.lean"
    let ln ← IO.Process.output { cmd := "ln", args := #["-s", outsideFile.toString, linkPath.toString] }
    check (ln.exitCode == 0) "could not create test symlink"
    let escapePart := mkPkgPart {
      module := `Escape, contentHash := sourceContentHash realContent
      packageId? := some "pkg-a" }
    check (rejects "authored source for Escape escapes source directory"
        (← (resolveModuleSources #[pkgADir] escapePart).run))
      "symlink escape outside source directory was not rejected"
    -- Package-aware custom locator via resolveModuleSourcesWith verifies hash, regular file, and absolute path.
    let customResolver ← IO.ofExcept <|
      ← (resolveModuleSourcesWith (fun src => do
        unless src.packageId? == some "pkg-a" do throw "unexpected package"
        return realFile) pkgPart).run
    check ((customResolver `Book).toOption == some realUri)
      "resolveModuleSourcesWith did not resolve via custom locator"
    check (rejects "authored source path for Book is not a regular file:"
        (← (resolveModuleSourcesWith (fun _ => pure pkgADir) pkgPart).run))
      "resolveModuleSourcesWith accepted a directory as an authored source file"
  -- Offline Block.lspSource excerpt replay: collectExcerpts, enrich, externalLink, lspContexts, HTML output.
  let exTarget : SourceTarget := .definition "HOL.Nat.add" 1
  let exReq : SourceExcerptRequest := {
    key := requestKey "ext-only" "nat-add", context := "ext-only", target := exTarget }
  let exDefTarget : DefinitionTarget := {
    uri := "file:///opt/isabelle/src/HOL/Nat.thy"
    range := ⟨⟨41, 0⟩, ⟨41, 10⟩⟩, selectionRange := ⟨⟨41, 0⟩, ⟨41, 10⟩⟩ }
  let exSourceSnap : SourceSnapshot := {
    uri := "file:///opt/isabelle/src/HOL/Nat.thy"
    range := ⟨⟨41, 0⟩, ⟨41, 14⟩⟩
    text := "lemma add_0: x"
    languageId := "isabelle"
    tokens := .ok #[{ range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, tokenType := "keyword", modifiers := #[] }]
    diagnostics := #[{ range := ⟨⟨0, 6⟩, ⟨0, 11⟩⟩, message := "note in /opt/isabelle/src/HOL/Nat.thy:42" }]
    queries := #[{
      range := ⟨⟨0, 6⟩, ⟨0, 11⟩⟩
      hover := .ok (some ⟨"plaintext", "defined in /opt/isabelle/src/HOL/Nat.thy"⟩)
      definitions := .ok #[exDefTarget] }] }
  let exSnap : SourceExcerptSnapshot := {
    key := exReq.key, context := exReq.context, target := exReq.target, snapshot := exSourceSnap }
  let exBundle : Bundle := {
    contexts := #[{
      key := "ext-only", languageId := "isabelle", diagnosticCoverage := "workspace source excerpts"
      completion := .null, generatedDiagnostics := #[] }]
    requests := #[]
    excerpts := #[exSnap] }
  let exPart : Part Verso.Genre.Manual := {
    title := #[], titleString := "Excerpt replay", metadata := none
    content := #[.other (Block.lspSource exReq) #[]], subParts := #[] }
  check ((← IO.ofExcept (collectExcerpts exPart)) == #[exReq])
    "collectExcerpts did not return Block.lspSource request"
  let noResolver : SourceResolver := fun _ => .error "no authored modules"
  check (rejects s!"missing source excerpt for {exReq.key}"
      (enrich noResolver { exBundle with excerpts := #[] } exPart))
    "enrich did not reject missing source excerpt"
  check (rejects s!"source excerpt changed: {exReq.key}"
      (enrich noResolver { exBundle with excerpts := #[{ exSnap with target := .definition "Other" 0 }] } exPart))
    "enrich did not reject changed source excerpt target"
  let conflictingExPart : Part Verso.Genre.Manual := {
    exPart with
    content := #[.other (Block.lspSource exReq) #[],
                 .other (Block.lspSource { exReq with target := .definition "Other" 0 }) #[]] }
  check (rejects s!"conflicting source excerpt identity: {exReq.key}"
      (enrich noResolver exBundle conflictingExPart))
    "enrich did not reject conflicting source excerpt identities"
  -- Removing the last authored request in a context that still has an excerpt must reject stale bundle requests.
  let staleAuthoredBundle : Bundle := {
    exBundle with
    requests := #[{
      key := "removed-authored", context := "ext-only", kind := .code, text := "stale"
      languageId := "isabelle", tokens := .ok #[], diagnostics := #[], queries := #[] }] }
  check (rejects "analysis request order or membership changed for context 'ext-only'"
      (enrich noResolver staleAuthoredBundle exPart))
    "enrich accepted stale authored requests in an excerpt-only context"
  -- Deterministic context validation order in enrich when multiple contexts fail.
  let exReqB : SourceExcerptRequest := {
    key := requestKey "ctx-b" "item", context := "ctx-b", target := .definition "B.item" 0 }
  let exSnapB : SourceExcerptSnapshot := {
    key := exReqB.key, context := exReqB.context, target := exReqB.target, snapshot := exSourceSnap }
  let multiFailBundle : Bundle := {
    contexts := #[
      { key := "ext-only", languageId := "isabelle", diagnosticCoverage := "workspace source excerpts"
        completion := .null, generatedDiagnostics := #[] },
      { key := "ctx-b", languageId := "isabelle", diagnosticCoverage := "workspace source excerpts"
        completion := .null, generatedDiagnostics := #[] }]
    requests := #[
      { key := "stale-a", context := "ext-only", kind := .code, text := "stale"
        languageId := "isabelle", tokens := .ok #[], diagnostics := #[], queries := #[] },
      { key := "stale-b", context := "ctx-b", kind := .code, text := "stale"
        languageId := "isabelle", tokens := .ok #[], diagnostics := #[], queries := #[] }]
    excerpts := #[exSnap, exSnapB] }
  let multiFailPartAB : Part Verso.Genre.Manual := {
    exPart with content := #[.other (Block.lspSource exReq) #[], .other (Block.lspSource exReqB) #[]] }
  let multiFailPartBA : Part Verso.Genre.Manual := {
    exPart with content := #[.other (Block.lspSource exReqB) #[], .other (Block.lspSource exReq) #[]] }
  check (rejects "analysis request order or membership changed for context 'ext-only'"
      (enrich noResolver multiFailBundle multiFailPartAB))
    "enrich did not validate contexts in document order (ext-only first)"
  check (rejects "analysis request order or membership changed for context 'ctx-b'"
      (enrich noResolver multiFailBundle multiFailPartBA))
    "enrich did not validate contexts in document order (ctx-b first)"
  -- Un-enriched Block.lspSource renders with data-rosetta-pending="true".
  let pendingExOut := output / "excerpt-pending"
  let pendingExCode ← manualMain exPart (options := []) (config := {
    destination := pendingExOut, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (pendingExCode == 0) "pending Block.lspSource HTML generation failed"
  let pendingExHtml ← IO.FS.readFile (pendingExOut / "html-single/index.html")
  check (pendingExHtml.contains "data-rosetta-pending=\"true\"" &&
      pendingExHtml.contains "data-rosetta-excerpt=")
    s!"pending Block.lspSource missing pending attribute: {pendingExHtml}"
  let enrichedEx ← IO.ofExcept <| enrich noResolver exBundle exPart fun target =>
    if target == exDefTarget then some "https://docs.example/HOL/Nat#add_0" else none
  let exOut := output / "excerpt-replay"
  let exCode ← manualMain enrichedEx (options := []) (config := {
    destination := exOut, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (exCode == 0) "excerpt replay HTML generation failed"
  let exHtml ← IO.FS.readFile (exOut / "html-single/index.html")
  check (exHtml.contains "data-rosetta-location=\"Nat.thy:42\"" &&
      exHtml.contains "https://docs.example/HOL/Nat#add_0" &&
      exHtml.contains "note in Nat.thy:42 (line 42)" &&
      exHtml.contains "Analysis context: ext-only" &&
      !exHtml.contains "/opt/isabelle/")
    s!"Block.lspSource offline HTML replay mismatch: {exHtml}"
  -- Re-enriching without externalLink strips stale external links on Block.lspSource too.
  let reEnrichedEx ← IO.ofExcept <| enrich noResolver exBundle enrichedEx
  let exStripOut := output / "excerpt-stripped"
  let exStripCode ← manualMain reEnrichedEx (options := []) (config := {
    destination := exStripOut, emitHtmlSingle := .immediately, emitHtmlMulti := .no, features := {} })
  check (exStripCode == 0) "excerpt re-enrich HTML generation failed"
  let exStripHtml ← IO.FS.readFile (exStripOut / "html-single/index.html")
  check (!exStripHtml.contains "https://docs.example/HOL/Nat#add_0")
    "re-enriching Block.lspSource without externalLink kept stale external URL"
  -- End-to-end live Lean LSP semanticTokens/full, semanticTokens/range (including Rosetta before
  -- native ```lean with mid-line ends, oversized UTF-16 columns, surrogate-interior bounds,
  -- later-command projection onto an earlier line, native-only ranges), and didChange shift check.
  IO.FS.withTempDir fun semTmp => do
    let semRoot ← IO.FS.realPath semTmp
    let versoRoot ← IO.FS.realPath "."
    let mkManual (extraPrefix bodyLine : String) : String := String.intercalate "\n" [
      "import VersoManual",
      "import VersoRosetta",
      "import RosettaProverProfiles",
      "open Verso Verso.Doc Verso.Genre Verso.Genre.Manual Verso.Genre.Manual.InlineLean VersoRosetta Rosetta",
      "set_option rosetta.live true",
      s!"run_cmd VersoRosetta.registerLiveProfile \"e2e-semtok\" (Rosetta.ProverProfiles.leanProfile · \{",
      s!"    client := \{ command := \"lean\", args := #[\"--server\"], root := {repr semRoot.toString}, timeoutMs := 60000 }",
      "    document? := some \"_RosettaE2ESemTok.lean\"",
      "    preamble := \"open Nat\" })",
      "-- 😀 emoji marker",
      "#docs (Genre.Manual) e2eDoc \"Live Semantic Tokens E2E\" :=",
      ":::::::",
      extraPrefix ++ "```lspCode \"defs\" (context := \"e2e-semtok\")",
      "def step (n : Nat) : Nat := succ n",
      bodyLine,
      "```",
      "",
      "```lean",
      "theorem nativeLean (k : Nat) : k = k := rfl",
      "```",
      ":::::::",
      "run_cmd do",
      "  let req : Request := { key := \"late-emoji\", context := \"e2e-semtok\", kind := .reference, text := \"😀\", origins := #[⟨\"authored:///<e2e>\", 9, 3⟩] }",
      "  let snap : RequestSnapshot := { key := req.key, context := req.context, kind := req.kind, text := req.text, languageId := \"mock\", tokens := .ok #[{ range := ⟨⟨0, 0⟩, ⟨0, 2⟩⟩, tokenType := \"macro\", modifiers := #[] }], diagnostics := #[], queries := #[] }",
      "  projectSnapshotToEditor req snap (← Lean.getRef)",
      ""]
    let v1 := mkManual "" "theorem ok : True := by sorry"
    let v2 := mkManual "Intro line.\n\n" "theorem ok : True := by trivial"
    let client ← IO.ofExcept <| (← (Rosetta.Client.start {
      command := "lake", args := #["env", "lean", "--server"], root := versoRoot.toString, timeoutMs := 60000 }).toBaseIO).mapError toString
    try
      let docUri := System.Uri.pathToUri (versoRoot / "examples/LiveLeanManual.lean")
      let doc ← IO.ofExcept <| (← (client.openDocument docUri "lean4" v1).toBaseIO).mapError toString
      -- Cold-start request before diagnostics finish must succeed (partial or full) without error,
      -- and the refreshed full request after elaboration completes must contain all live tokens.
      discard <| IO.ofExcept <| (← (doc.semanticTokens (timeoutMs := 60000)).toBaseIO).mapError toString
      let diagEv ← IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics doc.toDocument 60000 none).toBaseIO).mapError toString
      let full1 ← IO.ofExcept <| (← (doc.semanticTokens (timeoutMs := 60000)).toBaseIO).mapError toString
      let hasSpan (spans : Array Rosetta.SemanticSpan) (line c0 c1 : Nat) (ty : String) : Bool :=
        spans.any fun s => s.range == ⟨⟨line, c0⟩, ⟨line, c1⟩⟩ && s.tokenType == ty
      let fmtSpans (spans : Array Rosetta.SemanticSpan) : String :=
        String.intercalate ", " <| (spans.filter (·.range.start.line ≥ 9)).toList.map fun s =>
          s!"({s.range.start.line}:{s.range.start.character}-{s.range.end.character} {s.tokenType})"
      let fmtDiags (ds : Array Lsp.Diagnostic) : String :=
        String.intercalate "; " <| ds.toList.map fun d => s!"L{d.range.start.line}: {d.message}"
      -- Line 9: `-- 😀 emoji marker` (token projected by later `run_cmd` at UTF-16 cols 3..5)
      -- Line 13: live ```lspCode `def step (n : Nat) : Nat := succ n`
      -- Line 14: live ```lspCode `theorem ok : True := by sorry`
      -- Line 18: native ```lean `theorem nativeLean (k : Nat) : k = k := rfl`
      check (hasSpan full1 18 0 7 "keyword" && hasSpan full1 18 20 21 "variable")
        s!"native ```lean semantic tokens disturbed by VersoRosetta handler; diags=[{fmtDiags diagEv.diagnostics}]"
      check (hasSpan full1 9 3 5 "macro" && hasSpan full1 13 0 3 "keyword" &&
          hasSpan full1 13 10 11 "variable" && hasSpan full1 13 33 34 "variable" &&
          hasSpan full1 14 0 7 "keyword" && hasSpan full1 14 21 23 "keyword" &&
          hasSpan full1 14 24 29 "leanSorryLike")
        s!"missing live Rosetta semantic tokens in textDocument/semanticTokens/full; spans=[{fmtSpans full1}]; diags=[{fmtDiags diagEv.diagnostics}]"
      let v1Lines := (v1.splitOn "\n").toArray
      let clampPos (p : Lsp.Position) : Lsp.Position :=
        let lineCount := max 1 v1Lines.size
        if p.line ≥ lineCount then
          let last := lineCount - 1
          let s := v1Lines[last]?.getD ""
          let len := s.foldl (init := 0) fun acc c => acc + if c.toNat ≥ 0x10000 then 2 else 1
          ⟨last, len⟩
        else
          let s := v1Lines[p.line]?.getD ""
          let len := s.foldl (init := 0) fun acc c => acc + if c.toNat ≥ 0x10000 then 2 else 1
          ⟨p.line, min p.character len⟩
      let expectedSlice (r : Lsp.Range) : Array Rosetta.SemanticSpan :=
        let sPos := clampPos r.start
        let ePos := clampPos r.end
        if compare sPos ePos != .lt then #[]
        else full1.filter fun s =>
          compare s.range.start ePos == .lt && compare sPos s.range.end == .lt
      -- Verify sub-line, multi-line, mid-line-end-into-native-lean, oversized-column,
      -- reversed, surrogate-interior, later-command, and native-only ranges all match
      -- the exact intersecting slice of `semanticTokens/full`.
      for r in (#[
          ⟨⟨13, 0⟩, ⟨15, 0⟩⟩,
          ⟨⟨13, 1⟩, ⟨13, 2⟩⟩,
          ⟨⟨13, 0⟩, ⟨13, 3⟩⟩,
          ⟨⟨13, 3⟩, ⟨13, 10⟩⟩,
          ⟨⟨13, 4⟩, ⟨13, 8⟩⟩,
          ⟨⟨13, 2⟩, ⟨13, 11⟩⟩,
          ⟨⟨13, 10⟩, ⟨13, 11⟩⟩,
          ⟨⟨13, 2⟩, ⟨14, 10⟩⟩,
          ⟨⟨13, 0⟩, ⟨13, 0⟩⟩,
          -- Rosetta block before native ```lean ending mid-line inside native Lean (col 10):
          ⟨⟨13, 0⟩, ⟨18, 10⟩⟩,
          ⟨⟨13, 2⟩, ⟨18, 10⟩⟩,
          -- Native-only ranges (full-line and narrow mid-line on fence line 12 and native ```lean line 18):
          ⟨⟨18, 0⟩, ⟨19, 0⟩⟩,
          ⟨⟨12, 4⟩, ⟨12, 5⟩⟩,
          ⟨⟨18, 0⟩, ⟨18, 10⟩⟩,
          -- Oversized UTF-16 columns on fence line 12 (before line 13 `def`), including
          -- clamped ranges on lines with no Rosetta tokens (`(12,0)..(12,99)`, `(11,99)..(12,5)`, `(12,99)..(13,0)`):
          ⟨⟨12, 0⟩, ⟨12, 99⟩⟩,
          ⟨⟨11, 99⟩, ⟨12, 5⟩⟩,
          ⟨⟨12, 99⟩, ⟨13, 0⟩⟩,
          ⟨⟨12, 99⟩, ⟨12, 105⟩⟩,
          ⟨⟨13, 0⟩, ⟨12, 99⟩⟩,
          ⟨⟨12, 99⟩, ⟨13, 1⟩⟩,
          -- Later-command projection onto earlier line 9 + surrogate-interior range on `😀` [3, 5):
          ⟨⟨9, 0⟩, ⟨10, 0⟩⟩,
          ⟨⟨9, 4⟩, ⟨9, 5⟩⟩] : Array Lsp.Range) do
        let got ← IO.ofExcept <| (← (doc.semanticTokens (range? := some r) (timeoutMs := 60000)).toBaseIO).mapError toString
        let want := expectedSlice r
        let same := got.size == want.size && (got.zip want).all fun (a, b) =>
          a.range == b.range && a.tokenType == b.tokenType && a.modifiers == b.modifiers
        check same
          s!"range ({r.start.line},{r.start.character})..({r.end.line},{r.end.character}) diverged from full slice:\n  got:  [{fmtSpans got}]\n  want: [{fmtSpans want}]"
      let doc2 ← IO.ofExcept <| (← (doc.change v2).toBaseIO).mapError toString
      let diagEv2 ← IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics doc2.toDocument 60000 none).toBaseIO).mapError toString
      let full2 ← IO.ofExcept <| (← (doc2.semanticTokens (timeoutMs := 60000)).toBaseIO).mapError toString
      -- Shifted +2 lines (15 and 16), and `sorry` replaced by `trivial` (no leanSorryLike).
      check (hasSpan full2 15 0 3 "keyword" && hasSpan full2 15 10 11 "variable" &&
          hasSpan full2 16 0 7 "keyword" && !full2.any (·.tokenType == "leanSorryLike") &&
          !hasSpan full2 13 0 3 "keyword")
        s!"live semantic tokens did not shift/update cleanly after didChange; spans=[{fmtSpans full2}]; diags=[{fmtDiags diagEv2.diagnostics}]"
    finally
      let report ← client.close
      check report.complete s!"live semantic tokens LSP server close incomplete: {repr report.errors}"
  -- End-to-end live Lean LSP on-demand `textDocument/hover` regressions:
  -- (1) Lean top-level constants (`Nat`, `succ`, `step`, `rfl`) in earlier and later ```lspCode blocks
  --     with default `maxQueriesPerCodeBlock := 0`,
  -- (2) tokenless Rocq-style prover (no `semanticTokensProvider`, 0 eager hover RPCs, sanitized Markdown),
  -- (3) native ```lean hover + explicit `CustomHover` preservation and fence/indentation rejection,
  -- (4) undo-through-prefix-cache (`A -> A+B -> undo B`) falls back instead of querying mismatched `A+B`,
  -- (5) cancellation (`$/cancelRequest`) aborts slow foreign hover promptly and propagates on the wire.
  IO.FS.withTempDir fun hoverTmp => do
    let hoverRoot ← IO.FS.realPath hoverTmp
    let versoRoot ← IO.FS.realPath "."
    let mockLsp ← TestSupport.mockLspPath
    let proxyScript ← TestSupport.leanCancelFilterPath
    let tokenlessLog := hoverRoot / "tokenless_hovers.log"
    let slowStarted := hoverRoot / "slow_started"
    let slowCancelled := hoverRoot / "slow_cancelled"
    let mkHoverDoc (block1Line : String) (includeBlock2 : Bool) : String := String.intercalate "\n" ([
      "import VersoManual",
      "import VersoRosetta",
      "import RosettaProverProfiles",
      "open Verso Verso.Doc Verso.Genre Verso.Genre.Manual Verso.Genre.Manual.InlineLean VersoRosetta Rosetta",
      "set_option rosetta.live true",
      s!"run_cmd VersoRosetta.registerLiveProfile \"e2e-hover-lean\" (Rosetta.ProverProfiles.leanProfile · \{",
      s!"    client := \{ command := \"lean\", args := #[\"--server\"], root := {repr hoverRoot.toString}, timeoutMs := 60000 }",
      "    document? := some \"_RosettaE2EHover.lean\"",
      "    preamble := \"open Nat\" })",
      "run_cmd VersoRosetta.registerLiveProfile \"e2e-hover-tokenless\" (fun k => pure {",
      "    key := k, languageId := \"rocq\",",
      s!"    client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"tokenless\"], root := {repr hoverRoot.toString}, env := #[(\"ROSETTA_TOKENLESS_LOG\", some {repr tokenlessLog.toString})], timeoutMs := 15000 },",
      "    overlay := Rosetta.AnalysisOverlay.static \"Tokenless.v\",",
      "    collectDiagnostics := fun doc cancel? => do",
      "      discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 cancel?",
      "      return { coverage := \"tokenless\", diagnostics := #[] } })",
      "run_cmd VersoRosetta.registerLiveProfile \"e2e-hover-slow\" (fun k => pure {",
      "    key := k, languageId := \"mock-slow\",",
      s!"    client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"slow_hover\"], root := {repr hoverRoot.toString}, env := #[(\"ROSETTA_SLOW_STARTED\", some {repr slowStarted.toString}), (\"ROSETTA_SLOW_CANCELLED\", some {repr slowCancelled.toString})], timeoutMs := 15000 },",
      "    overlay := Rosetta.AnalysisOverlay.static \"Slow.mock\",",
      "    collectDiagnostics := fun doc cancel? => do",
      "      discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 cancel?",
      "      return { coverage := \"slow\", diagnostics := #[] } }) { requestTimeoutMs? := some 15000 }",
      "#docs (Genre.Manual) e2eHoverDoc \"Live Hover E2E\" :=",
      ":::::::",
      "```lspCode \"b1\" (context := \"e2e-hover-lean\")",
      block1Line,
      "```"] ++
      (if includeBlock2 then [
        "",
        "```lspCode \"b2\" (context := \"e2e-hover-lean\")",
        "theorem checkStep : step 1 = 2 := rfl",
        "```",
        "",
        "Ref: {lspRef (context := \"e2e-hover-lean\")}`step`."]
      else []) ++ [
      "",
      "```lspCode \"rocq1\" (context := \"e2e-hover-tokenless\")",
      "Lemma demo : True.",
      "```",
      "",
      "```lspCode \"slow1\" (context := \"e2e-hover-slow\")",
      "slow_sym",
      "```",
      "",
      "```lean",
      "theorem nativeLean (k : Nat) : k = k := rfl",
      "```",
      ":::::::"] ++
      (if includeBlock2 then [
        "run_cmd do",
        "  -- abcde",
        "  let fm ← Lean.getFileMap",
        "  let pos := fm.positions[48]!.byteIdx + 5",
        "  let req : Rosetta.Request := { key := \"lazy-hole-req\", context := \"e2e-hover-tokenless\", kind := .code, text := \"abcde\", origins := #[⟨\"authored:///<e2e>\", 48, 5⟩] }",
        "  Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing",
        "  let stx := Lean.Syntax.atom (.synthetic ⟨pos⟩ ⟨pos + 5⟩ true) \"\"",
        "  let tree := Lean.Elab.InfoTree.node (.ofCustomInfo ⟨stx, .mk <| Verso.Hover.CustomHover.mk \"explicit-lazy-hover\"⟩) {}",
        "  let hole : Lean.MVarId := ⟨`rosettaLazyHoverHole⟩",
        "  Lean.Elab.pushInfoTree (.hole hole)",
        "  Lean.Elab.modifyInfoState fun s => { s with lazyAssignment := s.lazyAssignment.insert hole (Task.pure tree) }",
        "def overlapNativeNat : Nat := 0",
        "run_cmd do",
        "  let req : Rosetta.Request := { key := \"overlap-native\", context := \"e2e-hover-tokenless\", kind := .code, text := \"Nat\", origins := #[⟨\"authored:///<e2e>\", 58, 23⟩] }",
        "  Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing"]
      else []) ++ [
      ""])
    let hv1 := mkHoverDoc "def step (n : Nat) : Nat := succ n" true
    let hvUndo := mkHoverDoc "def step (n : Nat) : Nat := succ n" false
    let hvEdited := mkHoverDoc "def step (n : Nat) : Nat := succ (succ n)" false
    -- Proxy `lake env lean --server` so we can selectively drop client `$/cancelRequest`
    -- frames during the edit-cancellation test and prove pure `didChange` (`cancelledByEdit`)
    -- cancels the in-flight foreign hover RPC.
    let dropCancelFlag := hoverRoot / "drop_cancel_flag"
    let hClient ← IO.ofExcept <| (← (Rosetta.Client.start {
      command := "python3", args := #[proxyScript.toString], root := versoRoot.toString
      env := #[("ROSETTA_DROP_CANCEL_FLAG", some dropCancelFlag.toString)], timeoutMs := 60000 }).toBaseIO).mapError toString
    try
      let hUri := System.Uri.pathToUri (versoRoot / "examples/LiveLeanManual.lean")
      let hDoc ← IO.ofExcept <| (← (hClient.openDocument hUri "lean4" hv1).toBaseIO).mapError toString
      let hDiag ← IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics hDoc.toDocument 60000 none).toBaseIO).mapError toString
      let fmtHDiags (ds : Array Lsp.Diagnostic) : String :=
        String.intercalate "; " <| ds.toList.map fun d => s!"L{d.range.start.line}: {d.message}"
      check (hDiag.diagnostics.isEmpty) s!"live hover E2E fixture had diagnostics: [{fmtHDiags hDiag.diagnostics}]"
      -- Verify ZERO speculative hover RPCs were sent during elaboration to the tokenless mock.
      check (!(← tokenlessLog.pathExists))
        "default live mode sent speculative hover RPCs during elaboration to tokenless prover"
      -- Line 26: `def step (n : Nat) : Nat := succ n` (earlier block b1 after b2 + lspRef elaborated)
      -- Line 30: `theorem checkStep : step 1 = 2 := rfl` (block b2)
      -- Line 33: `Ref: {lspRef (context := "e2e-hover-lean")}`step`.` (eager CustomHover at col 44..48)
      -- Line 36: `Lemma demo : True.` (tokenless Rocq-style prover)
      -- Line 40: `slow_sym` (slow hover cancellation test)
      -- Line 44: `theorem nativeLean (k : Nat) : k = k := rfl` (native ```lean)
      let hoverNat ← IO.ofExcept <| (← (hDoc.hover ⟨26, 14⟩ 60000).toBaseIO).mapError toString
      let hoverSucc ← IO.ofExcept <| (← (hDoc.hover ⟨26, 29⟩ 60000).toBaseIO).mapError toString
      let hoverStep ← IO.ofExcept <| (← (hDoc.hover ⟨30, 21⟩ 60000).toBaseIO).mapError toString
      let hoverRfl ← IO.ofExcept <| (← (hDoc.hover ⟨30, 35⟩ 60000).toBaseIO).mapError toString
      check (hoverNat.any (fun h => h.text.contains "Nat") &&
          hoverSucc.any (fun h => h.text.contains "succ") &&
          hoverStep.any (fun h => h.text.contains "step") &&
          hoverRfl.any (fun h => h.text.contains "rfl"))
        s!"live Lean top-level hovers failed: nat={repr (hoverNat.map (·.text))}, succ={repr (hoverSucc.map (·.text))}, step={repr (hoverStep.map (·.text))}, rfl={repr (hoverRfl.map (·.text))}"
      -- Closing fence (line 27) must not trigger a foreign hover; native ```lean (line 44) & lspRef CustomHover (line 33) preserved.
      let hoverFence ← IO.ofExcept <| (← (hDoc.hover ⟨27, 0⟩ 60000).toBaseIO).mapError toString
      let hoverNative ← IO.ofExcept <| (← (hDoc.hover ⟨44, 25⟩ 60000).toBaseIO).mapError toString
      let hoverRef ← IO.ofExcept <| (← (hDoc.hover ⟨33, 45⟩ 60000).toBaseIO).mapError toString
      check (!(hoverFence.any (fun h => h.text.contains "Nat" || h.text.contains "step")) &&
          hoverNative.any (fun h => h.text.contains "Nat") &&
          hoverRef.any (fun h => h.text.contains "step"))
        s!"fence/native/CustomHover check failed: fence={repr (hoverFence.map (·.text))}, native={repr (hoverNative.map (·.text))}, ref={repr (hoverRef.map (·.text))}"
      -- Tokenless prover (no semantic tokens) serves live sanitized Markdown hover on demand,
      -- while an explicit `CustomHover` stored inside a lazy `InfoTree.hole` assignment (line 48, cols 5..10)
      -- takes precedence over the foreign hover at the exact same span.
      let hoverRocq ← IO.ofExcept <| (← (hDoc.hover ⟨36, 6⟩ 60000).toBaseIO).mapError toString
      check (hoverRocq.any (fun h =>
          h.format == "markdown" && h.text.contains "rocq-term" &&
          !h.text.contains "<script>" && !h.text.contains "javascript:"))
        s!"tokenless sanitized hover failed: {repr (hoverRocq.map fun h => (h.format, h.text))}"
      let hoverLazy ← IO.ofExcept <| (← (hDoc.hover ⟨48, 6⟩ 60000).toBaseIO).mapError toString
      check (hoverLazy.any (fun h => h.text.contains "explicit-lazy-hover" && !h.text.contains "rocq-term"))
        s!"lazy InfoTree.hole CustomHover was overwritten by foreign hover: {repr (hoverLazy.map (·.text))}"
      -- Native Lean semantic hover (`Nat : Type` on line 58, cols 23..26) must NOT be overwritten
      -- even when a direct `projectLiveRequest` overlaps the exact same span.
      let hoverOverlapNative ← IO.ofExcept <| (← (hDoc.hover ⟨58, 24⟩ 60000).toBaseIO).mapError toString
      check (hoverOverlapNative.any (fun h => h.text.contains "Nat" && !h.text.contains "rocq-term"))
        s!"native Lean semantic hover was overwritten by overlapping foreign request: {repr (hoverOverlapNative.map (·.text))}"
      -- Cancellation of in-flight live hover propagates `$/cancelRequest` to the foreign server promptly.
      let cancelTk ← Std.CancellationToken.new
      let slowTask ← IO.asTask (prio := .dedicated) do
        let t0 ← IO.monoMsNow
        let res ← (hDoc.hover ⟨40, 2⟩ 15000 (some cancelTk)).toBaseIO
        let elapsed := (← IO.monoMsNow) - t0
        return (res, elapsed)
      check (← TestSupport.waitForPath slowStarted 5000) "slow foreign hover RPC never reached mock server"
      cancelTk.cancel
      let (slowRes, slowElapsed) ← IO.ofExcept (← IO.wait slowTask)
      check (slowElapsed < 5000 && (match slowRes with | .error (.cancelled _) => true | _ => false))
        s!"cancelled live hover did not abort promptly: elapsed={slowElapsed}ms"
      check (← TestSupport.waitForPath slowCancelled 3000) "cancelled live hover did not forward $/cancelRequest to foreign prover"
      -- In-flight `didChange` edit cancellation (with client `$/cancelRequest` dropped by the proxy so
      -- Lean receives only `didChange`) must trigger `cancelledByEdit` and forward `$/cancelRequest` to
      -- the foreign prover promptly while advancing the document to `hvUndo`.
      IO.FS.removeFile slowStarted
      IO.FS.removeFile slowCancelled
      IO.FS.writeFile dropCancelFlag "1"
      let hDocUndo ← try
          let editHoverTask ← IO.asTask (prio := .dedicated) do
            let t0 ← IO.monoMsNow
            let res ← (hDoc.hover ⟨40, 2⟩ 15000 none).toBaseIO
            let elapsed := (← IO.monoMsNow) - t0
            return (res, elapsed)
          check (← TestSupport.waitForPath slowStarted 5000) "second slow foreign hover RPC never reached mock server"
          let hDocUndo ← IO.ofExcept <| (← (hDoc.change hvUndo).toBaseIO).mapError toString
          let (_, editElapsed) ← IO.ofExcept (← IO.wait editHoverTask)
          check (editElapsed < 5000)
            s!"in-flight hover did not abort promptly on didChange: elapsed={editElapsed}ms"
          check (← TestSupport.waitForPath slowCancelled 3000)
            "didChange edit cancellation did not forward $/cancelRequest to foreign prover"
          pure hDocUndo
        finally
          if ← dropCancelFlag.pathExists then IO.FS.removeFile dropCancelFlag
      -- Undo through prefix cache (`[b1, b2, lspRef]` -> remove `b2` + `lspRef`, so `b1` hits cache
      -- while warm prover still holds `[b1, b2, lspRef]`): first hover lazily restores `[b1]` and
      -- returns `Nat`; subsequent hover hits fast path and returns `succ`.
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics hDocUndo.toDocument 60000 none).toBaseIO).mapError toString
      let hoverAfterUndo ← IO.ofExcept <| (← (hDocUndo.hover ⟨26, 14⟩ 60000).toBaseIO).mapError toString
      check (hoverAfterUndo.any (fun h => h.text.contains "Nat"))
        s!"undo through prefix cache did not lazily restore hover: {repr (hoverAfterUndo.map (·.text))}"
      let hoverAfterUndoSucc ← IO.ofExcept <| (← (hDocUndo.hover ⟨26, 29⟩ 60000).toBaseIO).mapError toString
      check (hoverAfterUndoSucc.any (fun h => h.text.contains "succ"))
        s!"second hover after cached-undo restore failed: {repr (hoverAfterUndoSucc.map (·.text))}"
      -- Editing `b1` (`:= succ (succ n)`) misses cache and updates the active overlay, then undoing
      -- back to `:= succ n` hits the prefix cache and lazily restores hover again.
      let hDocEdited ← IO.ofExcept <| (← (hDocUndo.change hvEdited).toBaseIO).mapError toString
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics hDocEdited.toDocument 60000 none).toBaseIO).mapError toString
      let hoverAfterEdit ← IO.ofExcept <| (← (hDocEdited.hover ⟨26, 14⟩ 60000).toBaseIO).mapError toString
      check (hoverAfterEdit.any (fun h => h.text.contains "Nat"))
        s!"live hover did not recover after cache-miss edit: {repr (hoverAfterEdit.map (·.text))}"
      let hDocUndo2 ← IO.ofExcept <| (← (hDocEdited.change hvUndo).toBaseIO).mapError toString
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics hDocUndo2.toDocument 60000 none).toBaseIO).mapError toString
      let hoverAfterUndo2 ← IO.ofExcept <| (← (hDocUndo2.hover ⟨26, 14⟩ 60000).toBaseIO).mapError toString
      let hoverAfterUndo2Succ ← IO.ofExcept <| (← (hDocUndo2.hover ⟨26, 29⟩ 60000).toBaseIO).mapError toString
      check (hoverAfterUndo2.any (fun h => h.text.contains "Nat") &&
          hoverAfterUndo2Succ.any (fun h => h.text.contains "succ"))
        s!"edit -> undo back to cached b1 failed lazy restore: nat={repr (hoverAfterUndo2.map (·.text))}, succ={repr (hoverAfterUndo2Succ.map (·.text))}"
      -- Alternating focus-only prefixes (A, B, A, B) on identical `(session, registrationId, providerKey,
      -- languageId, provenance, items)` share one `AnalysisId` so live hover stays valid across all passes.
      let mkFocusDoc (trailingFocusKey : String) : String := String.intercalate "\n" [
        "import VersoManual",
        "import VersoRosetta",
        "import RosettaProverProfiles",
        "open Verso Verso.Doc Verso.Genre Verso.Genre.Manual VersoRosetta Rosetta",
        "set_option rosetta.live true",
        s!"run_cmd VersoRosetta.registerLiveProfile \"e2e-focus-ab\" (Rosetta.ProverProfiles.leanProfile · \{",
        s!"    client := \{ command := \"lean\", args := #[\"--server\"], root := {repr hoverRoot.toString}, timeoutMs := 60000 }",
        "    document? := some \"_RosettaE2EFocusAB.lean\"",
        "    preamble := \"open Nat\" })",
        "#docs (Genre.Manual) e2eFocusDoc \"Focus AB\" :=",
        ":::::::",
        "```lspCode \"A\" (context := \"e2e-focus-ab\")",
        "def step (n : Nat) : Nat := succ n",
        "```",
        "",
        "```lspCode \"B\" (context := \"e2e-focus-ab\")",
        "theorem checkStep : step 1 = 2 := rfl",
        "```",
        ":::::::",
        "run_cmd do",
        s!"  let req : Rosetta.Request := if {repr trailingFocusKey} == \"A\" then",
        "    { key := VersoRosetta.requestKey \"e2e-focus-ab\" \"A\", context := \"e2e-focus-ab\", kind := .code, text := \"def step (n : Nat) : Nat := succ n\\n\", origins := #[⟨\"authored:///<editor>\", 12, 0⟩, ⟨\"authored:///<editor>\", 13, 0⟩] }",
        "  else",
        "    { key := VersoRosetta.requestKey \"e2e-focus-ab\" \"B\", context := \"e2e-focus-ab\", kind := .code, text := \"theorem checkStep : step 1 = 2 := rfl\\n\", origins := #[⟨\"authored:///<editor>\", 16, 0⟩, ⟨\"authored:///<editor>\", 17, 0⟩] }",
        "  Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing",
        ""]
      let mut hDocFocus := hDocUndo2
      for focusKey in #["A", "B", "A", "B"] do
        hDocFocus ← IO.ofExcept <| (← (hDocFocus.change (mkFocusDoc focusKey)).toBaseIO).mapError toString
        let fDiag ← IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics hDocFocus.toDocument 60000 none).toBaseIO).mapError toString
        check fDiag.diagnostics.isEmpty s!"focus-only A/B/A/B focus={focusKey} emitted diagnostics: [{fmtHDiags fDiag.diagnostics}]"
        let hNatAB ← IO.ofExcept <| (← (hDocFocus.hover ⟨12, 14⟩ 60000).toBaseIO).mapError toString
        let hRflAB ← IO.ofExcept <| (← (hDocFocus.hover ⟨16, 35⟩ 60000).toBaseIO).mapError toString
        check (hNatAB.any (fun h => h.text.contains "Nat") && hRflAB.any (fun h => h.text.contains "rfl"))
          s!"focus-only A/B/A/B live hover failed on focus={focusKey}: nat={repr (hNatAB.map (·.text))}, rfl={repr (hRflAB.map (·.text))}"
      -- Workspace switch A -> B -> undo back to A with identical prefix content:
      -- per-session opaque `AnalysisId` must reject workspace B's hover on workspace A's reused snapshot.
      let wsDirA := hoverRoot / "wsA"
      let wsDirB := hoverRoot / "wsB"
      IO.FS.createDir wsDirA
      IO.FS.createDir wsDirB
      let wsChoice := hoverRoot / "ws_choice.txt"
      IO.FS.writeFile wsChoice wsDirA.toString
      let mkWsDoc (switchToB : Bool) : String := String.intercalate "\n" ([
        "import VersoManual",
        "import VersoRosetta",
        "open Verso Verso.Doc Verso.Genre Verso.Genre.Manual VersoRosetta Rosetta",
        "set_option rosetta.live true",
        "run_cmd VersoRosetta.registerLiveContext \"ws-hover\" {",
        "    resolve := do",
        s!"      let root := (← IO.FS.readFile {repr wsChoice.toString}).trimAscii.toString",
        "      return ({",
        "        key := \"ws-hover\", languageId := \"mock\",",
        s!"        client := \{ command := \"python3\", args := #[{repr mockLsp.toString}, \"ws_hover\"], root := root, timeoutMs := 15000 },",
        "        overlay := Rosetta.AnalysisOverlay.static \"Ws.mock\",",
        "        collectDiagnostics := fun doc cancel? => do",
        "          discard <| doc.request \"textDocument/diagnostic\" (Lean.Json.mkObj [(\"textDocument\", Lean.Json.mkObj [(\"uri\", Lean.toJson doc.uri)])]) 15000 cancel?",
        "          return { coverage := \"ws\", diagnostics := #[] } }, some \"same-key\") }",
        "#docs (Genre.Manual) wsHoverDoc \"Workspace Hover\" :=",
        ":::::::",
        "```lspCode \"same\" (context := \"ws-hover\")",
        "alpha",
        "```",
        ":::::::"] ++
        (if switchToB then [
          "run_cmd do",
          s!"  IO.FS.writeFile {repr wsChoice.toString} {repr wsDirB.toString}",
          "  let req : Rosetta.Request := { key := VersoRosetta.requestKey \"ws-hover\" \"same\", context := \"ws-hover\", kind := .code, text := \"alpha\\n\", origins := #[⟨\"authored:///<editor>\", 17, 0⟩, ⟨\"authored:///<editor>\", 18, 0⟩] }",
          "  Lean.Elab.Command.liftCoreM <| VersoRosetta.projectLiveRequest req Lean.Syntax.missing"]
        else []) ++ [""])
      let wsDoc1 ← IO.ofExcept <| (← (hDocFocus.change (mkWsDoc false)).toBaseIO).mapError toString
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics wsDoc1.toDocument 60000 none).toBaseIO).mapError toString
      let wsHoverA ← IO.ofExcept <| (← (wsDoc1.hover ⟨17, 2⟩ 60000).toBaseIO).mapError toString
      check (wsHoverA.any (fun h => h.text.contains "hover-from-wsA"))
        s!"workspace A live hover failed: {repr (wsHoverA.map (·.text))}"
      let wsDoc2 ← IO.ofExcept <| (← (wsDoc1.change (mkWsDoc true)).toBaseIO).mapError toString
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics wsDoc2.toDocument 60000 none).toBaseIO).mapError toString
      let wsHoverB ← IO.ofExcept <| (← (wsDoc2.hover ⟨17, 2⟩ 60000).toBaseIO).mapError toString
      check (wsHoverB.any (fun h => h.text.contains "hover-from-wsB"))
        s!"workspace B live hover failed: {repr (wsHoverB.map (·.text))}"
      -- Undo back to workspace A's snapshot (same prefix content, same providerKey, different client sessionId):
      -- must NOT return workspace B's hover!
      let wsDocUndo ← IO.ofExcept <| (← (wsDoc2.change (mkWsDoc false)).toBaseIO).mapError toString
      discard <| IO.ofExcept <| (← (Rosetta.ProverProfiles.leanDiagnostics wsDocUndo.toDocument 60000 none).toBaseIO).mapError toString
      let wsHoverUndo ← IO.ofExcept <| (← (wsDocUndo.hover ⟨17, 2⟩ 60000).toBaseIO).mapError toString
      check (!(wsHoverUndo.any (fun h => h.text.contains "hover-from-wsB")))
        s!"workspace undo returned stale hover from workspace B: {repr (wsHoverUndo.map (·.text))}"
      runCachedUndoRecoveryTests hoverRoot mockLsp dropCancelFlag wsDocUndo
    finally
      let report ← hClient.close
      check report.complete s!"live hover LSP server close incomplete: {repr report.errors}"
    runJ1CachedUndoTest hoverRoot versoRoot mockLsp
  let checked ← IO.Process.output {
    cmd := "python3", args := #["tests/check_rendering.py", output.toString] }
  check (checked.exitCode == 0) s!"HTML regression: {checked.stdout}\n{checked.stderr}"
  IO.println checked.stdout

end VersoRosettaTests

def main (args : List String) : IO Unit := do
  match args with
  | [] => VersoRosettaTests.run
  | ["check-origins"] => VersoRosettaTests.checkCompiledOrigins (← IO.FS.realPath ".")
  | _ => throw (IO.userError "usage: VersoRosettaTests [check-origins]")
