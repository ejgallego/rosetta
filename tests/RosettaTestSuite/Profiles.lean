/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import RosettaProverProfiles
import RosettaTestSupport

open Lean Rosetta
open RosettaTestSupport (check range failsWith)

namespace RosettaTestSuite.Profiles

open ProverProfiles in
private def profileChecks : EIO ClientError Unit := do
  let options := Json.mkObj [
    ("checkOnSave", toJson true),
    ("custom", toJson "preserved"),
    ("cargo", Json.mkObj [("features", toJson #["custom-feature"]), ("buildScripts", Json.mkObj [
      ("invocationStrategy", toJson "per_workspace"), ("enable", toJson true)])]),
    ("diagnostics", Json.mkObj [("enable", toJson false), ("disabled", toJson #["example"])])]
  let config : Config := { client := {
    command := "unused", root := ".", initializationOptions := options
    experimentalCapabilities := Json.mkObj [("customExtension", toJson true), ("serverStatusNotification", toJson false)] } }
  let rust ← rustProfile "rust" { toConfig := config, document := "src/lib.rs" }
  let actual := rust.client.initializationOptions
  let scripts := (actual.getObjValD "cargo").getObjValD "buildScripts"
  let diagnosticOptions := actual.getObjValD "diagnostics"
  check (actual.getObjValD "custom" == toJson "preserved" &&
    (actual.getObjValD "cargo").getObjValD "features" == toJson #["custom-feature"] &&
    scripts.getObjValD "invocationStrategy" == toJson "per_workspace" &&
    scripts.getObjValD "enable" == toJson false &&
    actual.getObjValD "checkOnSave" == toJson false &&
    diagnosticOptions.getObjValD "enable" == toJson true &&
    diagnosticOptions.getObjValD "disabled" == toJson #["example"] &&
    rust.client.experimentalCapabilities.getObjValD "customExtension" == toJson true &&
    rust.client.experimentalCapabilities.getObjValD "serverStatusNotification" == toJson true)
    "Rust profile discarded caller configuration or failed to apply its policy"
  for (reference, offset) in #[("αλφα::step", "αλφα::".utf8ByteSize), ("math::β", 6),
      ("::math::r#type", 8), ("step(x::y)", 0)] do
    check (rust.referenceQueryOffset reference == offset) s!"incorrect Rust reference offset: {reference}"
  let coqOptions := Json.mkObj [("check_only_on_request", toJson true),
    ("eager_diagnostics", toJson true), ("send_diags", toJson false), ("max_errors", toJson (0 : Nat))]
  let coq ← coqProfile "rocq" {
    toConfig := { config with client := { config.client with initializationOptions := coqOptions } }
    document := "Probe.v" }
  let actual := coq.client.initializationOptions
  check (actual.getObjValD "max_errors" == toJson (0 : Nat) &&
    actual.getObjValD "check_only_on_request" == toJson false &&
    actual.getObjValD "eager_diagnostics" == toJson false &&
    actual.getObjValD "send_diags" == toJson true)
    "Rocq profile discarded the error limit or failed to apply its diagnostic policy"
  let invalid ← (rustClientConfig { config.client with initializationOptions := toJson true }).toBaseIO
  check (invalid matches .error (.invalidInput _)) "malformed profile options lost typed error"

open ProverProfiles in
private def directProfileChecks (server : String) : EIO ClientError Unit := do
  let server ← IO.FS.realPath server
  IO.FS.withTempDir fun root => do
    let mock := fun (prover : String) => ({
      command := "python3", args := #[server.toString], root
      initializationOptions := Json.mkObj [("mode", "profile"), ("prover", toJson prover)]
    } : ClientConfig)
    let file := root / "member"
    IO.FS.writeFile file "fixture"
    let uri := System.Uri.pathToUri file
    let text ← IO.FS.readFile file
    Client.withSession (← rustClientConfig (mock "rust")) fun client =>
      client.withDocument uri "rust" text fun doc => do
        let evidence ← rustDiagnostics doc 2000
        check (evidence.diagnostics.isEmpty &&
          evidence.completion.getObjValD "observedProcessStatus" == Json.mkObj [("quiescent", toJson true)] &&
          evidence.completion.getObjValD "admittedDocumentVersion" == toJson doc.version)
          "Layer 1 Rust did not observe status and pull current diagnostics"
    Client.withSession (← coqClientConfig (mock "coq")) fun client =>
      client.withDocument uri "coq" text fun doc => do
        let evidence ← coqDiagnostics doc 2000
        check (evidence.diagnostics.map (·.message) == #["coq diagnostic"] &&
          evidence.completion.getObjValD "version" == toJson doc.version &&
          (evidence.completion.getObjValD "completed").getObjValD "status" == toJson #["Yes"])
          "Layer 1 Rocq did not wait for final diagnostics before asking for completion"
    Client.withSession (← clangdClientConfig (mock "clangd")) fun client => do
      client.withDocument uri "c" text fun doc => do
        let evidence ← clangdDiagnostics doc 2000
        check (evidence.coverage == "clangd current-version push diagnostics" &&
          evidence.diagnostics.map (·.message) == #["clangd diagnostic"] &&
          evidence.completion.getObjValD "admittedDocumentVersion" == toJson doc.version)
          "Layer 1 clangd did not return current-version evidence"
      client.withDocument uri "c" "hold diagnostics" fun doc => do
        discard <| client.request "test/null" .null
        check ((← doc.diagnostics).any (·.version?.isNone)) "expected an unversioned diagnostic fixture"
        check (← failsWith (clangdDiagnostics doc 25)
          (fun error => error matches .deadline "clangd current-version diagnostics"))
          "clangd accepted unversioned diagnostics"
        let cancel ← Std.CancellationToken.new
        let waiting ← IO.Promise.new
        let task ← EIO.asTask (do
          waiting.resolve ()
          clangdDiagnostics doc 2000 (some cancel)) .dedicated
        IO.wait waiting.result!
        IO.sleep 20
        cancel.cancel
        check ((← IO.wait task) matches .error (.cancelled "clangd current-version diagnostics"))
          "clangd did not cancel its diagnostic wait"
    let config : IsabelleConfig := {
      executable := "./isabelle", root := root / ".", logic := "Pure", imports := #["Pure"]
      sessionDirectories := #["sessions"] }
    let isabelle ← isabelleClientConfig config
    check (isabelle.root == (← IO.FS.realPath root) && (System.FilePath.mk isabelle.command).isAbsolute &&
      isabelle.args == #["vscode_server", "-o", "vscode_pide_extensions=true", "-o",
        "vscode_caret_perspective=0", "-l", "Pure", "-n", "-d", "sessions"] &&
      isabelle.retainedNotificationMethods == #["PIDE/decoration"])
      "Layer 1 Isabelle lost session settings"
    check (← failsWith (isabelleClientConfig { config with imports := #[] })
      (fun error => error matches .invalidInput _)) "Layer 1 Isabelle accepted missing imports"
    let peer := mock "isabelle"
    Client.withSession { isabelle with
        command := peer.command, args := peer.args
        initializationOptions := peer.initializationOptions } fun client =>
      client.withDocument uri "isabelle" text fun doc => do
        discard <| client.request "test/null" .null
        check ((← doc.diagnostics).any (·.version? == some doc.version))
          "Layer 1 Isabelle did not admit its document"

open ProverProfiles in
private def clangdProfileChecks (server : String) : EIO ClientError Unit := do
  let server ← IO.FS.realPath server
  IO.FS.withTempDir fun root => do
    let root ← IO.FS.realPath root
    let database := root / "with spaces"
    let raw : ClientConfig := {
      command := "python3", args := #[server.toString], root
      initializationOptions := Json.mkObj [("mode", "analysis"), ("pushDiagnostics", toJson true)] }
    let configured ← clangdClientConfig { raw with root := "." } (some "build")
    let cwd ← IO.FS.realPath "."
    check (configured.args == raw.args ++ #["--offset-encoding=utf-16", "--background-index=false",
      s!"--compile-commands-dir={cwd / "build"}"])
      "relative clangd database was not resolved against the project root"
    let configured ← clangdClientConfig raw (some database) true
    check (configured.args == raw.args ++ #["--offset-encoding=utf-16", "--background-index",
      s!"--compile-commands-dir={database}"])
      "clangd lost the absolute database or background-index option"
    for flag in #["--compile-commands-dir", "--compile-commands-dir=other", "--background-index",
        "--background-index=false", "-background-index=0", "--offset-encoding", "--offset-encoding=utf-16",
        "-offset-encoding", "-offset-encoding=utf-8"] do
      check (← failsWith (clangdClientConfig { raw with args := raw.args.push flag })
        (fun error => error matches .invalidInput _)) s!"clangd accepted a conflicting flag: {flag}"
    check (← failsWith (clangdClientConfig raw (some ""))
      (fun error => error matches .invalidInput _)) "clangd accepted an empty database directory"

    let config : ClangdConfig := { client := raw, document := "fixture.cpp", preamble := "#define USER 1" }
    check (← failsWith (clangdProfile "bad" { config with languageId := "java" })
      (fun error => error matches .invalidInput _)) "clangd accepted an unsupported language ID"
    for kind in #["objective-c", "objective-cpp"] do
      check ((← clangdProfile kind { config with languageId := kind }).languageId == kind)
        "clangd rejected an Objective-C language ID"
    let overlay ← AnalysisOverlay.static "fixture.c" "before\n" "after\n"
    check (overlay.document == "fixture.c" && overlay.preamble == "before\n" && overlay.postamble == "after\n")
      "static overlay discarded its path or envelope"

    for (language, file) in #[("c", "fixture.c"), ("cpp", "fixture.cpp")] do
      let cpp := language == "cpp"
      let profile ← clangdProfile language { config with
        document := file, languageId := language, backgroundIndex := cpp
        compileCommandsDir? := some (if cpp then database else "build") }
      let expectedArgs := if cpp then #["--background-index", s!"--compile-commands-dir={database}"]
        else #["--background-index=false", s!"--compile-commands-dir={root / "build"}"]
      check (profile.client.args == raw.args ++ #["--offset-encoding=utf-16"] ++ expectedArgs)
        "clangd profile did not apply its client settings"
      let overlay ← profile.overlay
      check (overlay.document == file && overlay.postamble.isEmpty && overlay.preamble == "#define USER 1\n")
        "clangd did not compose its preamble"
      let withLineEnd ← clangdProfile language { config with preamble := config.preamble ++ "\n" }
      check ((← withLineEnd.overlay).preamble == overlay.preamble) "clangd duplicated the preamble newline"
      for (reference, offset) in #[("step", 0), ("arithmetic::step", 12), ("::arithmetic::step", 14),
          ("αλφα::β", "αλφα::".utf8ByteSize), ("::a::value2", 5), ("step(1)", 0),
          ("arithmetic::2step", 0), ("ns::r#type", 0), ("ns::::step", 0), ("ns::", 0)] do
        check (profile.referenceQueryOffset reference == offset) s!"incorrect clangd reference offset: {reference}"
      let code : Request := {
        key := "body", context := language, kind := .code
        text := if language == "c" then "int step(int n) { return n + USER; }"
          else "namespace arithmetic { int step(int n) { return n + USER; } }"
        origins := #[⟨"authored", 0, 0⟩] }
      let first := { code with
        key := "first", kind := .reference
        text := if language == "c" then "step" else "arithmetic::step" }
      let second := { first with
        key := "second"
        text := if language == "c" then "step" else "::arithmetic::step" }
      let between := { code with key := "between", text := "// between references" }
      let allocated ← IO.mkRef 0
      let texts ← IO.mkRef (#[] : Array (String × String))
      let profile := { profile with
        overlay := do
          let serial ← allocated.get
          allocated.set (serial + 1)
          pure { overlay with document := s!"{serial}-{file}", postamble := "// end overlay\n" }
        collectDiagnostics := fun doc cancel? => do
          let text ← doc.text
          texts.modify (·.push (doc.uri, text))
          profile.collectDiagnostics doc cancel? }
      Client.withSession profile.client fun client => do
        let before := "/* Ω😀 */ int "
        let column := before.utf16Length
        let utf16Uri := System.Uri.pathToUri (root / file)
        client.withDocument utf16Uri language (before ++ "x;") fun doc => do
          let hover ← doc.hover ⟨0, column⟩
          let definitions ← doc.definitions ⟨0, column⟩
          check (hover.any (·.text == "mock hover x") &&
            definitions.any (·.selectionRange == range 0 column 0 (column + 1)))
            "clangd positions after Unicode and emoji were not UTF-16"
        for serial in [0:2] do
          let bundle ← analyzeWithClient client profile #[code, first, between, second] { maxQueriesPerCodeBlock := 0 }
          check (bundle.contexts[0]?.any (fun c => c.languageId == language &&
            c.diagnosticCoverage == "clangd current-version push diagnostics"))
            "clangd did not record its language or diagnostic coverage"
          for reference in #[first, second] do
            let snapshot ← IO.ofExcept (bundle.find reference)
            check (match snapshot.queries with
              | #[{ hover := .ok (some hover), localTargets, .. }] =>
                hover.text == "mock hover step" && localTargets == #[code.key]
              | _ => false) "clangd did not query the final identifier in a reference"
          let some (uri, text) := (← texts.get)[serial]? | throw (.protocol "missing clangd overlay")
          let expected := overlay.preamble ++ code.text ++ "\n" ++
            "__attribute__((__unused__)) static void rosetta_reference_0(void) { (void)(" ++ first.text ++ "); }\n" ++
            between.text ++ "\n" ++
            "__attribute__((__unused__)) static void rosetta_reference_1(void) { (void)(" ++ second.text ++ "); }\n" ++
            "// end overlay\n"
          check (uri == System.Uri.pathToUri (root / s!"{serial}-{file}") && text == expected)
            "clangd did not compose distinct indexed reference wrappers in a fresh overlay"
      check ((← allocated.get) == 2) "analysis did not allocate a fresh overlay exactly once per run"

open ProverProfiles in
private def profileSpecChecks : EIO ClientError Unit := do
  IO.FS.withTempDir fun dir => do
    let sub := dir / "proj"
    IO.FS.createDir sub
    let realSub ← IO.FS.realPath sub
    -- 1. Context-keyed object JSON across all 5 built-in provers + ToJson/FromJson round-trip.
    let objJsonStr := "{
      \"rust\": {
        \"kind\": \"rust\",
        \"root\": \"proj\",
        \"document\": \"src/lib.rs\",
        \"env\": { \"RUST_LOG\": \"warn\", \"DROP_ME\": null },
        \"configuration\": { \"rust-analyzer\": { \"check\": false } },
        \"timeoutMs\": 45000,
        \"closeTimeoutMs\": 1200,
        \"provenance\": { \"owner\": \"test\" }
      },
      \"rocq\": {
        \"kind\": \"rocq\",
        \"root\": \"proj\",
        \"document\": \"Probe.v\"
      },
      \"c-demo\": {
        \"kind\": \"clangd\",
        \"root\": \"proj\",
        \"document\": \"demo.c\",
        \"languageId\": \"c\",
        \"compileCommandsDir\": \"build\",
        \"backgroundIndex\": true,
        \"preamble\": \"#include <stdint.h>\"
      },
      \"lean\": {
        \"kind\": \"lean4\",
        \"root\": \"proj\",
        \"document\": \"_Live.lean\",
        \"preamble\": \"open Nat\"
      },
      \"isabelle-terms\": {
        \"kind\": \"isabelle\",
        \"root\": \"proj\",
        \"executable\": \"./fake-isabelle\",
        \"logic\": \"HOL-Analysis\",
        \"sessionDirectories\": [\"sessions\"],
        \"imports\": [\"HOL-Analysis.Analysis\"],
        \"termReferences\": true,
        \"noBuild\": false,
        \"closeTimeoutMs\": 8000
      }
    }"
    let parsedJson ← EIO.ofExcept <| (Json.parse objJsonStr).mapError ClientError.invalidInput
    let specs ← EIO.ofExcept <| (parseProfileSpecs parsedJson).mapError ClientError.invalidInput
    check (specs.size == 5) s!"expected 5 parsed specs, got {specs.size}"
    for spec in specs do
      let rt ← EIO.ofExcept <| (fromJson? (α := ProfileSpec) (toJson spec)).mapError ClientError.invalidInput
      check (rt == spec) s!"ProfileSpec JSON round-trip mismatch for {spec.context}"
    let cfgFile := dir / "rosetta-profiles.json"
    IO.FS.writeFile cfgFile (toJson specs).pretty
    let profiles ← loadProfilesFromFile cfgFile
    check (profiles.size == 5) s!"expected 5 loaded profiles, got {profiles.size}"
    let byKey (k : String) : Option ContextProfile := profiles.find? (·.key == k)
    check ((byKey "rust").any fun p =>
        p.languageId == "rust" && p.client.command == "rust-analyzer" &&
        p.client.root == realSub && p.client.timeoutMs == 45000 &&
        p.client.closeTimeoutMs == 1200 && p.provenance == Json.mkObj [("owner", toJson "test")] &&
        p.client.env.contains ("RUST_LOG", some "warn") && p.client.env.contains ("DROP_ME", none))
      "loaded rust profile mismatch"
    check ((byKey "rocq").any fun p =>
        p.languageId == "coq" && p.client.command == "coq-lsp" && p.client.root == realSub)
      "loaded rocq profile mismatch"
    check ((byKey "c-demo").any fun p =>
        p.languageId == "c" && p.client.command == "clangd" &&
        p.client.args.contains "--background-index" &&
        p.client.args.contains s!"--compile-commands-dir={realSub / "build"}")
      "loaded clangd profile mismatch"
    check ((byKey "lean").any fun p =>
        p.languageId == "lean4" && p.client.command == "lean" &&
        p.client.args == #["--server"] && p.client.root == realSub)
      "loaded lean profile mismatch"
    let realDir ← IO.FS.realPath dir
    check ((byKey "isabelle-terms").any fun p =>
        p.languageId == "isabelle" &&
        p.client.command == (realDir / "./fake-isabelle").toString &&
        p.client.closeTimeoutMs == 8000 &&
        p.client.args.contains "HOL-Analysis" && !p.client.args.contains "-n" &&
        p.referenceEnvelope 0 == ("term \\<open>", "\\<close>"))
      "loaded isabelle-terms profile mismatch"
    -- Custom Lean command with omitted args does not inject `--server`; explicit args are preserved.
    let customLeanNoArgsJson ← EIO.ofExcept <| (Json.parse "{\"context\": \"l-wrap\", \"kind\": \"lean\", \"root\": \"proj\", \"command\": \"my-lean-wrapper\"}").mapError ClientError.invalidInput
    let customLeanNoArgsSpec ← EIO.ofExcept <| (fromJson? (α := ProfileSpec) customLeanNoArgsJson).mapError ClientError.invalidInput
    let customLeanNoArgs ← customLeanNoArgsSpec.toProfile (some dir)
    check (customLeanNoArgs.client.command == "my-lean-wrapper" && customLeanNoArgs.client.args.isEmpty)
      "custom lean command without args unexpectedly injected default args"
    let customLeanJson ← EIO.ofExcept <| (Json.parse "{\"context\": \"l2\", \"kind\": \"lean\", \"root\": \"proj\", \"command\": \"lake\", \"args\": [\"serve\"]}").mapError ClientError.invalidInput
    let customLeanSpec ← EIO.ofExcept <| (fromJson? (α := ProfileSpec) customLeanJson).mapError ClientError.invalidInput
    let customLean ← customLeanSpec.toProfile (some dir)
    check (customLean.client.command == "lake" && customLean.client.args == #["serve"])
      "custom lean command/args mismatch"
    -- Relative baseDir? resolves relative executable paths against IO.currentDir, not nested root.
    let relBase : System.FilePath ← do
      let cwd ← IO.FS.realPath (← IO.currentDir)
      let rec dropCommon : List String → List String → List String × List String
        | a :: as, b :: bs => if a == b then dropCommon as bs else (a :: as, b :: bs)
        | as, bs => (as, bs)
      let (remCwd, remDir) := dropCommon cwd.components dir.components
      let parts := remCwd.map (fun _ => "..") ++ remDir
      pure <| match parts with
        | [] => System.FilePath.mk "."
        | p :: ps => ps.foldl (fun acc seg => acc / System.FilePath.mk seg) (System.FilePath.mk p)
    check (!relBase.isAbsolute) s!"expected relative baseDir for test, got: {relBase}"
    let relSpec : ProfileSpec := {
      context := "rel-lean", kind := .lean, root := "nested/proj"
      command? := some "./bin/mock-lsp" }
    IO.FS.createDirAll (dir / "nested" / "proj")
    let relProfile ← relSpec.toProfile (some relBase)
    let expectedCmd := ((← IO.currentDir) / relBase / "./bin/mock-lsp").toString
    check ((System.FilePath.mk relProfile.client.command).isAbsolute &&
        relProfile.client.command == expectedCmd)
      s!"relative baseDir? did not produce absolute executable path: {relProfile.client.command}"
    -- 2. Strict rejection of unknown fields, mismatched fields, NULs, invalid imports, duplicates, missing roots.
    for (label, badJson) in #[
        ("unknown field", "{\"context\": \"r\", \"kind\": \"rust\", \"root\": \"proj\", \"document\": \"a.rs\", \"typo\": 1}"),
        ("isabelle field on rust", "{\"context\": \"r\", \"kind\": \"rust\", \"root\": \"proj\", \"document\": \"a.rs\", \"logic\": \"HOL\"}"),
        ("document on isabelle", "{\"context\": \"i\", \"kind\": \"isabelle\", \"root\": \"proj\", \"document\": \"A.thy\"}"),
        ("missing document on rust", "{\"context\": \"r\", \"kind\": \"rust\", \"root\": \"proj\"}"),
        ("both command and executable", "{\"context\": \"i\", \"kind\": \"isabelle\", \"root\": \"proj\", \"command\": \"a\", \"executable\": \"b\"}"),
        ("unknown kind", "{\"context\": \"x\", \"kind\": \"agda\", \"root\": \"proj\"}"),
        ("bad env value", "{\"context\": \"l\", \"kind\": \"lean\", \"root\": \"proj\", \"env\": {\"K\": 42}}"),
        ("NUL in config key", "{\"context\": \"l\", \"kind\": \"lean\", \"root\": \"proj\", \"configuration\": {\"a\\u0000b\": true}}"),
        ("NUL in preamble", "{\"context\": \"l\", \"kind\": \"lean\", \"root\": \"proj\", \"preamble\": \"open\\u0000Nat\"}"),
        ("empty isabelle imports", "{\"context\": \"i\", \"kind\": \"isabelle\", \"root\": \"proj\", \"imports\": []}"),
        ("quoted isabelle import", "{\"context\": \"i\", \"kind\": \"isabelle\", \"root\": \"proj\", \"imports\": [\"Bad\\\"Name\"]}"),
        ("mismatched map key", "{\"a\": {\"context\": \"b\", \"kind\": \"lean\", \"root\": \"proj\"}}"),
        ("duplicate contexts", "[{\"context\": \"l\", \"kind\": \"lean\", \"root\": \"proj\"}, {\"context\": \"l\", \"kind\": \"lean\", \"root\": \"proj\"}]")] do
      let parsed ← EIO.ofExcept <| (Json.parse badJson).mapError ClientError.invalidInput
      let res := if badJson.startsWith "[" || label == "mismatched map key" then
          parseProfileSpecs parsed |>.map (fun _ => ())
        else
          fromJson? (α := ProfileSpec) parsed |>.map (fun _ => ())
      check (res matches .error _) s!"ProfileSpec accepted invalid JSON ({label})"
    -- Direct constructor values also run shared ProfileSpec.validate during toProfile.
    for (label, badSpec) in #[
        ("blank command", ({ context := "l", kind := .lean, root := "proj", command? := some "  " } : ProfileSpec)),
        ("NUL command", ({ context := "l", kind := .lean, root := "proj", command? := some "a\x00b" } : ProfileSpec)),
        ("invalid env key", ({ context := "l", kind := .lean, root := "proj", env := #[("A=B", some "1")] } : ProfileSpec)),
        ("duplicate env key", ({ context := "l", kind := .lean, root := "proj", env := #[("A", some "1"), ("A", some "2")] } : ProfileSpec)),
        ("duplicate config key", ({ context := "l", kind := .lean, root := "proj", configuration := #[("s", toJson true), ("s", toJson false)] } : ProfileSpec)),
        ("NUL preamble", ({ context := "l", kind := .lean, root := "proj", preamble := "a\x00b" } : ProfileSpec)),
        ("lean with clangd languageId", ({ context := "l", kind := .lean, root := "proj", languageId? := some "cpp" } : ProfileSpec)),
        ("lean with clangd compileCommandsDir", ({ context := "l", kind := .lean, root := "proj", compileCommandsDir? := some "build" } : ProfileSpec)),
        ("lean with clangd backgroundIndex", ({ context := "l", kind := .lean, root := "proj", backgroundIndex := true } : ProfileSpec)),
        ("lean with isabelle logic", ({ context := "l", kind := .lean, root := "proj", logic := "ZF" } : ProfileSpec)),
        ("lean with isabelle imports", ({ context := "l", kind := .lean, root := "proj", imports := #["Complex_Main"] } : ProfileSpec)),
        ("lean with isabelle noBuild=false", ({ context := "l", kind := .lean, root := "proj", noBuild := false } : ProfileSpec)),
        ("rust with preamble", ({ context := "r", kind := .rust, root := "proj", document? := some "a.rs", preamble := "use std::fmt;" } : ProfileSpec)),
        ("missing root", ({ context := "l", kind := .lean, root := "does-not-exist" } : ProfileSpec))] do
      check (← failsWith (badSpec.toProfile (some dir)) (fun err => err matches .invalidInput _))
        s!"ProfileSpec.toProfile accepted invalid direct spec ({label})"

open ProverProfiles in
private def digestAndHoleChecks (server : String) : EIO ClientError Unit := do
  -- 1. Canonical contentHash: 16 lowercase hex chars, CRLF-normalized, change-sensitive.
  let hLf := Rosetta.contentHash "alpha\nbeta\n"
  let hCrlf := Rosetta.contentHash "alpha\r\nbeta\r\n"
  let hDiff := Rosetta.contentHash "alpha\ngamma\n"
  let isLowerHex (c : Char) : Bool := ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')
  check (hLf.length == 16 && hLf.all isLowerHex && hLf == hCrlf && hLf != hDiff)
    s!"Rosetta.contentHash invariant failed: lf={hLf}, crlf={hCrlf}, diff={hDiff}"
  let reqSnap : RequestSnapshot := {
    key := "k", context := "c", kind := .code, text := "alpha\r\nbeta\r\n"
    languageId := "lean4", tokens := .unsupported, diagnostics := #[], queries := #[] }
  let srcSnap : SourceSnapshot := {
    uri := "file:///tmp/a.lean", range := ⟨⟨0, 0⟩, ⟨2, 0⟩⟩, text := "alpha\nbeta\n"
    languageId := "lean4", tokens := .unsupported, diagnostics := #[], queries := #[] }
  check (reqSnap.contentHash == hLf && srcSnap.contentHash == hLf &&
      !reqSnap.hasObservedHoles && !srcSnap.hasObservedHoles)
    "snapshot contentHash or default hasObservedHoles mismatch"
  -- JSON omits `.unsupported` holes and decodes absent `"holes"` as `.unsupported`.
  check (!(toJson reqSnap).compress.contains "\"holes\"" && !(toJson srcSnap).compress.contains "\"holes\"")
    "unsupported holes should be omitted from JSON"
  let reqWithHole : RequestSnapshot := { reqSnap with
    holes := .ok #[{ kind := .proofHole, range := ⟨⟨0, 0⟩, ⟨0, 5⟩⟩, label := "sorry", detail := "test" }] }
  let srcWithHole : SourceSnapshot := { srcSnap with
    holes := .ok #[{ kind := .stub, range := ⟨⟨1, 0⟩, ⟨1, 4⟩⟩, label := "todo!", detail := "stub" }] }
  check (reqWithHole.hasObservedHoles && srcWithHole.hasObservedHoles)
    "hasObservedHoles returned false when holes present"
  let bundle : Bundle := {
    contexts := #[{
      key := "c", languageId := "lean4", diagnosticCoverage := "test"
      completion := .null, generatedDiagnostics := #[] }]
    requests := #[reqWithHole]
    excerpts := #[{ key := "ex", context := "c", target := .file "a.lean" none, snapshot := srcWithHole }] }
  let jsonStr ← EIO.ofExcept <| bundle.toJsonString.mapError ClientError.protocol
  let parsed ← EIO.ofExcept <| (Bundle.parseJson jsonStr).mapError ClientError.protocol
  check (parsed.requests[0]?.any (·.hasObservedHoles) && parsed.excerpts[0]?.any (·.snapshot.hasObservedHoles))
    "Bundle JSON round-trip lost observed holes"
  -- Validation rejects blank label, NUL in label/detail, and out-of-bounds range.
  for (label, badHole) in #[
      ("blank label", ({ kind := .proofHole, range := ⟨⟨0, 0⟩, ⟨0, 2⟩⟩, label := "  " } : ObservedHole)),
      ("NUL label", ({ kind := .proofHole, range := ⟨⟨0, 0⟩, ⟨0, 2⟩⟩, label := "a\x00b" } : ObservedHole)),
      ("NUL detail", ({ kind := .proofHole, range := ⟨⟨0, 0⟩, ⟨0, 2⟩⟩, label := "sorry", detail := "x\x00y" } : ObservedHole)),
      ("oob range", ({ kind := .proofHole, range := ⟨⟨9, 0⟩, ⟨9, 5⟩⟩, label := "sorry" } : ObservedHole))] do
    let badSnap := { srcSnap with holes := .ok #[badHole] }
    check (badSnap.validate matches .error _) s!"SourceSnapshot.validate accepted invalid hole ({label})"

  -- 2. Language-specific hole observers (Lean 4, Rocq, Isabelle, Rust).
  let leanSrc := String.intercalate "\n" [
    "-- sorry axiom admit",
    "/- nested /- sorry axiom -/ admit -/",
    "def s := \"sorry axiom\"",
    "def «sorry» := 1",
    "def sorry_count := 'a'",
    "def proj := Foo.sorry",
    "axiom ax1 : False",
    "theorem t1 : True := by sorry",
    "theorem t2 : True := by admit",
    "theorem t3 : True := by custom_macro"]
  let macroDiag : Lsp.Diagnostic := {
    range := ⟨⟨9, 8⟩, ⟨9, 10⟩⟩, severity? := some .warning
    message := "declaration uses 'sorry'" }
  let leanHoles := observeLeanHoles leanSrc #[macroDiag]
  let leanSummary := leanHoles.map fun h => (h.kind, h.label, h.range.start.line)
  check (leanSummary == #[(.assumption, "axiom", 6), (.proofHole, "sorry", 7),
      (.proofHole, "admit", 8), (.proofHole, "sorry", 9)])
    s!"observeLeanHoles mismatch: {repr leanSummary}"

  let coqSrc := String.intercalate "\n" [
    "(* Admitted. (* \"Admitted\" *) Axiom x : Prop. *)",
    "Definition s := \"Admitted \"\"Axiom\"\" admit\".",
    "Section S. Variable v : nat. Hypothesis h : True. End S.",
    "Definition p := Foo.admit.",
    "Axiom global_ax : False.",
    "Parameter param_p : nat.",
    "Conjecture conj_c : True.",
    "Lemma l1 : False. Proof. admit. Admitted."]
  let coqHoles := observeCoqHoles coqSrc
  let coqSummary := coqHoles.map fun h => (h.kind, h.label, h.range.start.line)
  check (coqSummary == #[(.assumption, "Axiom", 4), (.assumption, "Parameter", 5),
      (.assumption, "Conjecture", 6), (.proofHole, "admit", 7), (.proofHole, "Admitted", 7)])
    s!"observeCoqHoles mismatch: {repr coqSummary}"

  let isaSrc := String.intercalate "\n" [
    "(* sorry oops axiomatization *)",
    "text \\<open> nested \\<open> sorry oops \\<close> axiomatization \\<close>",
    "text ‹unicode ‹sorry› cartouche›",
    "definition s where \"s = \\<sorry>\"",
    "axiomatization where my_ax: \"False\"",
    "lemma l1: \"False\" sorry",
    "lemma l2: \"False\" oops"]
  let isaHoles := observeIsabelleHoles isaSrc
  let isaSummary := isaHoles.map fun h => (h.kind, h.label, h.range.start.line)
  check (isaSummary == #[(.assumption, "axiomatization", 4), (.proofHole, "sorry", 5),
      (.proofHole, "oops", 6)])
    s!"observeIsabelleHoles mismatch: {repr isaSummary}"
  let isaIdx := SourceIndex.ofString isaSrc
  let pideHoles := observeIsabellePideHoles isaIdx #[⟨⟨5, 18⟩, ⟨5, 23⟩⟩, ⟨⟨6, 18⟩, ⟨6, 22⟩⟩]
  let pideSummary := pideHoles.map fun h => (h.kind, h.label, h.range.start.line)
  check (pideSummary == #[(.assumption, "axiomatization", 4), (.proofHole, "sorry", 5),
      (.proofHole, "oops", 6)])
    s!"observeIsabellePideHoles mismatch: {repr pideSummary}"

  let rustSrc := String.intercalate "\n" [
    "// todo!() unimplemented!()",
    "/// doc comment todo!()",
    "/* nested /* todo!() */ unimplemented!() */",
    "const S1: &str = \"todo!()\";",
    "const S2: &str = r#\"unimplemented!() \"#;",
    "const B: &[u8] = b\"todo!()\";",
    "const C: char = '!';",
    "fn ok(todo: i32) -> bool { let r#todo = todo; r#todo != 0 }",
    "fn f<'a, 'b>(_x: &'a str, _y: &'b str) { todo!() }",
    "fn g() { std::unimplemented ! (); }"]
  let rustHoles := observeRustHoles rustSrc
  let rustSummary := rustHoles.map fun h => (h.kind, h.label, h.range.start.line)
  check (rustSummary == #[(.stub, "todo!", 8), (.stub, "unimplemented!", 9)])
    s!"observeRustHoles mismatch: {repr rustSummary}"

  -- 3. Projection & SourceSnapshot slice clipping of DiagnosticEvidence.holes.
  let serverPath ← IO.FS.realPath server
  IO.FS.withTempDir fun tmp => do
    let root ← IO.FS.realPath tmp
    let extFile := root / "ext.rs"
    IO.FS.writeFile extFile "fn a() { todo!() }\nfn b() {}\nfn c() { unimplemented!() }\n"
    let holeProfile : ContextProfile := {
      key := "hole-ctx", languageId := "rust"
      client := {
        command := "python3", args := #[serverPath.toString], root
        initializationOptions := Json.mkObj [("mode", "analysis")] }
      overlay := AnalysisOverlay.static "ext.rs"
      collectDiagnostics := fun doc _ => do
        let txt ← doc.text
        return { coverage := "mock", diagnostics := #[], holes := .ok (observeRustHoles txt) } }
    let r1 : Request := {
      key := "r1", context := "hole-ctx", kind := .code, text := "fn clean() {}\n"
      origins := #[⟨"a.lean", 0, 0⟩, ⟨"a.lean", 1, 0⟩] }
    let r2 : Request := {
      key := "r2", context := "hole-ctx", kind := .code, text := "fn wip() { todo!() }\n"
      origins := #[⟨"a.lean", 2, 0⟩, ⟨"a.lean", 3, 0⟩] }
    let exClean : SourceExcerptRequest := { key := "ex-b", context := "hole-ctx", target := .fileLines "ext.rs" 2 2 }
    let exStub : SourceExcerptRequest := { key := "ex-c", context := "hole-ctx", target := .fileLines "ext.rs" 3 3 }
    let res ← analyze #[holeProfile] #[r1, r2] { maxQueriesPerCodeBlock := 0 } #[exClean, exStub]
    let s1 ← EIO.ofExcept <| (res.find r1).mapError ClientError.invalidInput
    let s2 ← EIO.ofExcept <| (res.find r2).mapError ClientError.invalidInput
    let eb ← EIO.ofExcept <| (res.findExcerpt exClean).mapError ClientError.invalidInput
    let ec ← EIO.ofExcept <| (res.findExcerpt exStub).mapError ClientError.invalidInput
    check ((s1.holes matches .ok #[]) && !s1.hasObservedHoles) "clean request should have .ok #[] holes"
    check (match s2.holes with
      | .ok #[h] => h.kind == .stub && h.label == "todo!" && h.range == ⟨⟨0, 11⟩, ⟨0, 16⟩⟩
      | _ => false) s!"projected request hole mismatch: {(toJson s2.holes).compress}"
    check ((eb.snapshot.holes matches .ok #[]) && !eb.snapshot.hasObservedHoles)
      "clean excerpt slice should have .ok #[] holes"
    check (match ec.snapshot.holes with
      | .ok #[h] => h.kind == .stub && h.label == "unimplemented!" && h.range == ⟨⟨0, 9⟩, ⟨0, 23⟩⟩
      | _ => false) s!"clipped excerpt hole mismatch: {(toJson ec.snapshot.holes).compress}"

  -- 4. End-to-end real `lean --server` hole observation on requests and external file slices.
  IO.FS.withTempDir fun tmp => do
    let root ← IO.FS.realPath tmp
    IO.FS.writeFile (root / "ExtHoles.lean")
      "theorem extClean : True := trivial\ntheorem extHole : False := by sorry\n"
    let lp ← leanProfile "lean-holes" {
      client := { command := "lean", args := #["--server"], root, timeoutMs := 60000 } }
    let okReq : Request := {
      key := "ok", context := "lean-holes", kind := .code, text := "theorem ok : 1 = 1 := rfl\n"
      origins := #[⟨"a.lean", 0, 0⟩, ⟨"a.lean", 1, 0⟩] }
    let axReq : Request := {
      key := "ax", context := "lean-holes", kind := .code, text := "axiom myAx : Nat\n"
      origins := #[⟨"a.lean", 2, 0⟩, ⟨"a.lean", 3, 0⟩] }
    let exHole : SourceExcerptRequest := {
      key := "ex-hole", context := "lean-holes", target := .fileLines "ExtHoles.lean" 2 2 }
    let leanRes ← analyze #[lp] #[okReq, axReq] { maxQueriesPerCodeBlock := 0 } #[exHole]
    let okSnap ← EIO.ofExcept <| (leanRes.find okReq).mapError ClientError.invalidInput
    let axSnap ← EIO.ofExcept <| (leanRes.find axReq).mapError ClientError.invalidInput
    let exSnap ← EIO.ofExcept <| (leanRes.findExcerpt exHole).mapError ClientError.invalidInput
    check ((okSnap.holes matches .ok #[]) && !okSnap.hasObservedHoles)
      "clean Lean theorem unexpectedly reported holes"
    check (match axSnap.holes with
      | .ok #[h] => h.kind == .assumption && h.label == "axiom"
      | _ => false) s!"Lean axiom hole mismatch: {(toJson axSnap.holes).compress}"
    check (match exSnap.snapshot.holes with
      | .ok #[h] => h.kind == .proofHole && h.label == "sorry" && h.range == ⟨⟨0, 30⟩, ⟨0, 35⟩⟩
      | _ => false) s!"Lean excerpt sorry hole mismatch: {(toJson exSnap.snapshot.holes).compress}"

public def run (server : String) : EIO ClientError Unit := do
  profileChecks
  profileSpecChecks
  digestAndHoleChecks server
  directProfileChecks server
  clangdProfileChecks server

end RosettaTestSuite.Profiles
