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
        check (evidence.incompleteReason?.isNone && evidence.diagnostics.map (·.message) == #["coq diagnostic"] &&
          evidence.completion.getObjValD "version" == toJson doc.version &&
          (evidence.completion.getObjValD "completed").getObjValD "status" == toJson #["Yes"])
          "Layer 1 Rocq did not wait for final diagnostics before asking for completion"
    let coqFailed := { mock "coq" with initializationOptions :=
      (mock "coq").initializationOptions.mergeObj (Json.mkObj [("coqStatus", "Failed")]) }
    Client.withSession (← coqClientConfig coqFailed) fun client =>
      client.withDocument uri "coq" text fun doc => do
        let evidence ← coqDiagnostics doc 2000
        check (evidence.incompleteReason?.isSome && evidence.diagnostics.size == 1)
          "Rocq failed completion lost its status or diagnostics"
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
private def leanExternalBareCRChecks : EIO ClientError Unit := do
  IO.FS.withTempDir fun dir => do
    let root ← IO.FS.realPath dir
    let bareCrFile := root / "BareCR.lean"
    let crCrLfFile := root / "CRCRLF.lean"
    let lfFile := root / "LF.lean"
    let crlfFile := root / "CRLF.lean"
    let borrowedFile := root / "Borrowed.lean"
    IO.FS.writeFile bareCrFile "def foo := 0\rdef exampleTest : Nat := \"wrong\"\n"
    IO.FS.writeFile crCrLfFile "def foo := 0\r\r\ndef exampleTest : Nat := \"wrong\"\n"
    IO.FS.writeFile lfFile "def foo := 0\ndef exampleTest : Nat := \"wrong\"\n"
    IO.FS.writeFile crlfFile "def foo := 0\r\ndef exampleTest : Nat := \"wrong\"\r\n"
    IO.FS.writeFile borrowedFile "def placeholder : Nat := 0\n"
    let profile ← leanProfile "lean-cr" {
      client := { command := "lean", args := #["--server"], root, timeoutMs := 60000 } }
    let isBareCRErr : ClientError → Bool
      | .invalidInput msg => msg.contains "bare CR line ending"
      | _ => false
    Client.withSession profile.client fun client =>
      client.withDocumentSession fun session => do
        -- Disk files: bare CR and CR CR LF rejected on both .fileLines and whole .file.
        for (key, target) in #[
            ("bare-lines", SourceTarget.fileLines "BareCR.lean" 2 2),
            ("bare-whole", SourceTarget.file "BareCR.lean" none),
            ("crcrlf-lines", SourceTarget.fileLines "CRCRLF.lean" 2 2),
            ("crcrlf-whole", SourceTarget.file "CRCRLF.lean" none)] do
          check (← failsWith (session.captureExcerpt profile
                { key, context := "lean-cr", target } { maxQueriesPerCodeBlock := 0 }) isBareCRErr)
            s!"Lean external excerpt accepted bare CR ({key})"
        -- Disk files: LF and CRLF accepted and both report the Lean type mismatch on line 2.
        for (key, path) in #[("lf", "LF.lean"), ("crlf", "CRLF.lean")] do
          let captured ← session.captureExcerpt profile
            { key, context := "lean-cr", target := .fileLines path 2 2 }
            { maxQueriesPerCodeBlock := 0 }
          check (captured.snapshot.text == "def exampleTest : Nat := \"wrong\"" &&
              captured.snapshot.diagnostics.any fun d =>
                d.severity? == some .error && d.message.contains "Type mismatch")
            s!"Lean external excerpt ({key}) missed expected type mismatch: {repr (captured.snapshot.text, captured.snapshot.diagnostics.map (·.message))}"
        -- Borrowed caller overlays: bare CR and CR CR LF rejected; CRLF accepted with diagnostics.
        let borrowedUri := (System.Uri.pathToUri borrowedFile : String)
        for (label, text) in #[
            ("borrowed-bare-cr", "def foo := 0\rdef exampleTest : Nat := \"wrong\"\n"),
            ("borrowed-crcrlf", "def foo := 0\r\r\ndef exampleTest : Nat := \"wrong\"\n")] do
          let owned ← client.openDocument borrowedUri "lean4" text
          try
            check (← failsWith (session.captureExcerpt profile
                  { key := label, context := "lean-cr", target := .fileLines "Borrowed.lean" 2 2 }
                  { maxQueriesPerCodeBlock := 0 }) isBareCRErr)
              s!"Lean borrowed overlay accepted bare CR ({label})"
          finally
            owned.close
        let ownedCrlf ← client.openDocument borrowedUri "lean4"
          "def foo := 0\r\ndef exampleTest : Nat := \"wrong\"\r\n"
        try
          let captured ← session.captureExcerpt profile
            { key := "borrowed-crlf", context := "lean-cr", target := .fileLines "Borrowed.lean" 2 2 }
            { maxQueriesPerCodeBlock := 0 }
          check (captured.snapshot.diagnostics.any fun d =>
              d.severity? == some .error && d.message.contains "Type mismatch")
            s!"Lean borrowed CRLF overlay missed type mismatch: {repr (captured.snapshot.diagnostics.map (·.message))}"
        finally
          ownedCrlf.close

public def run (server : String) : EIO ClientError Unit := do
  profileChecks
  directProfileChecks server
  clangdProfileChecks server
  leanExternalBareCRChecks

end RosettaTestSuite.Profiles
