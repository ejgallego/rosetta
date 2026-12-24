/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta
import RosettaTestSupport

open Lean Rosetta
open RosettaTestSupport (check range awaitNotification failsWith)

namespace RosettaTestSuite.Analysis

private def localDefinitionChecks (server : String) : EIO ClientError Unit := do
  let profile : ContextProfile := {
    key := "demo", languageId := "test"
    client := {
      command := "python3", args := #[server], root := "."
      initializationOptions := Json.mkObj [("mode", toJson "local-definition")] }
    overlay := AnalysisOverlay.static "/tmp/rosetta-analysis.mock"
    collectDiagnostics := fun _ _ => pure { coverage := "mock", diagnostics := #[
      { range := range 0 0 0 99, message := "source" },
      { range := range 0 99 1 0, message := "generated" }] } }
  let declaration : Request := {
    key := "decl", context := profile.key, kind := .code
    text := "x", origins := #[⟨"authored", 0, 0⟩] }
  let exact := { declaration with key := "exact", kind := .reference }
  let oversized := { exact with key := "oversized" }
  let bundle ← analyze #[profile] #[declaration, exact, oversized]
  let snapshot ← IO.ofExcept <| bundle.find declaration
  check (snapshot.diagnostics.map (·.range) == #[range 0 0 0 1] &&
    bundle.contexts[0]?.any (fun context =>
      context.generatedDiagnostics.map (·.range) == #[range 0 1 1 0]))
    "analysis did not normalize live diagnostic columns before saving source and generated ranges"
  for (request, endCharacter) in #[(exact, 1), (oversized, 99)] do
    let snapshot ← IO.ofExcept <| bundle.find request
    let #[query] := snapshot.queries | check false s!"{request.key}: expected one reference query"
    let .ok #[target] := query.definitions | check false s!"{request.key}: expected one definition target"
    check (target.uri == (System.Uri.pathToUri (← profile.overlay).document : String) &&
      target.range == range 0 0 1 0 && target.selectionRange == range 0 0 0 endCharacter)
      s!"{request.key}: analysis changed the reported definition target"
    check (query.localTargets == #["decl"])
      s!"{request.key}: expected local definition target decl, got {repr query.localTargets}"

private def analysisFailureChecks (server : String) : EIO ClientError Unit := do
  for mode in #["server-error", "disconnect", "protocol"] do
    let profile : ContextProfile := {
      key := "demo", languageId := "test"
      client := {
        command := "python3", args := #[server], root := "."
        initializationOptions := Json.mkObj [("mode", toJson "workspace"), ("tokenMode", toJson mode)] }
      overlay := AnalysisOverlay.static "/tmp/rosetta-analysis.mock"
      collectDiagnostics := fun _ _ => pure { coverage := "mock", diagnostics := #[] } }
    let request : Request := {
      key := "body", context := "demo", kind := .code
      text := "x", origins := #[⟨"authored", 0, 0⟩] }
    let result ← (analyze #[profile] #[request]).toBaseIO
    check (match mode, result with
      | "server-error", .ok bundle => bundle.requests[0]?.any (fun snapshot => snapshot.tokens matches .failed _)
      | "disconnect", .error (.documentCleanup _ _ .disconnected (some .disconnected)) => true
      | "protocol", .error (.protocol _) => true
      | _, _ => false) s!"analysis erased or misclassified {mode}: {repr result.toOption.isSome}"
private def analysisBudgetChecks (client : Client) (profile : ContextProfile) (code reference : Request) :
    EIO ClientError Unit := do
  let text := String.intercalate " " (List.replicate 40 "sample")
  let many := { code with text, origins := #[⟨"authored", 0, 0⟩] }
  let second := { many with key := "second" }
  let budgets : Array (AnalysisOptions × Nat) := #[({ maxQueriesPerCodeBlock := 0 }, 0),
    ({ maxQueriesPerCodeBlock := 2 }, 2), ({}, 32), ({ maxQueriesPerCodeBlock := 40 }, 40)]
  for (options, budget) in budgets do
    let before ← client.request "test/analysis-state" .null
    let previous ← IO.ofExcept <| before.getObjValAs? (Array Json) "requests"
    let result ← analyzeWithClient client profile #[many, second, reference] options
    let columns := (Array.range budget).map (· * 7)
    for request in #[many, second] do
      let snapshot ← IO.ofExcept <| result.find request
      check (match snapshot.tokens with | .ok spans => spans.size == 40 | _ => false)
        "query budget changed the semantic coloring"
      check (snapshot.queries.map (·.range) == columns.map (fun start => range 0 start 0 (start + 6)))
        s!"query budget {budget} did not select the first eligible tokens in each block"
    let ref ← IO.ofExcept <| result.find reference
    check (ref.queries.size == 1) "code query budget suppressed an explicit reference"
    let after ← client.request "test/analysis-state" .null
    let requests ← IO.ofExcept <| after.getObjValAs? (Array Json) "requests"
    let positions : Array Lsp.Position := columns.map (fun column => ⟨0, column⟩) ++
      columns.map (fun column => ⟨1, column⟩) ++ #[⟨2, 6⟩]
    let expected := positions.flatMap fun position =>
      #[(toJson "textDocument/hover", toJson position), (toJson "textDocument/definition", toJson position)]
    let calls := (requests.extract previous.size requests.size).map fun request =>
      (request.getObjValD "method", request.getObjValD "position")
    check (calls == #[(toJson "textDocument/semanticTokens/full", .null)] ++ expected)
      s!"query budget {budget} sent unexpected feature requests"

private def analysisTokenTypeChecks (client : Client) (profile : ContextProfile) (code reference : Request) :
    EIO ClientError Unit := do
  let code := { code with text := "Item arg operation", origins := #[⟨"authored", 0, 0⟩] }
  let spans : Array SemanticSpan := #[
    { range := range 0 0 0 4, tokenType := "struct", modifiers := #[] },
    { range := range 0 5 0 8, tokenType := "typeParameter", modifiers := #[] },
    { range := range 0 9 0 18, tokenType := "operator", modifiers := #[] }]
  let profile := { profile with collectDiagnostics := fun _ _ => pure {
    coverage := "fixture tokens", diagnostics := #[], tokens? := some (.ok spans) } }
  let cases : Array (AnalysisOptions × Array Lsp.Range) := #[
    ({}, #[range 0 0 0 4, range 0 5 0 8]),
    ({ queryTokenTypes := #["operator"] }, #[range 0 9 0 18]),
    ({ queryTokenTypes := #[] }, #[])]
  for (options, ranges) in cases do
    let bundle ← analyzeWithClient client profile #[code, reference] options
    let body ← IO.ofExcept <| bundle.find code
    let ref ← IO.ofExcept <| bundle.find reference
    check (body.queries.map (·.range) == ranges) "analysis selected the wrong token types to query"
    check (match body.tokens with | .ok actual => toJson actual == toJson spans | _ => false)
      "query token types changed semantic coloring"
    check (ref.queries.size == 1) "query token types suppressed an explicit reference"

private def checkAnalysisOverlay (overlay : Document) (text : String) : EIO ClientError Unit := do
  check ((← overlay.text) == text) "analysis closed or changed the caller overlay"
  let params := Json.mkObj [("textDocument", Json.mkObj [("uri", toJson overlay.uri)])]
  check ((← overlay.request "test/document-text" params) == toJson text)
    "analysis closed or changed the caller overlay on the server"

private def createSymlink (target link : System.FilePath) : IO Unit := do
  let result ← IO.Process.output { cmd := "ln", args := #["-s", target.toString, link.toString] }
  check (result.exitCode == 0) s!"cannot create fixture symlink: {result.stderr}"

private def analysisAliasChecks (client : Client) (profile : ContextProfile) (code reference : Request) :
    EIO ClientError Unit := do
  let root := client.config.root
  createSymlink (root / "src/lib.rs") (root / "linked.rs")
  createSymlink (root / "src") (root / "linked-src")
  let pathPairs : Array (System.FilePath × System.FilePath) := #[
    ("src/lib.rs", "src/./lib.rs"), ("src/lib.rs", "src/../src/lib.rs"), ("src/lib.rs", "linked.rs"),
    ("src/virtual.rs", "linked-src/virtual.rs")]
  let overlayText := "def sample := 1\n\ncheck sample;\n"
  for (canonical, alias) in pathPairs do
    for (callerPath, profilePath) in #[(canonical, alias), (alias, canonical)] do
      let uri := System.Uri.pathToUri (root / callerPath)
      let profileUri := System.Uri.pathToUri (root / profilePath)
      check (uri != profileUri) "fixture paths did not produce distinct wire URIs"
      let overlay ← client.openDocument uri profile.languageId overlayText
      try
        let aliased := { profile with overlay := AnalysisOverlay.static profilePath, collectDiagnostics := fun document cancel? => do
          check (document.uri == overlay.uri && document.version == overlay.version)
            "analysis did not borrow the original document handle"
          profile.collectDiagnostics document cancel? }
        let before ← client.request "test/analysis-state" .null
        check (← failsWith (analyzeWithClient client aliased #[code])
          (fun error => error matches .invalidInput "cannot replace a borrowed document overlay"))
          "analysis accepted different text through an alias"
        check (← failsWith (analyzeWithClient client { aliased with languageId := "other" }
          #[code, reference])
          (fun error => error matches .invalidInput "cannot change a borrowed document language"))
          "analysis accepted a different language through an alias"
        check (← failsWith (client.openDocument profileUri profile.languageId overlayText)
          (fun error => error matches .invalidInput _)) "opening an alias duplicated the original overlay"
        check ((← client.request "test/analysis-state" .null) == before)
          "alias validation sent document traffic"
        let bundle ← analyzeWithClient client aliased #[code, reference]
        let snapshot ← IO.ofExcept <| bundle.find reference
        let canonicalUri := System.Uri.pathToUri (root / canonical)
        check (snapshot.queries[0]?.any (fun query => match query.definitions with
          | .ok targets => targets[0]?.any (·.uri == canonicalUri) && query.localTargets == #[code.key]
          | _ => false)) "analysis lost the canonical definition or its local link through an alias"
        let after ← client.request "test/analysis-state" .null
        let previous ← IO.ofExcept <| before.getObjValAs? (Array Json) "requests"
        let requests ← IO.ofExcept <| after.getObjValAs? (Array Json) "requests"
        let features := requests.extract previous.size requests.size
        check (features.size == 5 && features.all (fun request => request.getObjValD "uri" == toJson uri))
          "feature requests did not preserve the caller's wire URI"
        check (after.getObjValD "openUris" == toJson #[uri] &&
          after.getObjValD "documentEvents" == before.getObjValD "documentEvents")
          "analysis changed the server overlay lifecycle through an alias"
        checkAnalysisOverlay overlay overlayText
      finally
        overlay.close

private def documentIdentityChecks (client : Client) (uri alias : String) : EIO ClientError Unit := do
  let path := (uri.drop "file://".length).copy
  let distinctUris := #[s!"file://rosetta.invalid{path}", s!"{uri}?view=preview", s!"{uri}#fragment",
    s!"untitled:{path}"]
  client.withDocument uri "test" "local overlay" fun localDocument => do
    let documents ← distinctUris.mapM fun distinct => client.openDocument distinct "test" distinct
    let state ← client.request "test/analysis-state" .null
    check (state.getObjValD "openUris" == toJson (#[uri] ++ distinctUris))
      "distinct document URIs did not open independently"
    for document in documents do
      checkAnalysisOverlay document document.uri
      document.close
    checkAnalysisOverlay localDocument "local overlay"
  let start ← IO.Promise.new (α := Unit)
  let openWhenReady (path : String) : EIO ClientError OwnedDocument := do
    IO.wait start.result!
    client.openDocument path "test" "competing overlay"
  let first ← EIO.asTask (openWhenReady uri) .dedicated
  let second ← EIO.asTask (openWhenReady alias) .dedicated
  start.resolve ()
  let winner ← match ← IO.wait first, ← IO.wait second with
    | .ok document, .error (.invalidInput _) | .error (.invalidInput _), .ok document => pure document
    | _, _ => throw <| ClientError.invalidInput "competing alias opens did not admit exactly one document"
  let state ← client.request "test/analysis-state" .null
  check (state.getObjValD "openUris" == toJson #[winner.uri])
    "competing alias opens sent multiple documents to the server"
  checkAnalysisOverlay winner "competing overlay"
  winner.close

private def diagnosticRoutingChecks (client : Client) : EIO ClientError Unit := do
  let root := client.config.root / "diagnostic-routing"
  IO.FS.createDir root
  let other := root / "other"
  IO.FS.writeFile other "replacement"
  let replaceTarget := fun path => IO.FS.removeFile path *> createSymlink other path
  let publish := fun uri (version? : Option Int) (message : String) =>
    discard <| client.request "test/publish-diagnostics" (Json.mkObj [
      ("uri", toJson uri), ("version", toJson version?),
      ("diagnostics", toJson #[({ range := range 0 0 0 1, message } : Lsp.Diagnostic)])])
  let checkSnapshot := fun (document : Document) version? message => do
    let snapshot ← document.diagnostics
    check (snapshot.any fun evidence =>
      evidence.version? == version? && evidence.diagnostics.map (·.message) == #[message])
      s!"expected {message} for {document.uri}, got {toJson snapshot}"
  let file := root / "plain+file"
  let alias := root / "alias"
  let encoded := System.Uri.pathToUri file
  let literal := encoded.replace "%2B" "+"
  IO.FS.writeFile file "original"
  createSymlink file alias
  client.withDocument (System.Uri.pathToUri alias) "test" "first" fun first => do
    replaceTarget file
    client.withDocument encoded "test" "second" fun second => do
      check (encoded != literal && first.version != second.version) "expected distinct URI spellings and versions"
      publish literal (some second.version) "lexical version"
      checkSnapshot second (some second.version) "lexical version"
      publish literal (some first.version) "canonical version"
      checkSnapshot first (some first.version) "canonical version"
      checkSnapshot second (some second.version) "lexical version"
      publish encoded (some first.version) "stale exact URI"
      checkSnapshot first (some first.version) "canonical version"
      checkSnapshot second (some second.version) "lexical version"

  let file := root / "shared+path"
  let upper := System.Uri.pathToUri file
  let lower := upper.replace "%2B" "%2b"
  let literal := upper.replace "%2B" "+"
  check (upper != lower && upper != literal && lower != literal) "expected three spellings of the same path"
  IO.FS.writeFile file "original"
  client.withDocument upper "test" "first" fun first => do
    replaceTarget file
    client.withDocument literal "test" "second" fun second => do
      publish upper none "first exact URI"
      publish literal none "second exact URI"
      publish lower none "ambiguous URI"
      checkSnapshot first none "first exact URI"
      checkSnapshot second none "second exact URI"
    publish lower none "unique URI"
    checkSnapshot first none "unique URI"

private def danglingDocumentChecks (config : ClientConfig) : EIO ClientError Unit := do
  let root := config.root
  let target := root / "src/dangling-target.rs"
  let link := root / "dangling.rs"
  let directory := root / "src/missing-directory"
  let directoryLink := root / "dangling-directory"
  createSymlink target link
  createSymlink directory directoryLink
  Client.withSession { config with initializationOptions := Json.mkObj [("mode", "scope")] } fun client => do
    let traffic := client.request "test/workspace-traffic" .null
    let unresolved (uri : String) : EIO ClientError Unit := do
      let rejected := fun error : ClientError => match error with
        | .invalidInput message => message.startsWith "cannot resolve symbolic link in local document path"
        | _ => false
      check (← failsWith (client.openDocument uri "test" "different text") rejected)
        "a dangling symlink admitted a caller overlay"
      check (← failsWith (client.withDocument uri "test" "different text" fun _ => pure ()) rejected)
        "a dangling symlink admitted a scoped overlay"
      check ((← client.document? uri).isNone) "an unresolved alias found a document"
    let checkDiagnostics (document : Document) : EIO ClientError Unit := do
      let some snapshot ← document.diagnostics | throw <| ClientError.protocol "missing virtual file diagnostics"
      check (snapshot.version? == some document.version &&
        snapshot.diagnostics.map (·.message) == #["current canonical warning"])
        "the virtual file lost the current versioned diagnostics"
    let overlayText := "virtual overlay"
    for (path, alias) in #[(target, link), (directory / "child.rs", directoryLink / "child.rs")] do
      let uri := System.Uri.pathToUri path
      let aliasUri := System.Uri.pathToUri alias
      let before ← traffic
      unresolved aliasUri
      check ((← traffic) == before) "an unresolved alias sent didOpen before its virtual target"
      let owner ← client.openDocument uri "test" overlayText
      try
        let opened ← traffic
        unresolved aliasUri
        check ((← traffic) == opened) "an unresolved alias sent another didOpen for the open virtual target"
        checkAnalysisOverlay owner overlayText
        checkDiagnostics owner
      finally
        owner.close
    -- A wire URI admitted while its link resolved remains usable after the target disappears.
    IO.FS.writeFile target "on disk"
    let uri := System.Uri.pathToUri target
    let aliasUri := System.Uri.pathToUri link
    let impossibleChild := System.Uri.pathToUri (target / "child.rs")
    check (← failsWith (client.openDocument impossibleChild "test" overlayText)
      (fun error => error matches .io (.inappropriateType ..)))
      "a filesystem error was treated as a missing virtual suffix"
    check ((← client.document? impossibleChild).isNone) "an invalid path found a document"
    let owner ← client.openDocument aliasUri "test" overlayText
    try
      let opened ← traffic
      IO.FS.removeFile target
      for requestedUri in #[uri, aliasUri] do
        client.withDocument requestedUri "test" overlayText fun borrowed =>
          check (borrowed.uri == owner.uri && borrowed.version == owner.version)
            "the admitted symbolic link lost its existing overlay after target removal"
        check (← failsWith (client.withDocument requestedUri "test" "different text" fun _ => pure ())
          (fun error => error matches .invalidInput "cannot replace a borrowed document overlay"))
          "the admitted symbolic link accepted conflicting text after target removal"
      check ((← traffic) == opened) "borrowing an admitted link sent another didOpen after target removal"
      checkDiagnostics owner
    finally
      owner.close

private def preCancelledSemanticTokensChecks (profile : ContextProfile) (uri : String) :
    EIO ClientError Unit :=
  Client.withSession profile.client fun client => do
    let document ← client.openDocument uri profile.languageId "test"
    check (← failsWith document.semanticTokens (fun error => error matches .unsupported _))
      "fixture unexpectedly advertised semantic tokens"
    let cancel ← Std.CancellationToken.new
    cancel.cancel
    let isCancelled := fun error => error matches ClientError.cancelled "textDocument/semanticTokens"
    check (← failsWith (document.semanticTokens (cancel? := some cancel)) isCancelled)
      "pre-cancelled semantic tokens checked capability support"
    document.close
    check (← failsWith (document.semanticTokens (cancel? := some cancel)) isCancelled)
      "pre-cancelled semantic tokens checked a stale document"
    check (← failsWith document.semanticTokens (fun error => error matches .staleDocument ..))
      "fixture document remained open after close"
    let state ← client.request "test/analysis-state" .null
    check (state.getObjValD "requests" == .arr #[] &&
      (← client.request "test/cancellations" .null) == .arr #[])
      "pre-cancelled semantic tokens sent request or cancellation traffic"

private def lastAnalysisRequestId (state : Json) (method : String) : EIO ClientError Json := do
  let requests ← IO.ofExcept <| state.getObjValAs? (Array Json) "requests"
  let some request := requests.back? | throw <| ClientError.protocol s!"missing analysis request {method}"
  check (request.getObjValD "method" == toJson method) s!"unexpected analysis request before {method}"
  IO.ofExcept <| request.getObjVal? "id"

private def analysisInterruptionChecks (profile : ContextProfile) (code : Request) (ownerUri : String) :
    EIO ClientError Unit := do
  for (tokenMode, method) in #[("hold-tokens", "textDocument/semanticTokens/full"),
      ("hold-hover", "textDocument/hover"), ("hold-definition", "textDocument/definition")] do
    let held := { profile with
      client := { profile.client with
        initializationOptions := Json.mkObj [("mode", "analysis"), ("tokenMode", toJson tokenMode)] } }
    Client.withSession held.client fun client => do
      let overlayText := code.text ++ "\n"
      let overlay ← client.openDocument ownerUri profile.languageId overlayText
      let cancel ← Std.CancellationToken.new
      let task ← EIO.asTask (analyzeWithClient client held #[code] { cancel? := some cancel }) .dedicated
      awaitNotification client "test/analysis-held"
      let before ← client.request "test/analysis-state" .null
      let cancelledId ← lastAnalysisRequestId before method
      let profileUri := System.Uri.pathToUri (client.config.root / (← profile.overlay).document)
      client.withDocument profileUri profile.languageId overlayText fun document =>
        check (document.uri == ownerUri && document.version == overlay.version)
          "overlapping scopes did not borrow the same alias handle"
      check ((← client.request "test/analysis-state" .null) == before)
        "overlapping scopes changed the active server overlay"
      cancel.cancel
      check (match ← IO.wait task with | .error (.cancelled actual) => actual == method | _ => false)
        s!"analysis did not propagate cancellation to {method}"
      let after ← client.request "test/analysis-state" .null
      check (after.getObjValD "requests" == before.getObjValD "requests")
        "analysis sent more feature requests after cancellation"
      check ((← client.request "test/cancellations" .null) == .arr #[cancelledId])
        s!"server did not receive cancellation for the active {method} request"
      checkAnalysisOverlay overlay overlayText
      overlay.close
      let started ← IO.monoMsNow
      check (← failsWith (analyzeWithClient client held #[code] { requestTimeoutMs? := some 500 })
        (fun error => match error with | .deadline actual => actual == method | _ => false))
        s!"analysis deadline did not reach {method}"
      check ((← IO.monoMsNow) - started < 3000) s!"{method} used the session timeout instead of the override"
      let expired ← client.request "test/analysis-state" .null
      let expiredId ← lastAnalysisRequestId expired method
      check (expired.getObjValD "openUris" == toJson (#[] : Array String)) "analysis deadline leaked its document"
      check (expiredId != cancelledId && (← client.request "test/cancellations" .null) == .arr #[cancelledId, expiredId])
        s!"server did not receive cancellation after the {method} deadline"
  let delayed := { profile with
    client := { profile.client with
      initializationOptions := Json.mkObj [("mode", "analysis"), ("tokenMode", "delay-features")] } }
  let bundle ← analyze #[delayed] #[code] { requestTimeoutMs? := some 650 }
  check (bundle.requests[0]?.any (·.queries.size == 1)) "analysis applied the per-request deadlines to the entire run"

private def analysisDiagnosticInterruptionCheck (profile : ContextProfile) (code : Request) :
    EIO ClientError Unit := do
  let method := "textDocument/diagnostic"
  let options := profile.client.initializationOptions.mergeObj (Json.mkObj [("holdFirstDiagnostic", toJson true)])
  let profile := { profile with
    client := { profile.client with initializationOptions := options }
    collectDiagnostics := fun document cancel? => do
      let params := Json.mkObj [("textDocument", Json.mkObj [("uri", toJson document.uri)])]
      let result ← document.request method params (cancel? := cancel?)
      let diagnostics ← IO.ofExcept <| result.getObjValAs? (Array Lsp.Diagnostic) "items"
      return { coverage := "pull", diagnostics } }
  Client.withSession profile.client fun client => do
    let cancel ← Std.CancellationToken.new
    let task ← EIO.asTask (analyzeWithClient client profile #[code] { cancel? := some cancel }) .dedicated
    awaitNotification client "test/analysis-held"
    let before ← client.request "test/analysis-state" .null
    let cancelledId ← lastAnalysisRequestId before method
    cancel.cancel
    check (match ← IO.wait task with | .error (.cancelled actual) => actual == method | _ => false)
      "analysis did not propagate cancellation to the diagnostic request"
    let after ← client.request "test/analysis-state" .null
    check (after.getObjValD "requests" == before.getObjValD "requests" &&
      after.getObjValD "openUris" == .arr #[]) "cancelled diagnostics admitted feature work or leaked its document"
    check ((← client.request "test/cancellations" .null) == .arr #[cancelledId])
      "server did not receive cancellation for the diagnostic request"
    let retried ← analyzeWithClient client profile #[code]
    check (retried.contexts[0]?.any (·.diagnosticCoverage == "pull") &&
      retried.requests[0]?.any (·.queries.size == 1)) "the reused session did not complete analysis"
    let state ← client.request "test/analysis-state" .null
    check (state.getObjValD "pid" == before.getObjValD "pid" &&
      state.getObjValD "openUris" == .arr #[]) "retry restarted the session or leaked its document"

private def suppliedTokensChecks (client : Client) (profile : ContextProfile) (code reference : Request) :
    EIO ClientError Unit := do
  let withTokens := fun tokens? => { profile with
    collectDiagnostics := fun _ _ => pure { coverage := "profile tokens", diagnostics := #[], tokens? } }
  let tokenRequests := fun state : Json =>
    ((state.getObjValAs? (Array Json) "requests").toOption.getD #[]).filter
      (fun request => request.getObjValD "method" == toJson "textDocument/semanticTokens/full")
  let count := fun state => (tokenRequests state).size
  let token := fun range => ({ range, tokenType := "keyword", modifiers := #[] } : SemanticSpan)
  let spans := #[token (range 0 0 0 3), token (range 2 0 2 5), token (range 2 6 2 12)]
  let before := count (← client.request "test/analysis-state" .null)
  let bundle ← analyzeWithClient client (withTokens (some (.ok spans))) #[code, reference]
  let body ← IO.ofExcept (bundle.find code)
  let ref ← IO.ofExcept (bundle.find reference)
  check (match body.tokens, ref.tokens with
    | .ok #[body], .ok #[ref] =>
      body.range == range 0 0 0 3 && ref.range == range 0 0 0 6 &&
        body.tokenType == "keyword" && ref.tokenType == "keyword"
    | _, _ => false) "profile tokens were not projected or included generated text"
  let invalid := withTokens (some (.ok #[token (range 2 0 2 5), token (range 2 1 2 2)]))
  check (← failsWith (analyzeWithClient client invalid #[code, reference])
    (fun error => error matches .protocol "overlapping or unordered semantic tokens"))
    "analysis did not validate supplied spans before excluding generated text"
  let unsupported ← analyzeWithClient client (withTokens (some .unsupported)) #[code, reference]
  check (unsupported.requests.all (fun request => request.tokens matches .unsupported))
    "analysis ignored an explicit unsupported outcome"
  check (count (← client.request "test/analysis-state" .null) == before)
    "supplied token outcomes issued a standard semantic-token request"
  discard <| analyzeWithClient client (withTokens none) #[code, reference]
  check (count (← client.request "test/analysis-state" .null) == before + 1)
    "absent token outcome did not use the standard semantic-token request"

private def analysisChecks (server : String) : EIO ClientError Unit := do
  let server ← IO.FS.realPath server
  IO.FS.withTempDir fun temporary => do
    let root ← IO.FS.realPath temporary
    IO.FS.createDirAll (root / "src")
    let file := root / "src/lib.rs"
    IO.FS.writeFile file "on disk"
    let uri := (System.Uri.pathToUri file : String)
    let code : Request := {
      key := "body", context := "demo", kind := .code, text := "def sample := 1\n"
      origins := #[⟨"authored", 10, 2⟩, ⟨"authored", 11, 0⟩] }
    let reference : Request := {
      key := "ref", context := "demo", kind := .reference, text := "sample"
      origins := #[⟨"authored", 20, 5⟩] }
    let profile : ContextProfile := {
      key := "demo", languageId := "test"
      client := {
        command := "python3", args := #[server.toString], root
        initializationOptions := Json.mkObj [("mode", "analysis")] }
      overlay := AnalysisOverlay.static "src/lib.rs"
      referenceEnvelope := fun _ => ("check ", ";")
      provenance := Json.mkObj [("revision", "fixture")]
      collectDiagnostics := fun document _ => do
        check (document.uri == uri) "relative document was not resolved against the client root"
        return { coverage := "fixture", completion := toJson true, diagnostics := #[
          { range := range 0 4 0 10, message := "source warning" },
          { range := range 2 0 2 5, message := "generated warning" },
          { range := range 0 10 2 8, message := "mixed warning" },
          { range := range 2 8 2 12, message := "reference warning" }] } }
    let shifted := { code with origins := code.origins.map fun origin => { origin with line := origin.line + 1 } }
    check (← failsWith (analyze #[profile] #[code, shifted])
      (fun error => error matches .invalidInput "conflicting request identity: body"))
      "live analysis deduplicated conflicting authored locations"
    let bundle ← analyze #[profile] #[code, reference, code]
    check (bundle.requests.size == 2 && bundle.contexts.size == 1) "analysis did not deduplicate requests"
    let body ← IO.ofExcept <| bundle.find code
    let ref ← IO.ofExcept <| bundle.find reference
    check (match body.tokens with | .ok spans => spans.size == 2 | _ => false)
      "successful semantic token projection was lost"
    check (body.queries.size == 1 &&
      body.diagnostics.map (fun diagnostic => (diagnostic.message, diagnostic.range)) ==
        #[("source warning", range 0 4 0 10), ("mixed warning", range 0 10 1 0)])
      "source query or diagnostic projection failed"
    check (ref.diagnostics.map (fun diagnostic => (diagnostic.message, diagnostic.range)) ==
      #[("mixed warning", range 0 0 0 2), ("reference warning", range 0 2 0 6)])
      "diagnostics did not keep the reference range and order"
    check (match ref.tokens with | .ok spans => spans.map (·.range) == #[range 0 0 0 6] | _ => false)
      "semantic coloring included the generated reference prefix"
    check (ref.queries[0]?.any fun query => match query.hover with
      | .ok (some hover) => hover.text == "mock hover sample"
      | _ => false) "reference hover was lost"
    check (ref.queries[0]?.any (·.localTargets == #["body"])) "reference did not link to the authored definition"
    check (bundle.contexts[0]?.any (fun observation =>
      observation.generatedDiagnostics.map (·.message) == #["generated warning", "mixed warning"] &&
      observation.provenance == profile.provenance && observation.completion == toJson true))
      "generated diagnostic or context evidence was lost"
    let replay ← IO.ofExcept <| bundle.toJsonString >>= Bundle.parseJson
    check (toJson replay == toJson bundle) "successful analysis did not survive JSON replay"
    let withoutDiagnostics := { profile with
      collectDiagnostics := fun _ _ => pure { coverage := "none", diagnostics := #[] } }
    Client.withSession profile.client fun client => do
      let before ← client.request "test/analysis-state" .null
      let again ← analyzeWithClient client profile #[code, reference]
      check (toJson again == toJson bundle) "session analysis changed the snapshot"
      let absolute := { profile with overlay := AnalysisOverlay.static file, client := { profile.client with root := root / "src" / ".." } }
      let canonical ← analyzeWithClient client absolute #[code, reference]
      check (toJson canonical == toJson bundle) "canonical root or absolute document changed the snapshot"
      let rootLink := root / "root-link"
      createSymlink root rootLink
      let linked := { profile with client := { profile.client with root := rootLink } }
      let fromLinkedRoot ← analyzeWithClient client linked #[code, reference]
      check (toJson fromLinkedRoot == toJson bundle) "symlinked profile root changed the snapshot"
      let state ← client.request "test/analysis-state" .null
      check (state.getObjValD "pid" == before.getObjValD "pid" &&
        state.getObjValD "openUris" == toJson (#[] : Array String)) "analysis restarted the session or leaked its document"
      let overlayText := "def sample := 1\n\ncheck sample;\n"
      let overlay ← client.openDocument uri "test" overlayText
      discard <| analyzeWithClient client profile #[code, reference]
      checkAnalysisOverlay overlay overlayText
      let failing := { profile with collectDiagnostics := fun document _ => do
        check (document.version == overlay.version) "analysis changed the caller overlay version"
        throw <| ClientError.invalidInput "fixture diagnostics failed" }
      check (← failsWith (analyzeWithClient client failing #[code, reference])
        (fun error => error matches .invalidInput "fixture diagnostics failed"))
        "analysis lost the caller's diagnostic error"
      checkAnalysisOverlay overlay overlayText
      check (← failsWith (analyzeWithClient client { profile with languageId := "other" } #[code, reference])
        (fun error => error matches .invalidInput "cannot change a borrowed document language"))
        "analysis accepted a caller overlay with a different language"
      check (← failsWith (analyzeWithClient client profile #[code])
        (fun error => error matches .invalidInput "cannot replace a borrowed document overlay"))
        "analysis accepted a caller overlay with different text"
      checkAnalysisOverlay overlay overlayText
      overlay.close
      let beforeMismatch ← client.request "test/analysis-state" .null
      check (← failsWith (analyzeWithClient client { profile with client := { profile.client with timeoutMs := 1 } } #[code])
        (fun error => error matches .invalidInput _)) "analysis accepted a mismatched session configuration"
      let missingRoot := { profile with client := { profile.client with root := root / "missing" } }
      check (← failsWith (analyzeWithClient client missingRoot #[code])
        (fun error => error matches .invalidInput _)) "missing profile root did not produce invalid input"
      -- Replacing the original workspace path with a symlink to another directory must not match.
      IO.FS.withTempDir fun swapTmp => do
        let wsA := swapTmp / "ws-a"
        let wsMoved := swapTmp / "ws-a-moved"
        let wsB := swapTmp / "ws-b"
        IO.FS.createDirAll wsA
        IO.FS.createDirAll wsB
        let cfgA : ClientConfig := { profile.client with root := wsA }
        Client.withSession cfgA fun clientA => do
          IO.FS.rename wsA wsMoved
          let ln ← IO.Process.output { cmd := "ln", args := #["-s", wsB.toString, wsA.toString] }
          check (ln.exitCode == 0) "could not replace workspace A with symlink to B"
          let profileA := { profile with client := cfgA }
          let profileB := { profile with client := { cfgA with root := wsB } }
          for swapped in #[profileA, profileB] do
            check (← failsWith (analyzeWithClient clientA swapped #[code])
              (fun error => error matches .invalidInput "analysis profile does not match the initialized client configuration"))
              "analyzeWithClient accepted a different workspace after the original root path was re-symlinked"
      check (← failsWith (analyzeWithClient client profile #[{ code with context := "other" }])
        (fun error => error matches .invalidInput _)) "session analysis accepted a different context"
      check ((← client.request "test/analysis-state" .null) == beforeMismatch)
        "analysis sent document traffic before validating the session or context"
      suppliedTokensChecks client profile code reference
      analysisTokenTypeChecks client profile code reference
      analysisAliasChecks client withoutDiagnostics code reference
      documentIdentityChecks client uri (System.Uri.pathToUri (root / "src/./lib.rs"))
      diagnosticRoutingChecks client
      danglingDocumentChecks client.config
      analysisBudgetChecks client withoutDiagnostics code reference
      let cancel ← Std.CancellationToken.new
      let cancelling := { withoutDiagnostics with collectDiagnostics := fun _ cancel? => do
        if let some token := cancel? then token.cancel
        return { coverage := "cancel", diagnostics := #[] } }
      let previous ← client.request "test/analysis-state" .null
      check (← failsWith (analyzeWithClient client cancelling #[code] { cancel? := some cancel })
        (fun error => error matches .cancelled "analysis")) "analysis ignored cancellation after the profile callback"
      let current ← client.request "test/analysis-state" .null
      check (current.getObjValD "requests" == previous.getObjValD "requests" &&
        current.getObjValD "openUris" == toJson (#[] : Array String))
        "cancelled callback admitted feature work or leaked its document"
      check ((← client.request "test/cancellations" .null) == .arr #[])
        "cancelling between feature requests sent a cancellation to the server"
    let noTokens := { profile with
      client := { profile.client with
        initializationOptions := Json.mkObj [("mode", "analysis"), ("tokenMode", "none")] } }
    let uncolored ← analyze #[noTokens] #[code, reference]
    check (uncolored.requests[0]?.any (fun snapshot => snapshot.queries.isEmpty &&
        (snapshot.tokens matches .unsupported)) &&
      uncolored.requests[1]?.any (·.queries[0]?.any (·.localTargets == #["body"])))
      "unsupported coloring suppressed an explicit reference"
    preCancelledSemanticTokensChecks noTokens uri
    let unavailable := { profile with client := { profile.client with command := "/missing-server" } }
    let cancel ← Std.CancellationToken.new
    cancel.cancel
    check (← failsWith (analyze #[unavailable] #[code] { cancel? := some cancel })
      (fun error => error matches .cancelled "analysis")) "pre-cancelled analysis started a server"
    let invalidOffset := { unavailable with referenceQueryOffset := fun _ => 1 }
    check (← failsWith (analyze #[invalidOffset] #[{ reference with text := "😀sample" }])
      (fun error => error matches .invalidInput _)) "analysis started a server for a split UTF-8 offset"
    let later := { profile with key := "later" }
    let laterReference := { reference with context := later.key }
    check (← failsWith (analyze #[unavailable] #[code, laterReference])
      (fun error => error matches .invalidInput "expected one profile for context later"))
      "analysis started a server before checking later context membership"
    check (← failsWith (analyze #[unavailable, later, later] #[code, laterReference])
      (fun error => error matches .invalidInput "expected one profile for context later"))
      "analysis started a server before checking later context uniqueness"
    check (← failsWith (analyze #[unavailable, later] #[code, { laterReference with origins := #[] }])
      (fun error => error matches .invalidInput "invalid authored line map: ref"))
      "analysis started a server before checking later authored origins"
    let later := { later with referenceQueryOffset := fun _ => 1 }
    check (← failsWith (analyze #[unavailable, later] #[code, { laterReference with text := "😀sample" }])
      (fun error => error matches .invalidInput "reference query offset is inside a UTF-8 character"))
      "analysis started a server before checking later reference offsets"
    -- A CRLF may span the boundary between generated and authored text.
    for (wrapper, input, offset) in #[("", "x\r\ny", 2), ("\r", "\ny", 0)] do
      let profile := { later with referenceEnvelope := fun _ => (wrapper, ""), referenceQueryOffset := fun _ => offset }
      let reference := { laterReference with text := input, origins := #[⟨"doc", 0, 0⟩, ⟨"doc", 1, 0⟩] }
      check (← failsWith (analyze #[unavailable, profile] #[code, reference])
        (fun error => error matches .invalidInput _))
        "analysis started a server for a query position inside a CRLF"
    analysisInterruptionChecks withoutDiagnostics code (System.Uri.pathToUri (root / "src/./lib.rs"))
    analysisDiagnosticInterruptionCheck profile code
    check ((← IO.FS.readFile file) == "on disk") "analysis changed the project file"
  IO.println "Analysis projection, replay, root paths, budgets, cancellation and session reuse passed"

public def run (server : String) : EIO ClientError Unit := do
  localDefinitionChecks server
  analysisFailureChecks server
  analysisChecks server

end RosettaTestSuite.Analysis
