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

namespace RosettaTestSuite.WorkspaceAndSnapshots

private def assertCheck (condition : Bool) (message : String) : EIO ClientError Unit :=
  unless condition do throw <| ClientError.invalidInput message
private def snapshotInterruptionChecks (config : ClientConfig) (file : System.FilePath)
    (location : Lsp.Location) (text : String) : EIO ClientError Unit := do
  let method := "textDocument/semanticTokens/range"
  let request : Request := {
    key := "source", context := "workspace", kind := .code, text
    origins := #[⟨"authored", 0, 0⟩, ⟨"authored", 1, 0⟩] }
  let profile : ContextProfile := {
    key := request.context, languageId := "test-language", client := config, overlay := AnalysisOverlay.static file
    collectDiagnostics := fun document cancel? => do
      let snap ← snapshotRange document location.range { maxQueriesPerCodeBlock := 0, cancel? }
      check (match snap.tokens with
        | .ok spans => spans.any fun span => span.tokenType == "function" && span.range == range 0 7 0 14
        | _ => false)
        "diagnostic snapshot lost semantic coloring"
      return { coverage := "snapshot", diagnostics := #[] } }
  Client.withSession config fun client => do
    let cancel ← Std.CancellationToken.new
    client.notify "test/hold-next-token" .null
    let run (options : AnalysisOptions) := analyzeWithClient client profile #[request] options
    let task ← EIO.asTask (run { maxQueriesPerCodeBlock := 0, cancel? := some cancel }) .dedicated
    awaitNotification client "test/held-highlight"
    discard <| client.request "test/barrier" .null
    cancel.cancel
    check (match ← IO.wait task with | .error (.cancelled actual) => actual == method | _ => false)
      "diagnostic snapshot did not forward cancellation to its in-flight request"
    check ((← client.document? location.uri).isNone) "cancelled diagnostic snapshot leaked its overlay"
    let cancellations ← IO.ofExcept <| (← client.request "test/cancellations" .null).getArr?
    check (cancellations.size == 1) "server did not receive diagnostic snapshot cancellation"
    discard <| client.request "test/release-document" .null

    client.notify "test/hold-next-token" .null
    let started ← IO.monoMsNow
    check (← failsWith (snapshotLocation client profile.languageId location
        { maxQueriesPerCodeBlock := 0, requestTimeoutMs? := some 500 })
      (fun error => match error with | .deadline actual => actual == method | _ => false))
      "workspace snapshot did not forward its request deadline"
    check ((← IO.monoMsNow) - started < 3000) "workspace snapshot used the default deadline"
    check ((← client.document? location.uri).isNone) "expired workspace snapshot leaked its overlay"
    discard <| client.request "test/release-document" .null

    let bundle ← run { maxQueriesPerCodeBlock := 0 }
    check (bundle.contexts[0]?.any (·.diagnosticCoverage == "snapshot"))
      "analysis did not reuse the session after snapshot interruption"

private def featureInterruptionChecks (client : Client) (label method : String)
    (run : Nat → Option Std.CancellationToken → EIO ClientError α) : EIO ClientError Unit := do
  let hold (phase : String) := do
    let signal := s!"test/held/{label}/{method}/{phase}"
    client.notify "test/hold-feature" <| Json.mkObj [("method", toJson method), ("signal", toJson signal)]
    return signal
  let cancel ← Std.CancellationToken.new
  let signal ← hold "cancel"
  let task ← EIO.asTask (run 3000 (some cancel)) .dedicated
  awaitNotification client signal
  cancel.cancel
  check (match ← IO.wait task with | .error (.cancelled actual) => actual == method | _ => false)
    s!"{label} did not forward cancellation to {method}"
  let signal ← hold "timeout"
  let started ← IO.monoMsNow
  check (← failsWith (run 350 none)
    (fun error => match error with | .deadline actual => actual == method | _ => false))
    s!"{label} did not forward its deadline to {method}"
  check ((← IO.monoMsNow) - started < 2500) s!"{label} used the default deadline for {method}"
  awaitNotification client signal

private def snapshotRangeChecks (server : String) : EIO ClientError Unit :=
  Client.withSession {
      command := "python3", args := #[server], root := "."
      initializationOptions := Json.mkObj [("mode", toJson "analysis")] } fun client => do
    let uri := "file:///snapshot.cpp"
    let text := "outside\n😀abcdef word\nnext tail\nlast"
    let selection := range 1 4 2 7
    let owner ← client.openDocument uri "cpp" "old"
    check (owner.languageId == "cpp") "openDocument lost the language ID"
    let doc ← owner.change text
    check (doc.languageId == "cpp") "change lost the language ID"
    check (← failsWith (snapshotDocument owner.toDocument) (fun error => error matches .staleDocument ..))
      "snapshotDocument accepted a stale handle"
    check ((← client.document? uri).any (·.languageId == "cpp")) "document? lost the language ID"
    let pushed : Array Lsp.Diagnostic := #[
      { range := range 0 0 0 7, message := "outside" },
      { range := range 1 2 2 99, message := "overlap" }]
    discard <| client.request "test/publish-diagnostics" <| Json.mkObj [
      ("uri", toJson uri), ("version", toJson doc.version), ("diagnostics", toJson pushed)]
    client.withDocument uri "cpp" text fun borrowed => do
      check (borrowed.languageId == "cpp") "withDocument lost the borrowed language ID"
      let snapshot ← snapshotRange borrowed selection { maxQueriesPerCodeBlock := 1 }
      check (snapshot.uri == uri && snapshot.range == selection && snapshot.languageId == "cpp" &&
        snapshot.text == "cdef word\nnext ta") "snapshot did not slice the UTF-16 range exactly"
      check (match snapshot.tokens with
        | .ok spans => spans.map (·.range) == #[range 0 0 0 4, range 0 5 0 9, range 1 0 1 4, range 1 5 1 7]
        | _ => false) "semantic tokens were not clipped and projected"
      check (snapshot.diagnostics.size == 1 && snapshot.diagnostics[0]?.any (fun diagnostic =>
        diagnostic.message == "overlap" && diagnostic.range == range 0 0 1 7))
        "snapshot did not trim overlapping diagnostics to the slice"
      check (snapshot.queries.size == 1 && snapshot.queries[0]?.any (fun query =>
        query.range == range 0 0 0 4 && query.localTargets.isEmpty &&
        (match query.hover with | .ok (some hover) => hover.text == "mock hover abcdef" | _ => false) &&
        (match query.definitions with
          | .ok targets => targets[0]?.any fun target => target.selectionRange == range 1 2 1 8
          | _ => false)))
        "bounded queries lost their relative ranges or workspace definition targets"
      let filtered ← snapshotRange borrowed selection { queryTokenTypes := #["type"] }
      check (filtered.queries.isEmpty && toJson filtered.tokens == toJson snapshot.tokens)
        "queryTokenTypes affected coloring or failed to filter the queries"
      let evidence : DiagnosticEvidence := {
        coverage := "test", completion := .null
        diagnostics := #[{ range := range 2 5 2 9, message := "supplied" }]
        tokens? := some (.ok #[{ range := range 2 5 2 9, tokenType := "property", modifiers := #[] }]) }
      let supplied ← snapshotRange borrowed selection {} (some evidence)
      check (supplied.diagnostics[0]?.any (fun diagnostic =>
        diagnostic.message == "supplied" && diagnostic.range == range 1 5 1 7))
        "supplied diagnostics did not replace pushed diagnostics"
      check (match supplied.tokens with
        | .ok spans => spans.size == 1 && spans[0]?.any (fun span =>
            span.tokenType == "property" && span.range == range 1 5 1 7)
        | _ => false) "supplied tokens did not replace the RPC tokens"
      check (supplied.queries[0]?.any (fun query => match query.hover with
        | .ok (some hover) => hover.text == "mock hover tail" | _ => false))
        "queries did not use the supplied spans in workspace coordinates"
      let whole ← snapshotDocument borrowed { maxQueriesPerCodeBlock := 0 }
      check (whole.text == text && whole.range == (SourceIndex.ofString text).fullRange &&
        whole.diagnostics.size == 2 && whole.queries.isEmpty)
        "snapshotDocument did not capture the full admitted text"
      for invalid in #[range 1 1 1 4, range 1 0 4 0, range 2 0 1 0] do
        check (← failsWith (snapshotRange borrowed invalid)
          (fun error => error matches .invalidInput _)) "snapshot accepted an invalid document range"
      featureInterruptionChecks client "snapshotRange" "textDocument/hover" fun timeoutMs cancel? =>
        snapshotRange borrowed selection { requestTimeoutMs? := some timeoutMs, cancel? }
    doc.close
    client.withDocument uri "c" "word" fun opened =>
      check (opened.languageId == "c") "withDocument lost the new overlay's language ID"

private def hoverDecodingChecks (document : Document) (position : Lsp.Position) :
    EIO ClientError Unit := do
  let hoverResult (result : Json) := do
    document.client.notify "test/hover-result" result
    document.hover position
  let hover (contents : Json) := hoverResult (Json.mkObj [("contents", contents)])
  let marked := Json.mkObj [("language", "test-language"), ("value", "source")]
  let valid : Array (Json × String × String) := #[
    (Json.mkObj [("kind", "plaintext"), ("value", "plain")], "plaintext", "plain"),
    (Json.mkObj [("kind", "markdown"), ("value", "**rich**")], "markdown", "**rich**"),
    (.str "literal", "plaintext", "literal"),
    (marked, "plaintext", "source"),
    (.arr #[marked, .str "literal"], "plaintext", "source\n\nliteral")]
  for (contents, format, text) in valid do
    let result ← hover contents
    check (result.any (fun item => item.format == format && item.text == text))
      s!"Document.hover lost valid contents: {contents.compress}"

  let valueOnly := Json.mkObj [("value", "hello")]
  for contents in #[Json.mkObj [("kind", toJson (7 : Nat)), ("value", "hello")],
      Json.mkObj [("kind", "html"), ("value", "hello")],
      Json.mkObj [("kind", .null), ("language", "test-language"), ("value", "hello")],
      Json.mkObj [("kind", "markdown"), ("value", .bool true)],
      valueOnly, .arr #[valueOnly],
      .arr #[Json.mkObj [("language", .bool true), ("value", "source")]],
      .arr #[Json.mkObj [("language", "test-language")]], .bool true] do
    check (← failsWith (hover contents) (fun error => error matches .protocol _))
      s!"Document.hover accepted malformed contents: {contents.compress}"

  let withRange := fun value => Json.mkObj [("contents", "x"), ("range", value)]
  for validRange in #[.null, toJson (range 0 7 0 14)] do
    let result ← hoverResult (withRange validRange)
    check (result.any (·.text == "x")) "Document.hover lost contents with a valid optional range"
  check (← failsWith (hoverResult (withRange (.bool true))) (fun error => error matches .protocol _))
    "Document.hover accepted a malformed range"

private def workspaceFeatureChecks (config : ClientConfig) (uri text : String) :
    EIO ClientError Unit := Client.withSession { config with timeoutMs := 4000 } fun client => do
  let position : Lsp.Position := ⟨0, 9⟩
  let closed ← client.withDocument uri "test-language" text fun document => do
    let hover ← document.hover position
    check (hover.any (fun hover => hover.format == "plaintext" && hover.text == "MyType measure()\n\nIndexed member"))
      "Document.hover lost the MarkedString result"
    check ((← document.hover ⟨0, 0⟩).isNone) "Document.hover did not preserve null"
    hoverDecodingChecks document position
    featureInterruptionChecks client "hover" "textDocument/hover"
      (fun timeout cancel? => document.hover position timeout cancel?)
    return document
  check (← failsWith (closed.hover position)
    (fun error => match error with
      | .staleDocument uri version none => uri == closed.uri && version == closed.version
      | _ => false)) "Document.hover accepted a stale handle"

  let container := some "Container"
  let apis : Array (String × String × (String → Nat → Option Std.CancellationToken → EIO ClientError Unit)) := #[
    ("workspaceSymbols", "workspace/symbol", fun name timeout cancel? => discard <| client.workspaceSymbols name timeout cancel?),
    ("lookupSymbols", "workspace/symbol", fun name timeout cancel? => discard <| client.lookupSymbols name container timeout cancel?),
    ("lookupSymbol", "workspace/symbol", fun name timeout cancel? => discard <| client.lookupSymbol name container timeout cancel?),
    ("snapshotSymbol", "analysis", fun name timeout cancel? =>
      discard <| snapshotSymbol client "test-language" name container
        { maxQueriesPerCodeBlock := 0, requestTimeoutMs? := some timeout, cancel? })]
  let cancel ← Std.CancellationToken.new
  cancel.cancel
  for (label, preCancelMethod, run) in apis do
    check (← failsWith (run "measure" 3000 (some cancel))
      (fun error => match error with | .cancelled actual => actual == preCancelMethod | _ => false))
      s!"{label} accepted pre-cancelled work"
    featureInterruptionChecks client label "workspace/symbol" (run "measure")
    let deferred := if label == "workspaceSymbols" then "raw-defer" else "deferred"
    featureInterruptionChecks client label "workspaceSymbol/resolve" (run deferred)
  featureInterruptionChecks client "snapshotSymbol" "textDocument/semanticTokens/range"
    (fun timeout cancel? => snapshotSymbol client "test-language" "measure" container
      { maxQueriesPerCodeBlock := 0, requestTimeoutMs? := some timeout, cancel? })
  check ((← client.document? uri).isNone) "interrupted snapshotSymbol leaked its document"

/-- The indexed declaration starts at a return type whose definition is in another file.
The preceding Unicode comment and the CRLF terminator exercise exact source slicing. -/
private def snapshotSymbolChecks (config : ClientConfig) (expected : Lsp.Location) :
    EIO ClientError Unit := Client.withSession config fun client => do
  let container := some "Container"
  let (symbol, snapshot) ← snapshotSymbol client "cpp" "measure" container
  check (symbol == expected && snapshot.uri == symbol.uri && snapshot.range == symbol.range &&
    snapshot.text == "MyType measure();" && snapshot.languageId == "cpp")
    "symbol snapshot did not capture the indexed workspace slice"
  check (!snapshot.queries.isEmpty && snapshot.queries.all (·.localTargets.isEmpty))
    "symbol snapshot did not collect standalone queries"
  let warning : Lsp.Diagnostic := { range := range 0 16 0 23, message := "ready" }
  let (_, observed) ← snapshotSymbol client "cpp" "measure" container
      (collectDiagnostics? := some fun doc _ => do
        check (doc.languageId == "cpp" && doc.uri == expected.uri) "collector received a different document"
        pure { coverage := "test", completion := .null, diagnostics := #[warning] })
  check (observed.diagnostics[0]?.any (fun diagnostic =>
    diagnostic.message == "ready" && diagnostic.range == range 0 7 0 14))
    "symbol snapshot did not project the readiness evidence"
  for name in #["missing", "measure"] do
    check (← failsWith (snapshotSymbol client "cpp" name) (fun error => error matches .invalidInput _))
      "symbol snapshot accepted missing or ambiguous symbols"
  featureInterruptionChecks client "snapshotSymbol" "workspace/symbol" fun timeoutMs cancel? =>
    snapshotSymbol client "cpp" "measure" container { requestTimeoutMs? := some timeoutMs, cancel? }
  let cancel ← Std.CancellationToken.new
  check (← failsWith
    (snapshotSymbol client "cpp" "measure" container { cancel? := some cancel }
      (some fun _ cancel? => do
        let some token := cancel? | throw (.invalidInput "missing collector cancellation")
        token.cancel
        pure { coverage := "test", completion := .null, diagnostics := #[] }))
    (fun error => error matches .cancelled _)) "symbol snapshot did not honor collector cancellation"
  check ((← client.document? symbol.uri).isNone) "symbol snapshots left their scoped overlay open"
  -- A live modified overlay must be borrowed instead of re-reading stale disk text.
  let modified := "/* 😀 */ Edited measure();\r\n"
  let live ← client.openDocument expected.uri "cpp" modified
  try
    let (liveSymbol, liveSnapshot) ← snapshotSymbol client "cpp" "measure" container
    check (liveSymbol == expected && liveSnapshot.text == "Edited measure();" &&
      liveSnapshot.range == expected.range)
      "symbol snapshot did not borrow the live modified overlay"
    let emptyRange := range 0 9 0 9
    let emptySnap ← snapshotRange live.toDocument emptyRange {}
      (some { coverage := "test", completion := .null, diagnostics := #[] })
    check (emptySnap.text.isEmpty && emptySnap.range == emptyRange && emptySnap.diagnostics.isEmpty)
      "empty slice snapshot did not preserve an empty range"
    let eofPos := (SourceIndex.ofString modified).endPosition
    let eofRange : Lsp.Range := ⟨eofPos, eofPos⟩
    let point : Lsp.Diagnostic := { range := eofRange, message := "eof" }
    let eofSnap ← snapshotRange live.toDocument eofRange {}
      (some { coverage := "test", completion := .null, diagnostics := #[point] })
    check (eofSnap.text.isEmpty && eofSnap.range == eofRange &&
      eofSnap.diagnostics.size == 1 && eofSnap.diagnostics[0]!.range == range 0 0 0 0)
      "EOF empty slice snapshot did not project a point diagnostic"
  finally
    live.close
  check ((← client.document? symbol.uri).isNone) "closed live overlay remained admitted"

def workspaceChecks (server : String) : EIO ClientError Unit :=
  IO.FS.withTempFile fun indexHandle indexFile => IO.FS.withTempFile fun targetHandle targetFile => do
    let symbolText := "/* 😀 */ MyType measure();\r\n"
    indexHandle.putStr symbolText
    indexHandle.flush
    targetHandle.putStr "struct MyType {};\nMyType measure();\nMyType measure(int);\n"
    targetHandle.flush
    let sourceUri := (System.Uri.pathToUri indexFile : String)
    let targetUri := (System.Uri.pathToUri targetFile : String)
    let indexedLocation : Lsp.Location := { uri := sourceUri, range := range 0 9 0 26 }
    let container := some "Container"
    let workspaceConfig (uri : String) (options : List (String × Json)) : ClientConfig := {
        command := "python3", args := #[server], root := "."
        initializationOptions := Json.mkObj <| [
          ("mode", toJson "workspace"), ("sourceUri", toJson uri), ("targetUri", toJson targetUri)] ++ options }
    workspaceFeatureChecks (workspaceConfig sourceUri []) sourceUri symbolText
    snapshotSymbolChecks (workspaceConfig sourceUri []) indexedLocation
    let rangeOnly := workspaceConfig sourceUri [
      ("tokenMode", "range"), ("expectedTokenRange", toJson indexedLocation.range)]
    Client.withSession rangeOnly fun client => do
      let (_, indexed) ← snapshotSymbol client "cpp" "measure" container
      let direct ← client.withDocument sourceUri "cpp" symbolText fun doc =>
        snapshotRange doc indexedLocation.range
      for snapshot in #[indexed, direct] do
        assertCheck (match snapshot.tokens with
          | .ok spans => spans.map (·.range) == #[range 0 0 0 6, range 0 7 0 14]
          | _ => false) "range-only server did not color the requested slice"
        assertCheck (snapshot.queries.size == 2 && snapshot.queries[0]?.any (fun query =>
          query.range == range 0 0 0 6 &&
          (match query.hover with | .ok (some hover) => hover.text.startsWith "MyType" | _ => false) &&
          (match query.definitions with
            | .ok targets => targets[0]?.any (·.uri == targetUri)
            | _ => false))) "range-only tokens did not drive successful hover and definition queries"
    IO.FS.withTempFile fun shortHandle shortFile => do
      let shortText := "/* 😀 */ MyType"
      shortHandle.putStr shortText
      shortHandle.flush
      let shortUri := (System.Uri.pathToUri shortFile : String)
      let oversized := { indexedLocation with uri := shortUri }
      Client.withSession (workspaceConfig shortUri [("tokenMode", "none")]) fun client => do
        let (symbol, snapshot) ← snapshotSymbol client "cpp" "measure" container
        assertCheck (symbol == oversized && snapshot.range == range 0 9 0 15 &&
          snapshot.text == "MyType") "symbol snapshot did not preserve the original match and clamp its slice"
        client.withDocument shortUri "cpp" shortText fun doc => do
          assertCheck (← failsWith (snapshotRange doc oversized.range)
            (fun error => error matches .invalidInput _)) "caller-supplied snapshot range was clamped"
    Client.withSession { workspaceConfig sourceUri [] with
        retainedNotificationMethods := #["test/status", "test/null-status", "missing/readiness"] } fun client => do
      assertCheck ((← client.latestNotification "test/status").any (fun params =>
        (params.getObjValAs? Bool "ready").toOption == some false))
        "notification sent during initialization was lost"
      let location ← client.lookupSymbol "measure" container
      assertCheck (location == indexedLocation) "lookup did not return the indexed location"
      assertCheck ((← client.lookupSymbols "measure" container) == #[indexedLocation])
        "exact workspace matches included a duplicate or another container"
      let secondLocation := { indexedLocation with range := range 0 10 0 26 }
      assertCheck ((← client.lookupSymbols "measure") == #[indexedLocation, secondLocation])
        "exact workspace matches omitted ambiguity or changed server order"
      assertCheck ((← client.lookupSymbols "missing").isEmpty)
        "exact workspace matches did not return an empty array for a missing symbol"
      assertCheck (← failsWith (client.lookupSymbol "missing")
        (fun error => error matches .invalidInput _)) "lookup accepted a missing symbol"
      assertCheck (← failsWith (client.lookupSymbol "measure")
        (fun error => error matches .invalidInput _)) "unqualified lookup accepted ambiguous addresses"
      assertCheck (← failsWith (client.lookupSymbol "" container)
        (fun error => error matches .invalidInput _)) "lookup accepted an empty symbol name"
      assertCheck (← failsWith (client.lookupSymbol "empty-container" (some ""))
        (fun error => error matches .invalidInput _)) "lookup accepted an empty supplied container"
      let literal ← client.lookupSymbol " literal::measure " (some " Parent::Container ")
      assertCheck (literal == indexedLocation) "lookup did not use the literal symbol name and container"
      assertCheck (← failsWith (client.lookupSymbol " literal::measure " (some "Parent::Container"))
        (fun error => error matches .invalidInput _)) "lookup accepted a different container spelling"
      let raw ← client.workspaceSymbols "raw-defer"
      assertCheck (raw.size == 1 && (raw[0]?).any (fun symbol =>
        symbol.name == "raw-deferred" && symbol.containerName?.isNone &&
          symbol.location.uri == sourceUri && symbol.location.range == range 0 0 0 5))
        "raw workspace search filtered or failed to resolve a fuzzy candidate"
      let deferred ← client.lookupSymbol "deferred" container
      assertCheck (deferred.uri == sourceUri && deferred.range == range 0 0 0 5)
        "lookup did not resolve the deferred exact match amid irrelevant candidates"
      assertCheck (← failsWith (client.lookupSymbol "deferred" (some "Other"))
        (fun error => error matches .protocol _)) "lookup hid a malformed resolution for a matching symbol"
      assertCheck (← failsWith (client.lookupSymbol "deferredMore" container)
        (fun error => error matches .server (-32097) _ _)) "lookup hid a server error for a matching symbol"
      for name in #["bad-name", "bad-container"] do
        assertCheck (← failsWith (client.lookupSymbol name container)
          (fun error => error matches .protocol _)) s!"lookup hid an invalid workspace symbol identity: {name}"
      for name in #["bad-uri", "bad-range"] do
        assertCheck (← failsWith (client.lookupSymbol name container)
          (fun error => error matches .protocol _)) s!"lookup hid an invalid workspace symbol location: {name}"
      for name in #["bad-deferred-kind", "bad-deferred-container", "bad-deferred-tags"] do
        assertCheck (← failsWith (client.lookupSymbols name) (fun error => error matches .protocol _))
          s!"exact lookup failed to reject a malformed deferred symbol before resolving it: {name}"
        assertCheck (← failsWith (client.workspaceSymbols name) (fun error => error matches .protocol _))
          s!"raw lookup failed to reject a malformed deferred symbol before resolving it: {name}"
      for name in #["change-name", "change-kind", "change-container", "change-uri", "reverse-range",
                    "reversed-location"] do
        assertCheck (← failsWith (client.lookupSymbols name) (fun error => error matches .protocol _))
          s!"exact lookup accepted an inconsistent workspace symbol: {name}"
        assertCheck (← failsWith (client.workspaceSymbols name) (fun error => error matches .protocol _))
          s!"raw lookup accepted an inconsistent workspace symbol: {name}"
      let completed ← client.workspaceSymbols "complete-container"
      assertCheck (completed.size == 1 && completed[0]?.any (·.containerName? == some "Other"))
        "resolution could not supply a previously absent container"
      assertCheck ((← client.lookupSymbols "complete-container" (some "Other")).isEmpty)
        "exact lookup matched a container that was absent before resolution"
      let remoteUri := sourceUri.replace "file:///" "file://authority/"
      assertCheck (← failsWith (snapshotLocation client "test-language" { indexedLocation with uri := remoteUri }
          { maxQueriesPerCodeBlock := 0 })
        (fun error => error matches .unsupported _)) "a remote authority could read a local path"
      let traffic ← client.request "test/workspace-traffic" .null
      assertCheck (traffic == Json.mkObj [("documentOpens", toJson 0), ("definitionRequests", toJson 0)])
        s!"workspace lookup sent document traffic: {traffic}"
      let tokensOnly : AnalysisOptions := { maxQueriesPerCodeBlock := 0 }
      let (symLoc, source) ← snapshotSymbol client "test-language" "measure" container tokensOnly
      let locSnap ← snapshotLocation client "test-language" indexedLocation tokensOnly
      assertCheck (symLoc == indexedLocation && toJson source == toJson locSnap)
        "symbol snapshot differed from the location snapshot at the indexed location"
      assertCheck (source.uri == indexedLocation.uri && source.range == indexedLocation.range &&
        source.languageId == "test-language" && source.text == "MyType measure();")
        "symbol snapshot did not preserve the indexed declaration"
      assertCheck (match source.tokens with
        | .ok spans => spans.any fun span => span.tokenType == "function" &&
            span.range == range 0 7 0 14 && span.modifiers == #["declaration"]
        | _ => false) "semantic coloring was lost"
      assertCheck ((← client.document? sourceUri).isNone) "reading the indexed source left its document open"
      let traffic ← client.request "test/workspace-traffic" .null
      assertCheck ((traffic.getObjValAs? Nat "definitionRequests").toOption == some 0)
        s!"reading source sent a definition request: {traffic}"
      client.withDocument sourceUri "test-language" symbolText fun document => do
        let scopedSnap ← snapshotRange document indexedLocation.range tokensOnly
        assertCheck (toJson scopedSnap == toJson locSnap)
          "the scoped snapshot lost the workspace range or semantic coloring"
        let #[definition] ← document.definitions indexedLocation.range.start
          | throw <| ClientError.invalidInput "explicit navigation lost the type definition target"
        assertCheck (definition.uri == targetUri && definition.range == range 0 0 0 17 &&
          definition.selectionRange == range 0 7 0 13 &&
          definition.originSelectionRange? == some (range 0 9 0 15)) "type definition link ranges were ignored"
        let typeSource ← snapshotLocation client "test-language" { uri := definition.uri, range := definition.range } tokensOnly
        assertCheck (typeSource.text == "struct MyType {};")
          "explicit navigation did not lead to the type declaration"
        let #[first, second] ← document.definitions ⟨0, 16⟩
          | throw <| ClientError.invalidInput "explicit navigation lost multiple definition targets"
        assertCheck (first.uri == targetUri && first.range == range 1 7 1 14 &&
          second.uri == targetUri && second.range == range 2 7 2 14)
          "explicit navigation changed the locations of the overloaded declarations"
      -- Workspace helpers must prefer an admitted overlay and borrow it.
      let overlayText := "/* 😀 */ MyType collect();\r\n"
      let overlay ← client.openDocument sourceUri "test-language" overlayText
      check (← failsWith (overlay.semanticTokens (sourceIndex? := some (SourceIndex.ofString symbolText)))
        (fun error => error matches .invalidInput _))
        "token decoding accepted the disk index for a different unsaved overlay"
      assertCheck ((← client.lookupSymbol "measure" container) == indexedLocation)
        "workspace lookup depended on the overlay contents"
      check (← failsWith (snapshotSymbol client "another-language" "measure" container tokensOnly)
        (fun error => error matches .invalidInput "cannot change a borrowed document language"))
        "source highlighting accepted an overlay with a different language"
      let (_, overlaid) ← snapshotSymbol client "test-language" "measure" container tokensOnly
      assertCheck (overlaid.text == "MyType collect();")
        "workspace helper ignored the open overlay"
      assertCheck ((← overlay.text) == overlayText) "workspace helper closed a borrowed document"
      let borrowed ← client.withDocument sourceUri "test-language" overlayText fun document => pure document.version
      assertCheck (borrowed == overlay.version) "identical overlay was reopened"
      let mismatch ← (client.withDocument sourceUri "test-language" "other" fun _ => pure ()).toBaseIO
      assertCheck (match mismatch with | .error (.invalidInput _) => true | _ => false)
        "scoped helper replaced a borrowed overlay"
      check (← failsWith (client.withDocument sourceUri "another-language" overlayText fun _ => pure ())
        (fun error => error matches .invalidInput "cannot change a borrowed document language"))
        "scoped helper accepted identical text with a different language"
      client.notify "test/hold-next-token" .null
      let highlighting ← EIO.asTask (snapshotSymbol client "test-language" "measure" container tokensOnly) .dedicated
      awaitNotification client "test/held-highlight"
      let edited ← overlay.change overlayText
      let stale ← IO.wait highlighting
      assertCheck (match stale with
        | .error (.documentCleanup uri version (.staleDocument _ expected actual?)
            (some (.staleDocument ..))) =>
          uri == sourceUri && version == overlay.version && expected == version && actual? == some edited.version
        | _ => false) "workspace highlighting failed to release the stale borrowed version"
      discard <| client.request "test/release-document" .null
      check (← failsWith (client.withDocument sourceUri "another-language" overlayText fun _ => pure ())
        (fun error => error matches .invalidInput "cannot change a borrowed document language"))
        "editing an overlay lost its admitted language"
      client.withDocument sourceUri "test-language" overlayText fun document =>
        assertCheck (document.version == edited.version) "scoped helper failed to borrow the edited version"
      edited.close
      client.withDocument sourceUri "test-language" overlayText fun _ => pure ()
      assertCheck ((← client.document? sourceUri).isNone) "owned scoped document was not closed"
      for edit in #[false, true] do
        for failAction in #[false, true] do
          let owner ← client.openDocument sourceUri "test-language" overlayText
          let updated ← IO.mkRef (none : Option OwnedDocument)
          let result ← (client.withDocument sourceUri "test-language" overlayText fun borrowed => do
            if edit then updated.set (some (← owner.change "changed overlay")) else owner.close
            assertCheck (← failsWith borrowed.text (fun error => error matches .staleDocument _ _ _))
              "the borrowed view survived a mutation by its owner"
            if failAction then throw (α := Unit) <| ClientError.invalidInput "borrowed action failed"
            ).toBaseIO
          let current? ← client.document? sourceUri
          assertCheck (match result with
            | .error (.documentCleanup uri version (.staleDocument _ expected actual?) original?) =>
              uri == sourceUri && version == owner.version && expected == version && actual? == current?.map (·.version) &&
              (if failAction then original? matches some (.invalidInput "borrowed action failed")
               else original?.isNone)
            | _ => false) "borrowed release lost version invalidation or the primary error"
          if edit then
            let some current := current? | throw <| ClientError.invalidInput "borrowed release closed owner's overlay"
            assertCheck ((← current.text) == "changed overlay") "borrowed release changed owner's overlay"
            let some edited ← updated.get | throw <| ClientError.invalidInput "missing edited owner handle"
            edited.close
          else assertCheck current?.isNone "borrowed release reopened a closed document"
      let owner ← client.openDocument sourceUri "test-language" overlayText
      let failedBorrow ← (client.withDocument sourceUri "test-language" overlayText fun _ =>
        throw (α := Unit) <| ClientError.invalidInput "borrowed action failed").toBaseIO
      assertCheck (failedBorrow matches .error (.invalidInput "borrowed action failed"))
        "successful borrowed release changed the primary error"
      assertCheck ((← owner.text) == overlayText) "borrowed release closed the owner's valid overlay"
      owner.close
      let clipped ← snapshotLocation client "test-language" { indexedLocation with range := range 0 10 0 17 } tokensOnly
      assertCheck (clipped.text == "yType m" &&
        match clipped.tokens with
        | .ok spans =>
          spans.any (fun span => span.range == range 0 0 0 5 && span.tokenType == "type") &&
          spans.any (fun span => span.range == range 0 6 0 7 && span.tokenType == "function")
        | _ => false)
        "clipping a snapshot lost text or semantic coloring at a source boundary"
      let multiline ← snapshotLocation client "test-language" { indexedLocation with range := range 0 0 1 0 } tokensOnly
      assertCheck (multiline.text == symbolText)
        "source slice lost Unicode or its CRLF terminator"
      let traffic ← client.request "test/workspace-traffic" .null
      assertCheck ((traffic.getObjValAs? Nat "definitionRequests").toOption == some 2)
        s!"workspace helpers sent additional definition requests: {traffic}"
      discard <| client.request "test/readiness" (Json.mkObj [])
      let matched ← client.waitForNotification "test/status" (fun params =>
        (params.getObjValAs? Bool "ready").toOption == some true) 1000
      assertCheck (matched.getObjValD "ready" == toJson true) "wait lost the matching status"
      let (notifications, dropped) ← client.notifications
      assertCheck (notifications.size == 512 && dropped > 0) "notification trace was not bounded"
      assertCheck (!(notifications.any fun message =>
        (message.getObjValAs? String "method").toOption == some "test/status"))
        "readiness regression did not evict the journal entry"
      assertCheck ((← client.latestNotification "test/null-status") == some Json.null)
        "null notification params were confused with an absent notification"
      discard <| client.request "test/not-ready" (Json.mkObj [])
      let busy ← (client.waitForNotification "test/status" (fun params =>
        (params.getObjValAs? Bool "ready").toOption == some true) 0).toBaseIO
      assertCheck (match busy with | .error (.deadline _) => true | _ => false)
        "an older ready notification hid a newer busy notification"
      let timedOut ← (client.waitForNotification "missing/readiness" (fun _ => true) 0).toBaseIO
      assertCheck (match timedOut with | .error (.deadline _) => true | _ => false)
        "readiness wait did not respect its deadline"
      let unconfigured ← (client.waitForNotification "unconfigured/status" (fun _ => true) 0).toBaseIO
      assertCheck (match unconfigured with | .error (.invalidInput _) => true | _ => false)
        "readiness wait accepted an unconfigured notification method"
      IO.println "Indexed workspace source, explicit definitions, and Unicode highlighting passed"
    snapshotInterruptionChecks (workspaceConfig sourceUri []) indexFile indexedLocation symbolText
    let uri := "untitled:workspace-symbol"
    let virtualLocation := { indexedLocation with uri }
    let tokensOnly : AnalysisOptions := { maxQueriesPerCodeBlock := 0 }
    for definitionProvider in #[Json.bool true, Json.bool false, Json.null] do
      Client.withSession (workspaceConfig uri [
          ("definitionProvider", definitionProvider), ("tokenMode", "none")]) fun client => do
        assertCheck ((← client.lookupSymbol "measure" container) == virtualLocation)
          s!"lookup could not return an unopened virtual symbol with definition provider {definitionProvider}"
        let readSource := snapshotSymbol client "test-language" "measure" container tokensOnly
        assertCheck (← failsWith readSource (fun error => error matches .unsupported _))
          "symbol snapshot accepted a non-file URI"
        let traffic ← client.request "test/workspace-traffic" .null
        assertCheck (traffic == Json.mkObj [("documentOpens", toJson 0), ("definitionRequests", toJson 0)])
          s!"an unopened virtual symbol sent document traffic: {traffic}"
        client.withDocument uri "test-language" symbolText fun document => do
          let source ← snapshotRange document virtualLocation.range tokensOnly
          assertCheck (source.uri == virtualLocation.uri && source.range == virtualLocation.range &&
            source.languageId == "test-language" && source.text == "MyType measure();" &&
            source.tokens matches .unsupported)
            "a temporary virtual snapshot failed to use its admitted text"
        let traffic ← client.request "test/workspace-traffic" .null
        assertCheck (traffic == Json.mkObj [("documentOpens", toJson 1), ("definitionRequests", toJson 0)])
          s!"reading a snapshot through its scoped view reopened the virtual document: {traffic}"
        let overlay ← client.openDocument uri "test-language" symbolText
        let (symLoc, source) ← readSource
        assertCheck (symLoc == virtualLocation && source.uri == virtualLocation.uri &&
          source.range == virtualLocation.range && source.text == "MyType measure();" &&
          source.tokens matches .unsupported)
          "symbol snapshot lost the plain text of the virtual overlay"
        assertCheck ((← overlay.text) == symbolText) "reading a virtual symbol closed its overlay"
        overlay.close
        let traffic ← client.request "test/workspace-traffic" .null
        assertCheck (traffic == Json.mkObj [("documentOpens", toJson 2), ("definitionRequests", toJson 0)])
          s!"reading a virtual symbol sent unexpected document traffic: {traffic}"
    for tokenMode in #["range", "full", "null", "none", "absent"] do
      Client.withSession (workspaceConfig sourceUri [("tokenMode", toJson tokenMode)]) fun client => do
        assertCheck ((← client.latestNotification "test/status").isNone)
          "retained state leaked into another session"
        let (_, source) ← snapshotSymbol client "test-language" "measure" container tokensOnly
        assertCheck (source.text == "MyType measure();")
          s!"{tokenMode}: source slice changed"
        let hasFunction := match source.tokens with
          | .ok spans => spans.any (·.tokenType == "function")
          | _ => false
        assertCheck (hasFunction == (tokenMode == "range" || tokenMode == "full"))
          s!"{tokenMode}: token result was mishandled"
        if tokenMode == "none" || tokenMode == "absent" then
          let wholeRange := range 0 0 1 0
          let plain ← snapshotLocation client "test-language" { indexedLocation with range := wholeRange } tokensOnly
          assertCheck (plain.text == symbolText && plain.tokens matches .unsupported)
            "unsupported tokens changed Unicode or CRLF in the exact snapshot"
          assertCheck (← failsWith (snapshotLocation client "test-language" {
            indexedLocation with range := range 0 100 0 99 } tokensOnly)
            (fun error => error matches .protocol _))
            "unsupported tokens hid a reversed source range"
          client.withDocument sourceUri "test-language" symbolText fun document => do
            assertCheck (← failsWith (document.semanticTokens (some wholeRange))
              (fun error => error matches .unsupported _)) "the direct token request lost its capability error"
        if tokenMode == "range" then
          client.withDocument sourceUri "test-language" symbolText fun document => do
            assertCheck (← failsWith document.semanticTokens (fun error => error matches .unsupported _))
              "range-only server received a full-document request"
    Client.withSession (workspaceConfig sourceUri [("tokenMode", "range"),
        ("expectedTokenRange", toJson (range 0 26 1 6))]) fun client => do
      let mixedText := symbolText.replace "\r\n" "\r" ++ "😀tail\n"
      let clientLocation := { indexedLocation with range := range 0 99 1 99 }
      let overlay ← client.openDocument sourceUri "test-language" mixedText
      try
        let snap ← snapshotLocation client "test-language" clientLocation tokensOnly
        assertCheck (snap.uri == clientLocation.uri && snap.range == range 0 26 1 6 &&
          snap.text == "\r😀tail")
          "clamping a server location changed the exact source slice or clamped range"
        for bad in #[range 0 4 0 26, range 0 0 3 0, range 0 100 0 99] do
          assertCheck (← failsWith (snapshotLocation client "test-language" { clientLocation with range := bad } tokensOnly)
            (fun error => error matches .protocol _)) "invalid server range reached the token request"
      finally overlay.close
    for failureMode in #["server-error", "disconnect", "protocol", "deadline"] do
      Client.withSession { workspaceConfig sourceUri [("tokenMode", toJson failureMode)] with
          timeoutMs := 1000 } fun client => do
        let result ← (snapshotSymbol client "test-language" "measure" container tokensOnly).toBaseIO
        let detail := match result with | .ok _ => "success" | .error error => toString error
        assertCheck (match failureMode, result with
          | "server-error", .ok (_, snap) =>
            snap.text == "MyType measure();" && (snap.tokens matches .failed _)
          | "disconnect", .error (.documentCleanup _ _ .disconnected (some .disconnected)) => true
          | "protocol", .error (.protocol _) => true
          | "deadline", .error (.deadline _) => true
          | _, _ => false) s!"symbol snapshot lost the {failureMode} token error: {detail}"
    IO.println "Virtual overlays, semantic token negotiation, and typed failures passed"

public def run (server : String) : EIO ClientError Unit := do
  snapshotRangeChecks server
  workspaceChecks server

end RosettaTestSuite.WorkspaceAndSnapshots
