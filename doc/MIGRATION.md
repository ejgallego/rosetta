# Migration to the standalone repository

Rosetta now has one source repository, `ejgallego/rosetta`, containing the root
`rosetta` package and the nested `verso-rosetta` package. Lean imports remain
`Rosetta` and `VersoRosetta`. Package configuration examples are in the root
and bridge READMEs. Pin an exact standalone commit and remove the former
vendored/path dependency; avoid mixing copies of the same package.

## Cancellable client startup

If you use a delayed process kill to interrupt a slow LSP handshake, replace
it with `Client.start config (cancel? := some token)` and cancel the token
when the caller stops waiting. Rosetta owns teardown while startup is in
progress. `Client.withSession` accepts the same optional argument, and
`analyze` now forwards `AnalysisOptions.cancel?` to each session it starts.

## Lean and Verso v4.37.0-rc2

When moving to this Rosetta revision, set your project's `lean-toolchain` to
`leanprover/lean4:v4.37.0-rc2` and update your Rosetta dependency pins. If you
pin both packages, use the same Rosetta commit for the core and bridge. If you
also require Verso directly, update its pin to `v4.37.0-rc2` to match the
bridge. Run `lake update`, then rebuild and run your tests. If your project
needs an earlier Lean toolchain, keep a Rosetta revision built for it.

Lean 4.37 reaps the prover in the background ([Lean runtime PR #16418](https://github.com/leanprover/lean4/pull/16418)).
Earlier revisions on Lean 4.37 scanned Linux procfs after leader exit to detect
surviving group members; that Linux-only scanner has since been removed in
favor of uniform `IO.Process.Child` teardown across OSes (see
[Uniform process teardown](#uniform-process-teardown)).

## Earlier VBP snapshots

The implementation was exported from VBP `bc6c4f5af69ae8c174b93a73e68a781c0e68e073`.
The initial export preserved the core and bridge Lean sources byte for byte. The four commits since the first package extraction retain their
history and authorship, with paths relocated to this repository's root.
Earlier development remains in VBP history. See [origin](ORIGIN.md).

VBP owns its Blueprint-specific generator, offline rendering tests and browser
fixtures. This repository owns the protocol/lifecycle tests, mock peer, real
server fixture sources, and live and offline acceptance for the standalone
Verso bridge.

## Vendored lean-mirror readiness patch

The patch at lean-mirror `8d1e2e7` exposed a Rust-specific `Client.serverStatus`.
Standalone Rosetta adopts the behavior through generic notification retention:

```lean
-- Configure before Client.start / Client.withSession:
retainedNotificationMethods := #["experimental/serverStatus"]
-- Replace client.serverStatus with:
client.latestNotification "experimental/serverStatus"
```

Keep `experimentalCapabilities.serverStatusNotification = true` in the Rust
facade, and keep its `quiescent` predicate. The getter returns `BaseIO (Option
Json)`. `none` means no retained value; `some Json.null` is a received null value.
One latest value per configured method survives journal eviction, including
messages received during initialization. Diagnostics remain on document handles.

`Client.waitForNotification` now requires the method to be configured for
retention before startup; otherwise it returns `ClientError.invalidInput`.
It returns `EIO ClientError Json` containing the params that satisfied the
predicate. Use `let status ← client.waitForNotification …` when saving
readiness evidence, or `let _ ← client.waitForNotification …` when continuing
after the observation is enough. See [API](API.md) for the complete contract.

## Document boundary hardening (bundle revision 2)

Regenerate saved analysis bundles. Revision 1 is rejected: diagnostics no longer
serialize a second authored-location array, and the Manual bridge encodes logical
keys as JSON pairs rather than colon-joined strings. There is no legacy decoder.

- Call `document.semanticTokens range?`; remove the formerly required text argument.
- Read `snapshot.diagnostics` directly as `Array Lsp.Diagnostic`. Use
  `snapshot.request.authoredLocations diagnostic.range` for authored locations.
- Supply `ContextProfile.provenance` when project/server/profile evidence matters.
  It is retained without being interpreted as freshness validation.
- Use `client.withDocument` for a scoped admitted version and `client.document?`
  to borrow open overlays. Workspace helpers now preserve existing overlays.
- `CloseReport.workers` replaces the stored Boolean; `workersStopped` is a derived
  accessor. Code constructing reports should supply individual worker states.
- Generic renderer callers supply occurrence ID attributes and a local-link
  resolver. Manual callers continue through `collect` / `enrich`; Verso owns IDs
  and paths, including repeated inclusions and multi-page output.

Session-fatal failures now propagate from `analyze` rather than being converted
to a feature-failure string. Catch typed `ClientError` at the application boundary.
The earlier prototype's `.call`, `.withClient` and string-parsed IO errors remain
obsolete; use `.request`, `.client`, and constructor matching.

## Analysis controls and session reuse

Existing `analyze profiles requests` calls keep the default of 32 eager query
positions per code block. Pass an `AnalysisOptions` value as a third argument to
set the budget, per-request timeout, or cancellation token. The returned bundle
still uses revision 2.

Add a second argument to each profile's `collectDiagnostics` callback.
It receives the run's optional cancellation token. Pass it through to
diagnostic RPCs and readiness waits, or use `fun document _ => …` for a
callback that completes immediately.

Use `analyzeWithClient client profile requests` to reuse a running server.
Pass requests from that profile's context. If the project document is already
open, its language and text must match the composed analysis document. Use
the borrowed handle's `document.uri` for requests. It carries the caller's
original LSP URI even when a profile reaches the file through another path.
An explicit second `openDocument` through a local path alias now returns
`invalidInput`. Use `document?` to retrieve the handle for the open overlay.
Retain the `OwnedDocument` returned by `client.openDocument` for edits and
explicit close. Both `withDocument` callbacks and `client.document?` now
give you a query-only `Document`. Use `document.sourceExcerpt range` to read
from a callback's existing scope. In a diagnostic profile the same helper
reads from the exact overlay being analyzed. Forward the profile's token with
`document.sourceExcerpt range (cancel? := cancel?)`. Both
`Document.sourceExcerpt` and `Client.sourceExcerpt` accept an optional
`timeoutMs` and `cancel?` to control the semantic token request.

Code matching `documentCleanup` should now match `uri version cause original?`.
If a scope times out while trying to enqueue its close, pass the URI and
version from the error to `client.retryDocumentClose uri version` after the
queue drains. Opening a path through a dangling symlink now fails before
`didOpen`. Use the target path for a file that only exists in memory.

Both `analyze` and `analyzeWithClient` now release their scoped document
when analysis fails. For example, a server disconnect during analysis can
also make `didClose` fail. If you previously matched on
`ClientError.disconnected`, also check the original error carried by
`ClientError.documentCleanup`.

Relative `AnalysisOverlay.document` paths resolve under the client's project
root. Use an absolute path if your profile previously depended on a document
elsewhere. A profile's `referenceQueryOffset` must point to the start of a
UTF-8 character inside the reference text and have an LSP position in the
composed document. The byte between CR and LF has no LSP position.

`Document.semanticTokens` and `Document.definitions` accept optional timeout
and cancellation arguments after their range and position, respectively.

## Scoped documents and Linux session close

Supply the admitted `languageId` when constructing `OpenDocument`. Edits keep
that language. `withDocument` and workspace source helpers reject borrowing an
overlay with a different language ID with `ClientError.invalidInput`.

Borrowed scopes validate the version at release and leave the owner's overlay
in place. An edit or close during the callback produces
`ClientError.documentCleanup`. A callback error is preserved in `original?`.

## Named symbols and source excerpts

Pass the exact symbol name and optional server-reported container separately.
For example, replace `client.sourceDefinition "rust" "Container::measure" "::"`
with `client.symbolSource "rust" "measure" (container? := some "Container")`.
For an unqualified name, omit `container?`.

| Previous API | Replacement |
| --- | --- |
| `Client.workspaceDefinition` | Call `client.lookupSymbol name (container? := some container)` for the indexed `Lsp.Location`. Lookup no longer takes a language ID. |
| `Client.highlightDefinition` | Pass an `Lsp.Location` to `client.sourceExcerpt languageId`. For a `DefinitionTarget` named `target`, pass `{ uri := target.uri, range := target.range }`. |
| `Client.sourceDefinition` | Call `client.symbolSource languageId name` with an optional container for the source excerpt at the indexed range. |
| `HighlightedDefinition` | Both excerpt helpers return `SourceExcerpt`, with `location`, `languageId`, and `pieces`. Regenerate saved values that used the old JSON shape. |

The workspace index determines the extent of a named excerpt. If an application
needs Go to Definition, call `document.definitions position` at a known
reference and select the target to display. Missing token support gives a
plain excerpt. Explicit `document.semanticTokens` requests still report
unsupported operations.

Use `client.lookupSymbols name container?` when the caller wants to handle an
empty result or select from multiple exact matches. It returns distinct indexed
locations in server order. `lookupSymbol` and `symbolSource` require a single
location.

Source excerpts and live diagnostics clamp oversized UTF-16 columns to the
end of the line. Saved request spans must already have valid UTF-16 ranges.
An excerpt keeps the original supplied location. CR, LF and CRLF each count as
one line ending. When building requests directly, supply one authored origin
per LSP line, including the final empty line after a terminator.

## Composing source slices

Create one `SourceIndex.ofString text` for each version of an input. Pass that
value as `SourceRange.source` to every slice of the same text. For a whole
input, use `index.fullRange`. This lets a projection retain one line index
when a deindented block has a separate slice for each line.

For a diagnostic or definition range received from a server, use
`projection.mapServerRange range`. It returns the normalized range in the
composed document and the corresponding source locations. Use
`projection.mapRange range` for a range that already uses exact coordinates.

## Real prover Manual workflow

The [Verso example](../verso/README.md#real-rust-and-rocq-acceptance) uses
`Rosetta.ProverProfiles.rustProfile` and `coqProfile` with the same tool and
fixture pins as the core acceptance. The Manual acceptance requires
`completion.completed.status == ["Yes"]` for Rocq and records Rust process
quiescence separately from the overlay version used for pull diagnostics.
Those are consumer acceptance checks on the profile evidence. The bundle format
remains revision 2.

## Isabelle analysis via `vscode_server`

The optional `Rosetta.ProverProfiles.isabelleProfile` integrates
Isabelle2025-2 through its live LSP server. Authors supply theory-body commands
in `lspCode` and fact names such as `HOL.if_True` in `lspRef`. The profile
generates the theory envelope and uses `thm` for references by default.
Set `termReferences := true` on a context whose references are term expressions.
The saved bundle supports offline Manual replay with the usual
`VersoRosetta.enrich` API.

Profiles supplying live semantic spans can set `DiagnosticEvidence.tokens?`.
`ContextProfile.validateSource` accepts all input by default. The Isabelle
profile uses it to reject bare CR before opening an
overlay. Use LF or CRLF for Isabelle authored source. Bundle revision 2 is
unchanged.

Unversioned diagnostics from a local file server can use a different
percent-encoding of the admitted path when it identifies a single overlay.
For a diagnostic with a version and a different wire URI, Rosetta matches
the version as well as the decoded or captured canonical path.

Isabelle2025-2 retains theory models after `didClose`. Repeated
`analyzeWithClient` calls occupy a new model each time until the server exits.

The Isabelle server can launch Poly/ML in a separate Linux process group.
Rosetta bounds close and only signals its server group. Use a supervisor if
your deployment also needs escaped descendants reaped after server failure.
See the [Isabelle profile API](API.md#isabelle-profile).

## Relocatable Manual sources

Pass a `SourceResolver` as the first argument to
`VersoRosetta.collect resolveSource part` and
`VersoRosetta.enrich resolveSource bundle part`. To build the resolver in IO,
call `resolveModuleSources srcDirs part` with the current absolute source
directories. Use `IO.ofExcept (← (resolveModuleSources srcDirs part).run)` from IO.
The resolver maps module names to authored URIs, including after a change to
Lake's `srcDir`. Rebuild Manuals compiled with an older pending payload format.

Elaboration checks the named Lean module and its source path suffix. Sibling
Lake dependencies and non-Lake layouts can supply authored modules.
`resolveModuleSources` checks canonical filesystem containment and rejects
symlinks that escape a supplied source directory.

The generic HTML helpers `sourceHtml`, `codeHtml` and `referenceHtml` now
take the source text directly. Pass `request.text` at existing call sites.

Compiled Manuals store module names as arrays of raw string components and
encode authored line starts in one string. A custom resolver returning a
`file:` URI must supply an absolute local path and percent-encode whitespace
and control characters.

## Portable Bundle replay and workspace snapshots

Bundle revision 2 is unchanged. `Bundle.find` compares the key, context, kind
and text via `Request.sameContent`, then returns the snapshot with the live
request. Pass the current source resolver to `VersoRosetta.collect` and
`VersoRosetta.enrich`. Saved analysis can serve pending, enriched and mixed
parts after a checkout move or a prose edit that shifts the line origins.
Regenerate analysis when the analyzable content changes or when the captured
workspace evidence needs refreshing.

Read `document.languageId` as a field. It carries the language supplied at
admission and is preserved on change and in scoped views.

Use `snapshotRange`, `snapshotDocument` or `snapshotSymbol` for standalone
workspace evidence. They produce `SourceSnapshot` values with validation and
JSON helpers. Render them offline with `VersoRosetta.snapshotHtml` using the
same styles and hover data as request snapshots.

## Hover, workspace symbols, and bundle JSON

Use `document.hover position` to decode a hover response. It accepts a
timeout and cancellation token like `document.definitions`. The workspace
symbol helpers also accept `timeoutMs` and `cancel?`, which apply to search,
resolve, and semantic-token requests made by the operation. Hover decoding
requires a supported markup kind or complete `MarkedString` entries and
validates any non-null range.

Explicit function-type references to `@Client.workspaceSymbols`,
`@Client.lookupSymbols`, `@Client.lookupSymbol`, and `@Client.symbolSource`
now include the trailing `timeoutMs` and `cancel?` parameters.

Use `Bundle.parseJson` and `Bundle.toJsonString` to validate evidence when
decoding or encoding JSON strings.

Set `AnalysisOptions.queryTokenTypes` to control which code tokens receive
hover and definition queries. The expanded default includes types such as
`struct` and `typeParameter`. An empty list leaves queries for explicit
references only. Positional calls to `AnalysisOptions.mk` take
`queryTokenTypes` after `maxQueriesPerCodeBlock`. Use record syntax to
pick up the default.

## Analysis overlays and prover profiles

Replace `ContextProfile.document` with
`overlay := AnalysisOverlay.static document` for a fixed project member.
Move actions previously stored in `makeOverlay?` directly into `overlay`.
Each analysis runs that action to obtain its path and generated envelope.

Replace `referencePrefix` and `referenceSuffix` with
`referenceEnvelope := fun _ => (prefix, suffix)` for a fixed wrapper.
Use the zero-based index to vary the wrapper per reference in the overlay.

Call `rustProfile key config` or `coqProfile key config` with a `RustConfig`
or `CoqConfig` that includes the `document` field. Call
`isabelleProfile key config` with the existing `IsabelleConfig`. Use the
client configuration and diagnostic functions directly for sessions on
individual project files.

Remove raw `--offset-encoding` settings from clangd client arguments. The
clangd client builder selects UTF-16, and incompatible encodings reported
during initialization produce `ClientError.protocol`.


## Verso authoring and rendering

Move the written reference from the role arguments into its body, for example
`` {lspRef "ref" (context := "rust")}[`step`] ``. Existing explicit keys keep
their logical identity. For a new keyless request, omit the string argument on
either `lspCode` or `lspRef` in a named Lean module (unnamed virtual buffers
such as `_stdin` still require an explicit key). Omitting a previously explicit
key requires a new bundle. Automatic keys survive checkout moves and prose shifts. Editing the
snippet or changing its index among identical keyless snippets changes its key.

The Rust, Rocq and Isabelle workflow harnesses live under `verso/tests/`.
Their Lake executable names are unchanged. `verso/examples/WorkflowMain.lean`
calls `VersoRosetta.resolveModuleSources`, `Rosetta.Bundle.toJsonString`, and
`Rosetta.Bundle.parseJson` directly.

`VersoRosetta.enrich` and the HTML renderers accept `externalLink` after their
existing arguments. It provides a URL for a unique definition when no local URL
resolves, while keeping saved bundles renderer-neutral. Markdown hovers use
`MD4Lean` CommonMark rendering (with raw HTML disabled and links/images rendered
as plain text), while plain-text hovers retain their original whitespace.
Automatic keys hash the module, context, kind and exact text into a compact
digest plus occurrence index. Generated HTML tag hints for `lspCode` and
`lspRef` now hash the logical key (`rosetta-<hash>`), so previously published
`#rosetta-...` fragment URLs change after regeneration.

## Host-path sanitization, stale-source verification, and custom code blocks

- Downstream Verso code-block extensions can call
  `VersoRosetta.pendingCodeRequest config contents` instead of duplicating
  deindentation line-map and authored-source logic.
- `PendingRequest.sourceModule? : Option Name` is replaced by
  `PendingRequest.source? : Option AuthoredSource`, pairing the module name with
  a 64-bit `sourceContentHash` (CRLF-normalized to match Lean's `FileMap`).
  `VersoRosetta.resolveModuleSources` reads each referenced Lean file once and
  rejects stale or modified sources whose content hash differs from the compiled
  module, as well as conflicting hashes for the same module. Rebuild Manuals
  compiled with the previous `PendingRequest` format; test fixtures that
  previously created placeholder `.lean` files must match the compiled content
  hash.
- Host filesystem paths are stripped automatically at the rendering boundary in
  `Render.lean` and `Manual.lean` (`codeHtml`, `referenceHtml`, `snapshotHtml`,
  `diagnosticsHtml`, and Manual HTML/TeX output), with Markdown hovers parsed
  via `MD4Lean` (dropping untrusted link/image targets) and sanitized across
  inline formatting, entity, and code boundaries. Stored snapshots in
  `Payload.analyzed` remain unmodified. Callers that want sanitized data before
  saving bundles can call `sanitizeDiagnosticText`, `sanitizeSnapshot`,
  `sanitizeSourceSnapshot`, `sanitizeContextObservation`, or `sanitizeBundle`
  (which also sanitize `diagnostic.relatedInformation` messages and re-serialize
  Markdown hovers as sanitized CommonMark).

## Core delayering (bundle revision 3 and `SourceSnapshot`)

Regenerate saved analysis bundles. Bundle revision 3 drops authored file
`origins` from saved `RequestSnapshot` records, so `RequestSnapshot` entries
no longer embed authored file paths or line starts, and an existing bundle can
be replayed across checkout moves or prose edits that shift authored lines.
(Fresh analysis still records captured workspace `DefinitionTarget` URIs and
caller-supplied `provenance`.) Revisions 1 and 2 are rejected.

- `RequestSnapshot` now stores `key`, `context`, `kind`, and `text` directly
  instead of embedding `request : Request` with stale `origins`.
- `Request.sameContent` and `RequestSnapshot.bind` are removed; use
  `snapshot.matchesRequest request` (or `bundle.find request`) and call
  `request.authoredLocations diagnostic.range` on the live `Request`.
- Direct callers of `VersoRosetta.diagnosticsHtml` / `VersoRosetta.codeHtml`
  that want `(source line N)` annotations can pass the live `origins : Array LineOrigin`
  as the trailing optional argument; `Manual` rendering supplies line starts
  from `PendingRequest.lineStarts` automatically.
- `HighlightedPiece`, `SourceExcerpt`, `Document.sourceExcerpt`,
  `Client.sourceExcerpt`, and `Client.symbolSource` are removed in favor of
  `SourceSnapshot`:
  - Replace `document.sourceExcerpt range` with `snapshotRange document range`
    (pass `{ maxQueriesPerCodeBlock := 0 }` if you do not need hover/definition
    queries).
  - Replace `client.sourceExcerpt languageId location` with
    `snapshotLocation client languageId location`.
  - Replace `client.symbolSource languageId name container?` with
    `snapshotSymbol client languageId name container?`.

## Uniform process teardown

Rosetta no longer scans Linux `/proc/<pid>/stat` during session close or
write-watchdog termination. Teardown now relies uniformly across OSes on
Lean's `IO.Process.Child` (`tryWait` and `kill`):

- Termination ownership is coordinated under the transport state mutex so at
  most one of the write watchdog or `Client.close` attempts `child.kill`, and
  a delayed watchdog join cannot leave a stubborn leader unclaimed.
- When the server leader is still observed running past the close grace period
  (or during a stuck write / cancelled startup), Rosetta calls `child.kill`
  (on POSIX this signals the `setsid` process group; on Windows Lean ignores
  `setsid` and terminates the child directly).
- Once Rosetta observes leader exit (`tryWait` returns `some _`), it sends no
  signal and does not scan `/proc`. Because `tryWait` and `child.kill` are
  separate operations on top of Lean 4.37's background-reaping runtime
  ([Lean PR #16418](https://github.com/leanprover/lean4/pull/16418)), a narrow
  window remains if the leader exits between those two calls; eliminating that
  race entirely requires further upstream `IO.Process` support.
- `CloseReport.complete` covers reaping the leader, stopping Rosetta's own IO
  workers, and reporting zero teardown errors:
  - A descendant that outlives the leader while holding stdout/stderr open
    produces `reaped := true`, `forced := false`, and `workersStopped := false`.
  - A descendant that outlives a voluntarily exited leader with redirected
    stdio does not hold Rosetta's pipes open, so `CloseReport.complete` can be
    `true` while that descendant is still alive. Callers that need strict
    descendant containment after voluntary exit must run under an OS supervisor
    (such as a Linux subreaper).

## Enrich ordering, package-aware source resolution, and Isabelle session runner

- `VersoRosetta.enrich` now validates per-context distinct request order and
  membership (preserving first-occurrence order across repeated placements),
  rejecting bundles whose requests within a used context were reordered or had
  entries dropped. `missing analysis for ...` and `analysis request changed: ...`
  still fire first.
- `VersoRosetta.AuthoredSource` adds optional `packageId?` metadata (defaulting
  to `none` for JSON/source compatibility), captured automatically from
  `Environment.getModulePackage?` without embedding filesystem paths so Lake
  artifacts remain relocatable across `srcDir` moves.
  `VersoRosetta.resolveModuleSourcesWith` provides the core metadata/hash
  verification engine for custom locators (such as Lake's workspace graph), and
  `VersoRosetta.resolveModuleSources` accepts an optional
  `packageSrcDirs? : Option (Array (String × System.FilePath)) := none` argument
  to scope package-owned modules to their package's source directories.
- `Rosetta` adds `analyzeSharedSession`, running multiple contexts that share
  one compatible `ClientConfig` inside a single LSP session with full
  pre-flight validation before startup.
- `Rosetta.ProverProfiles` adds `IsabelleSessionConfig` (`validateContexts`,
  `resolveExecutable`, `toProverConfig`, `toProfiles`) and
  `analyzeIsabelleRequests`, sharing a single `isabelle vscode_server` session
  across fact and optional term contexts via `Rosetta.analyzeSharedSession`.

## Editor projection primitive

`VersoRosetta` adds `EditorSourceIndex` (`EditorSourceIndex.ofString`) and
`projectSnapshotToEditor` (and exports `PendingRequest.toRequest`) to project
sanitized `RequestSnapshot` diagnostics (including `relatedInformation`) onto
`Lean.MessageLog` and hovers onto `Verso.Hover.CustomHover` at exact authored
spans for live editor integrations and custom Verso extensions.

## Lean 4 prover profile

- `Rosetta.Client.request` now also rejects `textDocument/*` methods (in
  addition to `"textDocument"` params) without a versioned `Document` handle.
- `Rosetta.Document.request` now validates top-level `params.{uri,version?}`
  when `"textDocument"` is absent (while rejecting conflicting `"textDocument"`
  plus top-level `"uri"`/`"version"`, explicit `"textDocument": null`, or
  mismatched URI/version), allowing version-bound document RPCs such as Lean's
  `textDocument/waitForDiagnostics`.
- Diagnostic projection and bundle/snapshot validation now also project and
  validate Lean's optional `Lsp.Diagnostic.fullRange?` in request/slice
  coordinates (clearing `fullRange?` when it spans generated text or multiple
  requests) so saved Lean diagnostics never retain combined-overlay line
  numbers.
- `Rosetta.ProverProfiles` adds `LeanConfig`, `leanClientConfig`,
  `leanDiagnostics`, and `leanProfile` for analyzing Lean 4 blocks and `#check`
  references via `lean --server` or `lake serve` (with optional `document?`
  for fixed project members or virtual scratch overlays, optional `preamble`,
  bare-CR rejection, `Lean.isIdFirst`/`Lean.isIdRest` dot-qualified reference
  targeting, and `textDocument/waitForDiagnostics` completion).

## Opt-in live editor mode

- `Rosetta` adds `Document.belongsTo`, `Client.isAlive`, and
  `analyzeWithDocument`, keeping a caller-owned `OwnedDocument` warm across
  edits via `OwnedDocument.change` (while honoring fresh overlay URIs for
  profiles that need them), updating its slot immediately before waits, and
  re-validating the admitted version at completion.
- `VersoRosetta` adds `VersoRosetta.Live` (`rosetta.live` option,
  `LiveContextConfig` with atomic `resolve` and `LiveContextConfig.ofProfile`,
  `registerLiveContext`, `registerLiveProfile`, `projectLiveRequest`,
  `projectLivePendingRequest`, `closeLiveSession`, `closeLiveSessions`
  returning `CloseReport`s) and wires `lspCode` / `lspRef` to project live
  diagnostics and hovers (reusing the cached `EditorSourceIndex`) when both
  `rosetta.live = true` and `Elab.inServer = true` (always inert during batch
  `lake build`). Added runnable example
  [`verso/examples/LiveLeanManual.lean`](../verso/examples/LiveLeanManual.lean).

## Live editor performance and ergonomics polish

- `Rosetta` adds `Client.matchesConfig` (single source of truth for canonical
  `ClientConfig` comparison), `AnalysisOptions.includeDefinitions` (default
  `true`), `Hashable RequestKind`, and optional `focusKey?` on
  `analyzeWithDocument` to restrict feature queries and returned snapshots to a
  single focused request while still elaborating the full prefix.
- `VersoRosetta.Editor` prefers projected `Lsp.Diagnostic.fullRange?` when
  present (preserving multi-line diagnostic spans in Lean's infoview).
- `VersoRosetta.Manual`'s `lspContexts` HTML aside filters out `information`
  and `hint` generated diagnostics (eliminating noisy Lean `#check` info lines
  from batch HTML while keeping errors and warnings).
- `VersoRosetta.Live` adds `registerLiveProfile`, uses `focusKey?` +
  `includeDefinitions := false` with a 256-entry single-snapshot prefix cache,
  replaces polling cancellation bridging with event-driven `IO.CancelToken.onSet`,
  and latches prover startup failures once per context for the remainder of the
  elaboration pass (warning once with the failing executable while still
  recording later blocks; re-registering, editing the registration/first block,
  or restarting the file retries launch).

## Event-driven transport and prover profile submodules

- `Rosetta.Transport` and `Rosetta.Client` replace the 2 ms polling loops in the
  outbound writer and per-request response wait with a `Std.Condvar` writer
  wakeup and per-request `Std.Async.Selectable.one` (`ready` + `Sleep` +
  `cancel?`), eliminating the 2–4 ms polling floor on every LSP round trip.
- Cancelling a request while its frame is mid-write on a healthy pipe now
  enqueues `$/cancelRequest` behind the in-flight frame instead of retiring the
  transport (while deadline expiry on a blocked pipe still retires the session
  immediately).
- `RosettaProverProfiles.lean` is split into focused per-prover submodules under
  `RosettaProverProfiles/` (`Common`, `Rust`, `Coq`, `Clangd`, `Lean`,
  `Isabelle`) and re-exported unchanged from `RosettaProverProfiles`.

## Source-excerpt bundle replay, reference request helper, and sanitized location formatters

- `Rosetta` adds relocatable `SourceTarget` (`.symbol`, `.file`, `.definition`),
  `SourceExcerptRequest`, `SourceExcerptSnapshot`, `Bundle.excerpts` (optional in
  rev-3 JSON, validated in `Bundle.validate`), `Bundle.findExcerpt`, optional
  `AnalysisOverlay.collectDiagnostics?`, `Document.isInitialVersion`, and optional
  `excerpts : Array SourceExcerptRequest := #[]` on `analyze`,
  `analyzeSharedSession`, `analyzeWithClient`, and `analyzeIsabelleRequests`.
  Excerpt capture runs in requested order and calls `profile.collectDiagnostics`
  directly (for existing Isabelle `.thy` files without a generated trailer,
  `isabelleProfile` enforces bare-CR validation and explicitly reports
  `complete := false` with `tokens := .unsupported`).
- `VersoRosetta` adds `pendingReferenceRequest` (parallel to
  `pendingCodeRequest`), `pendingSourceExcerpt`, `SourceExcerptPayload`,
  `Block.lspSource`, and `collectExcerpts`, wired into `VersoRosetta.enrich` and
  `sanitizeBundle`.
- `VersoRosetta.Sanitize` adds `formatUriLocation?`, `formatDefinitionTarget?`,
  and `formatSnapshotDefinitionLocation?` for safe `<basename>:<line>` provenance
  display from `file:` URIs (ignoring non-`file:` schemes, percent-decoding before
  separator splitting, rejecting `:` and control characters in basenames, and
  suppressing synthetic scratch overlay targets when `localTargets` is non-empty).

## Streamlined hover Markdown sanitization

- Removed public `VersoRosetta.MarkdownSanitize` (`parseSanitizedMarkdown?`) and
  consolidated hover Markdown sanitization into `VersoRosetta.Sanitize`.
  Bundle export (reserializing sanitized CommonMark), HTML rendering
  (`VersoRosetta.Render`), and live editor hovers (`VersoRosetta.Editor`) now
  share one `MD4Lean` hover sanitizer (disabling raw HTML, stripping link/image
  destinations, decoding entities, redacting host paths across inline
  boundaries, and preserving consistent direct-vs-replayed HTML rendering), while
  `PathSanitize` reuses `sanitizedFileUriBasename?` for `file:` URI tokens
  (including `%2F`/`%5C`), handles paired Markdown emphasis and `~~...~~`
  wrappers, and deletes literal directory/scheme prefixes in place to preserve
  inline formatting on retained basenames.
