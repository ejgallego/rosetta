# Rosetta API and structured failures

Experimental APIs for the standalone Rosetta core and VersoRosetta bridge.
See the [package overview](../README.md) for installation, toolchain, and runtime requirements.

## Core analysis surface (`import Rosetta`)

Call `analyze profiles requests` to start and close one language server per used
context, `analyzeSharedSession profiles requests` to run multiple contexts
sharing a compatible `ClientConfig` (compared via `ClientConfig.matches`) in one
session, `analyzeWithClient client profile requests` to reuse a caller-owned
initialized session, or `DocumentSession` (`DocumentSession.new` /
`Client.withDocumentSession` + `DocumentSession.analyze`) to borrow an
initialized `Client` and keep a persistent `OwnedDocument` warm across edits.

```lean
import Rosetta
open Rosetta

def analyzeInSession (client : Client) (profile : ContextProfile)
    (requests : Array Request) (cancel : Std.CancellationToken) : EIO ClientError Bundle :=
  analyzeWithClient client profile requests {
    maxQueriesPerCodeBlock := 0
    requestTimeoutMs? := some 2000
    cancel? := some cancel }
```

`analyze`, `analyzeSharedSession`, and `analyzeWithClient` return a validated,
portable `Bundle` (format revision 3). `DocumentSession.analyze` returns
`(Bundle × Option ActiveAnalysis)`, pairing the validated `Bundle` with an
optional live read-only handle (`some active` when at least one request was
analyzed) bound to the current warm overlay document version; that handle stays
valid across unchanged-text reuse and fails with `ClientError.staleDocument`
once a subsequent `didChange`, reopen, or release advances or closes that
version (or `ClientError.invalidInput "document is awaiting close"` if scoped
teardown exhausted `queueFull` retries). Optional feature server errors degrade into `Outcome.failed` and
missing capabilities into `Outcome.unsupported`; transport, protocol, version,
cancellation, deadline, IO, and cleanup failures abort with a typed
`ClientError`.

### Session and overlay ownership

- `analyzeWithClient` and `DocumentSession.analyze` require every request (and
  excerpt) to match `profile.key` and `client.matchesConfig profile.client`
  (comparing configs after canonicalizing `root`). Relative
  `AnalysisOverlay.document` paths resolve under `client.config.root`.
- `client.withDocument` opens a temporary exclusive overlay or borrows an
  already-open overlay matching `languageId` and `text` (resolving local paths
  and symlinks, keeping hard-link names distinct, rejecting dangling symlinks
  with `invalidInput`, and preserving the caller's original wire URI). Borrowed
  scopes verify the version at release without closing the overlay; concurrent
  edits or closes surface as `ClientError.documentCleanup`.
- If a temporary scope times out waiting to enqueue `didClose`, it returns
  `documentCleanup uri version cause original?` and keeps the overlay reserved
  until `client.retryDocumentClose uri version` succeeds.
- `DocumentSession` borrows an initialized `Client` (process ownership stays on
  `Client.withSession` / `Client.close`) and owns at most one warm
  `OwnedDocument` across edits (callers serialize mutating `analyze` / `release`
  calls). `DocumentSession.analyze` updates the overlay via
  `OwnedDocument.change` (reusing the admitted version unchanged when text is
  identical, or falling back to close + reopen if sync is unsupported or the
  URI/language changes) and returns `(bundle, active?)` where `ActiveAnalysis`
  pairs the read-only versioned `Document` handle with the composed `Projection`
  (exposing `ActiveAnalysis.hover requestKey position` via
  `Projection.projectPosition?`, never `OwnedDocument` mutation ownership).
  `DocumentSession.captureExcerpt profile excerpt options` captures a single
  `SourceExcerptRequest` against the session's warm `Client`, releasing the
  session's held overlay (`DocumentSession.overlayUri?`) only if it would
  collide with the target or definition-probe URI (including symlink aliases).
  `DocumentSession.release` closes the overlay without closing `Client`,
  retaining the owned overlay only across retryable `ClientError.queueFull`
  errors and clearing it on success or any other error (including
  `staleDocument`, `disconnected`, `closed`, `io`, `deadline`, and `protocol`).
  `Client.withDocumentSession` scopes a session over a borrowed `Client` with
  bounded close retries (`client.config.timeoutMs`), transitioning to
  `.awaitingClose` on `queueFull` exhaustion and surfacing
  `ClientError.documentCleanup uri version cause original?` (preserving both
  action and cleanup errors so `client.retryDocumentClose` recovers cleanly).
  Pass `focusKey? := some key` to elaborate the full prefix while querying and
  returning only that request. Offline/batch analysis uses `AnalysisOptions`
  (`maxQueriesPerCodeBlock := 32`, `includeDefinitions := true` by default);
  live editor sessions use `VersoRosetta.LiveAnalysisOptions` (which always sets
  `maxQueriesPerCodeBlock := 0` and `includeDefinitions := false`, serving
  code-block hovers on demand).

### Analysis options and profiles

| Option | Effect |
| --- | --- |
| `maxQueriesPerCodeBlock` | Max eligible semantic-token positions queried per code block (default `32`). `0` still collects diagnostics, tokens, and explicit references. |
| `queryTokenTypes` | Semantic token types eligible for eager hover/definition queries (default `defaultQueryTokenTypes`). |
| `includeDefinitions` | Whether to request `textDocument/definition` during analysis (default `true`). |
| `requestTimeoutMs?` | Fresh per-RPC deadline in ms (default: `client.config.timeoutMs`). |
| `cancel?` | Checked between phases and forwarded to session startup, `collectDiagnostics`, and feature RPCs. |

- `ContextProfile.overlay` produces the `AnalysisOverlay` (`document`,
  `preamble`, `postamble`, and optional overlay-scoped `collectDiagnostics?`).
  Use `AnalysisOverlay.static path` for a fixed project file.
- `ContextProfile.referenceEnvelope` wraps each reference (index starts at 0 per
  overlay); `validateSource` checks authored inputs before opening the overlay;
  `provenance : Json` is caller-owned metadata copied verbatim into
  `ContextObservation` without freshness interpretation.
- `collectDiagnostics document cancel?` owns its diagnostic deadline and must
  forward `cancel?` to RPCs/waits. Returning `DiagnosticEvidence.tokens? := some
  ...` supplies spans directly (validated in full-overlay UTF-16 coordinates)
  instead of calling `textDocument/semanticTokens`.
- Diagnostics match exact wire URIs first; otherwise versioned diagnostics match
  a unique overlay at that version by decoded or captured canonical path, and
  unversioned diagnostics match a unique decoded path (including `%XX`
  spellings, without filesystem resolution).

### Client and document operations

| Entry point | Contract |
| --- | --- |
| `Client.withSession config action cancel?` | Start a client, run `action`, and close on success or failure |
| `Client.start config cancel?` | Acquire a manually owned client in `EIO ClientError` |
| `ClientConfig.matches expected actual` | Compare two `ClientConfig`s (accepting identical configs immediately, otherwise canonicalizing both `root` paths) |
| `client.matchesConfig config` | Always canonicalize `config.root` against the root captured when `client` started (detecting moved or re-symlinked workspaces) |
| `client.isAlive` | `true` while transport is open and has no terminal failure (`BaseIO`) |
| `client.request method params timeoutMs cancel?` | Workspace/session RPC (rejects `"textDocument"` params and `textDocument/*` methods) |
| `client.notify method params` | Admit a workspace/session notification to the bounded queue |
| `client.latestNotification method` | Observe latest retained params for a configured method (`BaseIO (Option Json)`) |
| `client.waitForNotification method pred timeoutMs cancel?` | Wait on a configured retained method, independent of journal eviction |
| `client.notifications` | Read the bounded 512-entry general notification journal + eviction count (`BaseIO`) |
| `client.openDocument uri languageId text` | Open an editable `OwnedDocument` (rejects duplicate local file aliases with `invalidInput`) |
| `client.withDocument uri languageId text action` | Own a scoped overlay or borrow a matching open overlay |
| `client.document? uri` | Borrow a query-only `Document` with its original wire URI |
| `document.withBorrowed languageId action text?` | Run on this exact admitted version without closing it |
| `document.belongsTo client` / `document.languageId` | Check owning session / read admitted language ID |
| `document.text` / `document.diagnostics` | Read exact text / latest diagnostic snapshot through a current version handle |
| `document.isInitialVersion` | `true` if first open of its URI and canonical path and never edited via `didChange` |
| `document.request method params timeoutMs cancel?` | Version-bound RPC (`params.textDocument` or top-level `params.{uri,version?}` when absent, e.g. `textDocument/waitForDiagnostics`) |
| `document.hover pos timeoutMs cancel?` | Decode hover contents (including empty results) |
| `document.definitions pos timeoutMs cancel?` | Return all server definition targets |
| `document.semanticTokens range? timeoutMs cancel?` | Request range or full semantic tokens (pre-cancelled returns `cancelled "textDocument/semanticTokens"`) |
| `owner.change text` / `owner.close` | Admit an edit (returning the new owner) / close the owned version |
| `client.retryDocumentClose uri version` | Retry releasing a temporary scope whose close timed out |
| `client.close` / `report.finish result` | Return shared `CloseReport` in `BaseIO` (using `ClientConfig.closeTimeoutMs`, default `500` ms per shutdown/exit/pipe-drain stage) / combine cleanup with primary result |

- Startup cancellation (`cancel? := some token`) returns `cancelled "initialize"`
  before spawn if pre-cancelled, or closes the transport and terminates the
  prover if cancelled during handshake (returning `cleanup` if teardown is
  incomplete).
- `Client.latestNotification` returns `none` for an unconfigured or unseen
  method and `some .null` for received null params (retaining one latest value
  per method in `ClientConfig.retainedNotificationMethods` across init and
  journal eviction). `Client.waitForNotification` requires the method to be
  configured in `retainedNotificationMethods`, returning `ClientError.invalidInput`
  otherwise. Diagnostics remain in `Document.diagnostics`.
- Session close is bounded: dropping stdin signals EOF, `CloseReport.workers`
  records reader/writer/stderr/watchdog completion (`workersStopped` is derived),
  and `CloseReport.complete` means the leader was reaped, Rosetta's IO workers
  stopped, and zero teardown errors occurred. Forced teardown after the grace
  period or write-watchdog timeout calls `IO.Process.Child.kill` (signaling the
  `setsid` process group on POSIX, or the child directly on Windows); once
  `tryWait` observes leader exit, Rosetta sends no signal and does not scan
  `/proc`. See [uniform process teardown](MIGRATION.md#uniform-process-teardown).

## Workspace symbols, source snapshots, and persisted excerpts

- `client.workspaceSymbols query timeoutMs cancel?` returns all candidates
  (rejecting reversed ranges or inconsistent `workspaceSymbol/resolve` replies).
- `client.lookupSymbols name container? timeoutMs cancel?` filters by exact name
  and optional `containerName`, resolving deferred ranges only for matches and
  deduplicating identical locations. `client.lookupSymbol` requires a unique
  location (reporting `invalidInput` on empty inputs, zero matches, or multiple
  matches).
- `snapshotRange doc range options evidence?` and `snapshotDocument doc options
  evidence?` capture a `SourceSnapshot` from a live document. `snapshotLocation
  client languageId location options collectDiagnostics?` and `snapshotSymbol
  client languageId name container? options collectDiagnostics?` enter
  `client.withSourceDocument` (borrowing an open overlay of matching
  `languageId` or reading and temporarily opening an unopened local file URI),
  clamping oversized UTF-16 columns and clipping tokens/diagnostics to
  slice-relative coordinates. Validate/serialize via `SourceSnapshot.validate`,
  `parseJson`, and `toJsonString`.

### Persisting excerpts in bundles

Describe workspace or external library excerpts with a relocatable `SourceTarget`:

- `SourceTarget.symbol name container?` — resolves via `snapshotSymbol`.
- `SourceTarget.file path range?` — resolves a workspace-relative POSIX path
  (rejecting absolute paths, backslashes, `.`/`..`, directories, and symlink
  escapes outside `client.config.root`).
- `SourceTarget.fileLines path startLine endLine` — resolves a
  workspace-relative POSIX path and inclusive 1-based line range
  `[startLine, endLine]` (`startLine ≥ 1`, `endLine ≥ startLine`), handling EOF
  both with and without a trailing newline and validating exact start/end lines
  on replay.
- `SourceTarget.definition reference extraLines` — probes a standalone reference
  using the profile's overlay preamble, `referenceEnvelope`, and
  `textDocument/definition`, rejects self-hits on the analysis overlay
  (including symlink aliases), and captures full lines
  `[target.range.start.line, min (target.range.end.line + extraLines) lastLine]`.

Pass `excerpts : Array SourceExcerptRequest` (default `#[]`) to `analyze`,
`analyzeSharedSession`, `analyzeWithClient`, or `analyzeIsabelleRequests`.
Excerpts are captured in order using `profile.collectDiagnostics` on the opened
target document, validated in `Bundle.validate`, stored in `Bundle.excerpts`
(optional in rev-3 JSON), and looked up via `Bundle.findExcerpt`.

Keep the original bundle private for replay. Even a display copy retains source
text, `SourceSnapshot.uri`, `DefinitionTarget.uri`, related diagnostic locations
and context `completion` and `provenance`. Review generated output before publishing.

## Error contract (`ClientError`)

| Constructor | Meaning |
| --- | --- |
| `cancelled method` | Caller cancellation |
| `deadline method` | Monotonic deadline elapsed |
| `closed` | Closing/closed client rejected work |
| `staleDocument uri expected actual?` | Handle version differs (`none` = closed) |
| `invalidInput detail` | Invalid local input, ownership, plan, or saved-data validation |
| `queueFull` / `pendingFull` | Outbound or pending-request capacity exhausted |
| `unsupported feature` | Required LSP feature unsupported |
| `disconnected` | Transport EOF or retirement |
| `protocol detail` | Malformed framing, JSON-RPC, feature data, non-UTF-16 encoding, or server-reply outbound queue overflow |
| `io cause` | Original `IO.Error` |
| `server code message data?` | Valid server error response (does not poison transport) |
| `documentCleanup uri version cause original?` | Scoped document release failed, retaining primary failure |
| `cleanup report original?` | Incomplete scoped cleanup, retaining primary failure |

Lift `IO` into `EIO ClientError` via `ClientError.io`, and convert back at the
application boundary with `.toIO (IO.userError ∘ toString)` or `EIO.toBaseIO`.
Rendered error text is diagnostic prose, not a machine interface.

## Bundles, coordinates, and Verso bridge (`import VersoRosetta`)

All `Rosetta`, `RosettaProverProfiles`, and `VersoRosetta` library modules use
Lean 4's `module` system:
- `VersoRosetta.Manual.Intent` (`CodeConfig`, `AuthoredSource`, `PendingRequest`,
  `PendingRequest.toRequest`, `SourceResolver`, `sourceContentHash`,
  `requestKey`, `pendingSourceExcerpt`), `VersoRosetta.Live`, and
  `VersoRosetta.Editor` are exported in both object and `meta` phases.
- Elaboration expanders and helpers (`lspCode`, `lspRef`, `pendingCodeRequest`,
  `pendingReferenceRequest`, `projectLivePendingRequest`, and `Quote`/`FromArgs`
  instances) are `public meta`.
- Runtime AST, collection/enrichment, and HTML rendering helpers (`Block.lspCode`,
  `Inline.lspReference`, `Block.lspSource`, `Payload`, `SourceExcerptPayload`,
  `collect`, `collectExcerpts`, `enrich`, `resolveModuleSources*`, `sourceHtml`,
  `codeHtml`, `referenceHtml`, `snapshotHtml`, `css`, `hoverJs`) are object-phase
  (add `meta import VersoRosetta` only if calling them from `meta` code).
- Downstream `module` documents can use `import VersoRosetta` (plus
  `meta import RosettaProverProfiles` when calling prover profile constructors
  inside `run_cmd`); downstream `module` libraries defining `public meta`
  expanders should use `public import VersoRosetta`.

- **Portable bundles**: Bundle revision 3 stores `RequestSnapshot` records
  (`key`, `context`, `kind`, `text`, `languageId`, `tokens`, `diagnostics`,
  `queries`, and optional `holes : Outcome (Array ObservedHole)`) with no
  authored `origins`, projecting diagnostics (including Lean's `fullRange?` when
  representable inside one request) and clamping oversized line columns.
  `Rosetta.contentHash` (`RequestSnapshot.contentHash`,
  `SourceSnapshot.contentHash`, shared with `VersoRosetta.sourceContentHash`)
  computes the canonical 64-bit lowercase hex digest over CRLF-normalized text
  for staleness/change detection. `holes` (`HoleKind`: `.proofHole`,
  `.assumption`, `.stub`; `.unsupported` omitted in JSON and restored on parse;
  checked via `hasObservedHoles`) records prover-observed hole evidence
  separately from generic LSP diagnostics (`.ok #[]` reports that the profile's
  hole observer found no holes, not a kernel proof certificate).
  `SourceRange` shares an immutable `SourceIndex` across
  slices (`CR`, `LF`, `CRLF` each count as one line break). Validate/serialize
  with `Bundle.validate`, `Bundle.parseJson`, `Bundle.toJsonString`, and match
  live requests via `RequestSnapshot.matchesRequest` / `Bundle.find`.
- **Manual syntax & keys**: Use `lspCode (context := "...")` blocks and
  `` {lspRef (context := "...")}[`expr`] `` roles (with an optional leading
  positional string key). Keyless requests require a named Lean module and
  derive a compact content/occurrence hash key disjoint from explicit keys.
  Custom extensions can call `pendingCodeRequest`, `pendingReferenceRequest`
  (single-line raw or unescaped quoted literals), `pendingSourceExcerpt`,
  `Block.lspSource`, `collectExcerpts`, and `PendingRequest.toRequest`.
- **Relocatable source resolution**: Compiled Manuals record `AuthoredSource`
  (module components, 64-bit CRLF-normalized `sourceContentHash`, optional
  `packageId?` from `Environment.getModulePackage?`) and compact UTF-16 line
  starts without embedding filesystem paths.
  - `resolveModuleSourcesWith locate part` verifies authored metadata, rejects
    conflicting hashes for one module, requires absolute regular files, and
    checks `sourceContentHash` against disk (the caller's `locate` owns any
    workspace/package containment policy).
  - `resolveModuleSources srcDirs part` builds on `resolveModuleSourcesWith` to
    resolve uniquely within canonical absolute `srcDirs` and reject missing,
    ambiguous, stale, or symlink-escaping files.
- **Collection, enrichment, and HTML rendering**:
  - `VersoRosetta.collect resolveSource part` and `VersoRosetta.enrich
    resolveSource bundle part (externalLink := ...)` are pure. `enrich`
    validates per-context distinct request order and membership (preserving
    first-occurrence order across repeated placements), attaches snapshots and
    `Block.lspSource` excerpts (`data-rosetta-location` via
    `formatUriLocation?`; un-enriched placeholders carry
    `data-rosetta-pending="true"`), and resolves `externalLink` only for unique
    definitions without a local link (local links always take precedence).
  - `sourceHtml`, `codeHtml`, `referenceHtml`, `diagnosticsHtml`, and
    `snapshotHtml` render ranged overlays, Verso hover tables, and diagnostics
    (pass live `origins` to `codeHtml`/`diagnosticsHtml` for `(source line N)`
    labels). `lspContexts` HTML asides omit `information`/`hint` generated
    diagnostics.

### Hover display and file locations

- **Replay.** `Bundle.toJsonString` and `Bundle.parseJson` preserve the original
  evidence. Render that bundle directly to keep rich hover formatting.
- **Display copies.** `sanitizeSnapshot`, `sanitizeSourceSnapshot` and
  `sanitizeBundle` turn Markdown hovers into visible `plaintext`. They and
  `sanitizeContextObservation` shorten paths in messages. These helpers leave
  structured data intact and cannot guarantee removal of private information.
- **Locations.** Use `formatUriLocation?`, `formatDefinitionTarget?` and
  `formatSnapshotDefinitionLocation?` for `basename:line` labels. They require
  a `file:` URI, decode UTF-8 escapes before splitting on either path separator,
  and omit invalid basenames. The snapshot formatter skips local targets.

`sanitizeDiagnosticText` treats diagnostics as plain text. It shortens common
absolute Unix, Windows, UNC and `file:` paths and keeps ordinary `:line[:col]`
suffixes. This is a display heuristic. Ambiguous punctuation, source code and
unusual filenames can cause missed paths or changed text. Applications with
strict privacy requirements should omit unreviewed prover text from exports.

`Lean.Markdown.parseDocument` parses CommonMark hovers. HTML from the prover
is displayed literally. Markdown links and images contribute only their labels.
The HTML renderer uses escaped text and a fixed set of tags.
If shortening changes a paragraph, it is displayed as text so a path split
across formatting can be shortened together. Editor popups use escaped prose
and fenced code. On-demand local hover keeps filesystem paths. Projected
hovers and diagnostics use the display heuristic.

### Editor projection and opt-in live mode

- `VersoRosetta.projectSnapshotToEditor request snapshot fallbackRef
  (sourceIndex? := none)` (requiring `[MonadEnv m]`) checks
  `snapshot.matchesRequest request`, sanitizes diagnostics (including
  `relatedInformation`) and hovers (sanitizing Markdown hovers via `Lean.Markdown` and
  fencing plaintext), maps ranges through `request.origins` (preferring
  `fullRange?`), and emits `Lean.MessageLog` entries, `Verso.Hover.CustomHover`
  leaves, and non-persistent, branch-local (`asyncMode := .local`) live semantic
  tokens merged into Lean/Verso's `textDocument/semanticTokens/full` and
  `textDocument/semanticTokens/range` handlers via `Verso.Doc.addSemanticTokens`
  (mapping Lean's advertised LSP legend—standard LSP 3.17 types/modifiers plus
  Lean-specific entries such as `leanSorryLike`—leaving surrounding Lean/Verso
  tokens intact, and skipping unknown server-private types/modifiers). Callers
  must ensure `request.origins` and any supplied `sourceIndex?` refer to the
  current `FileMap.source`; construct `EditorSourceIndex.ofString (← getFileMap).source`
  once per buffer. Spans at or after a surviving bare `\r` are suppressed.
- **Opt-in live mode**: Set `set_option rosetta.live true` and register a
  provider via `registerLiveProfile context mkProfile options` or
  `registerLiveContext context { profile, options }` (stored in a
  non-persistent `EnvExtension`). Registration is the explicit
  cache-invalidation boundary: re-registering a context invalidates cached
  snapshots and clears any latched startup failure while reusing a healthy
  matching `Client`. Providers that vary cache-relevant inputs not reflected in
  `ClientConfig`, `languageId`, or `provenance` (such as preambles or imports)
  must re-register to invalidate cached snapshots. Live analysis runs only when
  both `rosetta.live = true`
  and `Elab.inServer = true` (never during batch `lake build`):
  - Maintains one warm `Client` per context per file worker (`Std.Condvar`
    slot serialization woken immediately via push-based `IO.CancelToken.onSet`,
    allowing a blocked waiter to cancel under `-j1` with zero polling
    threads), `OwnedDocument` reuse via `didChange` when the overlay path is
    stable (recovering `ClientError.staleDocument` locally on an alive client
    without cold-restarting the LSP server, and reserving server restarts for
    terminal transport failures), focused single-request queries, an
    active-chain prefix cache (`O(N)` retained prefix items with at most one
    cached snapshot per prefix step—serving unchanged tail-focused prose edits
    with zero RPCs and no 256-entry FIFO cliff while trimming diverging
    branches before overlay mutation so ordinary code edits, recoverable
    diagnostic failures, and `Ctrl+Z` undos flow through normal `didChange` to
    the warm server), and an explicitly published `ActiveOverlay`
    (`ActiveAnalysis` + strictly fresh process-unique `AnalysisId`) invalidated
    before every overlay mutation and never inferred from a prefix cache hit
    alone.
  - Configures live sessions with `LiveAnalysisOptions` (`requestTimeoutMs?`,
    converting via `LiveAnalysisOptions.toAnalysisOptions` with
    `maxQueriesPerCodeBlock := 0` and `includeDefinitions := false`; live
    cancellation is driven automatically by Lean's `Core.Context.cancelTk?`),
    so partial overrides such as `{ requestTimeoutMs? := some 2000 }` never
    re-enable speculative per-token code-block hover bursts. Explicit
    `{lspRef}` queries remain eager, while `textDocument/hover` is served on
    demand through a strictly read-only chained LSP handler (covering Lean
    top-level constants, tokenless servers such as `coq-lsp`, Rust, C++, and
    Isabelle; lock-free against elaboration, never mutating the warm overlay,
    preserving native/`CustomHover` results, bridging both LSP and edit
    cancellation, and falling back safely to the underlying Lean/Verso hover
    whenever the active `AnalysisId` does not match—such as after deleting a
    trailing code block or undoing a cancelled mid-flight edit until the next
    foreign-code edit refreshes the overlay). Live providers execute as trusted in-process
    Lean callbacks and must honor cooperative cancellation and prompt
    resolution.
  - Validates `Client.isAlive` and `Client.matchesConfig` before cache lookup,
    resets the accumulated prefix for `context` whenever `profile.languageId`
    changes while preserving same-language prefixes across re-registration,
    bridges `Core.Context.cancelTk?` via `IO.CancelToken.onSet`, latches prover
    startup failures once per elaboration pass (warning once while recording
    subsequent same-language prefix blocks), evicts retired transports, and
    surfaces incomplete `CloseReport`s via `ClientError.cleanup`.
  - `lspCode` / `lspRef` call `projectLivePendingRequest` automatically; custom
    extensions can call `projectLivePendingRequest` or `projectLiveRequest`
    with optional `(checkProfile? : Option (ContextProfile → Except String Unit)
    := none)` evaluated after profile resolution and before client startup,
    cache lookup, or prefix recording (logging a warning and returning early on
    `.error msg`). For `Block.lspSource` / `SourceExcerptRequest` directives,
    call `projectLiveSourceExcerpt excerpt fallbackRef sourceIndex?
    checkProfile? addHover` (which captures via
    `DocumentSession.captureExcerpt`, caches per-target snapshots in the warm
    session with automatic local-file `(mtime, byteSize)` freshness checks,
    records captured `SourceExcerptSnapshot`s in a non-persistent `EnvExtension`
    readable via `liveSourceExcerpt? env key` / `liveSourceSnapshot? env key`
    for read-only Infoview widgets, and projects sanitized diagnostics and an
    optional excerpt hover preview via `projectSourceSnapshotToEditor`).
    Transactional directive expanders can wrap body elaboration in
    `withDeferredLiveProjections (action : m (Option α))` (requiring
    `[MonadFinally m]`; no-op unless both `rosetta.live` and `Elab.inServer` are
    enabled) so nested `lspCode`, `lspRef`, and custom
    `projectLivePendingRequest` calls skip unregistered contexts, capture the
    active registration revision and originating `Core.Context.cancelTk?`,
    enqueue in authored order, flush only when the outermost scope commits
    (`some _`)—discarding still-queued entries superseded by an in-scope
    `registerLiveContext` (even if same-language, while preserving
    already-analyzed same-language prefixes from before the scope) and honoring
    both originating and flush-time cancellation tokens—and discard without
    starting a prover or polluting `livePrefixExt` on rollback (`none`) or any
    exception during `action` (including `CoreM` resource limits and interrupts;
    once outer flushing begins, earlier flushed LSP writes cannot roll back).
    Callers restoring an `Environment` savepoint inside `action` must capture
    it within the active scope and must not restore an inner savepoint after
    `withDeferredLiveProjections` returns (violating this contract fails
    silently by leaving subsequent projections queued and unflushed).
  - Close warm sessions explicitly via `closeLiveSession context` or
    `closeLiveSessions` (which detach existing pool entries before retiring
    them, so concurrent calls allocate a fresh slot). See
    [`verso/examples/LiveLeanManual.lean`](../verso/examples/LiveLeanManual.lean).

## Prover profiles (`import RosettaProverProfiles`)

Open `Rosetta.ProverProfiles`. Direct client/diagnostic helpers:
`rustClientConfig` / `rustDiagnostics`, `coqClientConfig` / `coqDiagnostics`,
`clangdClientConfig` / `clangdDiagnostics`, `leanClientConfig` /
`leanDiagnostics`, and `isabelleClientConfig`. Composed profiles: `rustProfile`,
`coqProfile`, `clangdProfile`, `leanProfile`, and `isabelleProfile`.

- **Rust**: Enable `experimentalCapabilities.serverStatusNotification := true`
  and retain `"experimental/serverStatus"` for quiescence waits; set
  `workspace.symbol.search.kind = "all_symbols"` to include methods in workspace
  symbol search.
- **Rocq**: Waits for version-matching diagnostics, then requests completion.
- **clangd**: Supports `c`, `cpp`, `objective-c`, `objective-cpp`, owns
  `compileCommandsDir?`, `backgroundIndex`, and `--offset-encoding=utf-16`,
  supports `preamble`, wraps references in indexed static functions, and queries
  the final identifier of simple C++ qualified names.
- **Lean 4**: `LeanConfig` accepts optional `document?` (`none` = fresh virtual
  scratch `.lean` overlay; e.g. `some "_RosettaLive.lean"` for live `didChange`
  reuse) and optional `preamble`. Forces `hasWidgets := false`, retains
  `$/lean/fileProgress`, rejects bare CR, waits on
  `textDocument/waitForDiagnostics`, wraps references in `#check …`, and queries
  the final identifier of dot-qualified names.
- **Completeness / hole observers (`RosettaProverProfiles.Holes`)**:
  Built-in profiles populate `DiagnosticEvidence.holes` (projected onto each
  `RequestSnapshot` and `SourceSnapshot`) with prover-observed evidence:
  - `observeLeanHoles`: Lean 4 `sorry`/`admit` (`.proofHole`) and `axiom`
    (`.assumption`), skipping comments/strings/`«…»`, augmented by
    `"declaration uses 'sorry'"` diagnostics (catching macro-expanded `sorry`).
  - `observeCoqHoles`: Rocq `Admitted`/`admit` (`.proofHole`) and global
    `Axiom`/`Parameter`/`Conjecture` declarations (`.assumption`, excluding
    section-local `Variable`/`Hypothesis`), skipping nested `(* … *)` comments
    and strings.
  - `observeIsabelleHoles` / `observeIsabellePideHoles`: Isabelle PIDE
    `text_improper` (`sorry`/`oops`, `.proofHole`) on verified scratch theories
    (falling back to `.failed` on trailer timeout) or lexical scanning on source
    `.thy` excerpts, plus `axiomatization` (`.assumption`), skipping comments,
    cartouches (`\<open>…\<close>`, `‹…›`), symbol escapes, and quoted inner
    syntax.
  - `observeRustHoles`: Rust `todo!`/`unimplemented!` (`.stub`), skipping `//`
    and nested `/* … */` comments, normal/raw/byte/C strings, and char literals
    without misclassifying lifetimes.
  - `clangd` leaves `holes := .unsupported`.
- **Declarative JSON profile loader (`RosettaProverProfiles.Spec`)**:
  `ProverKind` (`rust`, `coq`/`rocq`, `clangd`, `lean`/`lean4`, `isabelle`),
  `ProfileSpec` (`ToJson`/`FromJson`, strictly rejecting unknown or
  prover-irrelevant fields), `ProfileSpec.validate`, `parseProfileSpecs`
  (accepting a JSON array or a context-keyed JSON object, rejecting duplicate
  contexts), `ProfileSpec.toProfile spec baseDir?`, `loadProfiles specs
  baseDir?`, and `loadProfilesFromFile path` (resolving relative `root` and
  path-containing `command`/`executable` values against `baseDir?`, anchored to
  `IO.currentDir` when `baseDir?` is relative, or the config file's parent
  directory).

## Isabelle profile

`isabelleProfile key config` (`IsabelleConfig`: `executable`, `root`,
`logic := "HOL"`, `sessionDirectories`, `imports := #["Main"]`,
`termReferences := false`, `noBuild := true`, `closeTimeoutMs := 5000`,
`readinessTimeoutMs := 30000`)
analyzes theory-body commands in a synthetic `theory … imports … begin … end`
overlay at a fresh URI under `root` without writing to disk. For multi-context
documents (fact `thm` and optional `term \<open>…\<close>` contexts), use
`IsabelleSessionConfig` (`validateContexts`, `resolveExecutable`,
`toProverConfig`, `toProfiles`) and `analyzeIsabelleRequests` to validate
inputs up front and share one `isabelle vscode_server` session via
`analyzeSharedSession`.

- Rejects bare CR before opening. Merges `PIDE/decoration` classes for the
  overlay URI and waits for idle indicators plus a unique trailer semantic
  marker (returning diagnostics with `completion.complete := false` and failed
  tokens if diagnostics arrive before a trailer timeout). Existing `.thy` files
  opened for `SourceExcerptRequest` validate against bare CR and report
  `completion.complete := false` with `tokens := .unsupported`.
- Isabelle2025-2 retains closed theory models until server exit; use bounded
  sessions for repeated `analyzeWithClient` calls. On Linux, Poly/ML can run in
  a separate process group from the JVM; run under an OS supervisor/subreaper if
  strict descendant containment is required. See
  [Run the Isabelle acceptance](../README.md#build-and-test).
