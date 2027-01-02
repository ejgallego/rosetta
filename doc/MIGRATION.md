# Migration guide

Rosetta lives in `ejgallego/rosetta`, providing the Lean/Std root package
`rosetta` (`import Rosetta`, `import RosettaProverProfiles`) and the nested
`verso-rosetta` bridge (`import VersoRosetta`). See [ORIGIN.md](ORIGIN.md) for
earlier VBP history and [API.md](API.md) for the current contract. Rosetta makes
no compatibility promise between revisions; update callers and saved bundles
together.

## Toolchain (`v4.38.0-rc2`)

Both packages and CI pin `leanprover/lean4:v4.38.0-rc2`; the `verso/` bridge pins
Verso `v4.38.0-rc2`.
Set your project's `lean-toolchain` to `leanprover/lean4:v4.38.0-rc2`, pin the
same Rosetta commit for `rosetta` and `verso-rosetta`, align any direct Verso
dependency to `v4.38.0-rc2`, and run `lake update`.

## Bundle revision 3 and `SourceSnapshot`

Regenerate saved analysis bundles (revisions 1 and 2 are rejected):

- `RequestSnapshot` stores `key`, `context`, `kind`, and `text` directly with no
  authored file `origins`, so saved bundles replay across checkout moves and
  prose edits. Use `snapshot.matchesRequest request` (or `bundle.find request`)
  and `request.authoredLocations diagnostic.range` on the live `Request`.
- Direct callers of `VersoRosetta.diagnosticsHtml` / `codeHtml` that want
  `(source line N)` annotations pass the live `origins : Array LineOrigin` as
  the trailing optional argument.
- `HighlightedPiece`, `SourceExcerpt`, `Document.sourceExcerpt`,
  `Client.sourceExcerpt`, and `Client.symbolSource` are replaced by
  `SourceSnapshot` (`snapshotRange`, `snapshotDocument`, `snapshotLocation`,
  `snapshotSymbol`, and `VersoRosetta.snapshotHtml`).
- Relocatable workspace/library excerpts use `SourceTarget` (`.symbol`, `.file`,
  `.fileLines`, `.definition`), `SourceExcerptRequest`, `Bundle.excerpts`
  (optional in rev-3 JSON), `Bundle.findExcerpt`,
  `VersoRosetta.pendingSourceExcerpt`, `Block.lspSource`, and
  `VersoRosetta.collectExcerpts`. Pass `excerpts` to `analyze`,
  `analyzeSharedSession`, `analyzeWithClient`, or `analyzeIsabelleRequests`.
  `Block.lspCode` and `Block.lspSource` TeX rendering uses `LeanVerbatim` with
  `Verso.Doc.TeX.escapeForVerbatim` so literal `\end{verbatim}` in source text
  cannot break LaTeX compilation.
- Diagnostic projection and validation preserve Lean's optional
  `Lsp.Diagnostic.fullRange?` in request/slice coordinates (clearing it when it
  spans generated text or multiple requests).
- `Rosetta.contentHash` (`RequestSnapshot.contentHash`,
  `SourceSnapshot.contentHash`) exposes the shared 64-bit CRLF-normalized
  source-text fingerprint (unified with `VersoRosetta.sourceContentHash`) for
  binding review records alongside selector/context (non-cryptographic,
  Lean-toolchain-dependent, no verification/freshness/integrity guarantee).

## Uniform process teardown

Rosetta relies uniformly across OSes on Lean's `IO.Process.Child` (`tryWait`
and `kill`), with no Linux `/proc` scanning:

- Termination ownership is coordinated under the transport mutex so at most one
  of the write watchdog or `Client.close` calls `child.kill` (signaling the
  `setsid` process group on POSIX, or the child directly on Windows).
- Once leader exit is observed (`tryWait` returns `some _`), Rosetta sends no
  signal. Because `tryWait` and `child.kill` remain separate operations on top
  of Lean 4.37's background-reaping runtime, a narrow race remains if the leader
  exits between them.
- `CloseReport.complete` means the leader was reaped, Rosetta's IO workers
  stopped, and zero teardown errors occurred. Descendants holding stdio open
  produce `workersStopped := false`; descendants with redirected stdio after a
  voluntary leader exit require an OS supervisor (e.g. a Linux subreaper) for
  strict containment.

## Core sessions, transport, and prover profiles

- `Rosetta.Transport` and `Rosetta.Client` use event-driven `Std.Condvar` and
  `Std.Async.Selectable.one` waits for the outbound writer, idle write watchdog,
  and per-request response waits (polling every 2 ms only while an outbound
  write is actively in flight). Mid-write
  cancellation on a healthy pipe queues `$/cancelRequest` behind the active
  frame without retiring the transport.
- `Client.request` rejects both `"textDocument"` params and `textDocument/*`
  methods; use a versioned `Document` handle (`Document.request` accepts either
  `params.textDocument` or top-level `params.{uri,version?}` when absent).
- `ClientConfig.matches` (fast-path identical configs, otherwise canonicalizing
  both roots) and `Client.matchesConfig` (always canonicalizing `config.root`
  against the startup root to detect moved/re-symlinked workspaces) share
  canonical root resolution. `analyzeSharedSession` runs multiple compatible
  contexts in one LSP session; `DocumentSession` (`DocumentSession.new`,
  `Client.withDocumentSession`, `DocumentSession.syncOverlay`,
  `DocumentSession.analyze`, `DocumentSession.release`, replacing
  `analyzeWithDocument` with its raw `ownedRef`) borrows an initialized `Client`
  and owns one warm `OwnedDocument` across edits with optional `focusKey?` and
  `AnalysisOptions.includeDefinitions`, returning `(Bundle × Option ActiveAnalysis)`
  (pairing the read-only versioned `Document` with `Projection`, plus
  `Projection.projectPosition?` and `ActiveAnalysis.hover`, valid across
  unchanged-text reuse until a real edit/reopen/release advances or closes the
  admitted version).
- `RosettaProverProfiles` is organized into per-prover submodules (`Common`,
  `Rust`, `Coq`, `Clangd`, `Lean`, `Isabelle`) re-exported from
  `RosettaProverProfiles`:
  - `leanProfile` / `LeanConfig` support `lean --server` and `lake serve` with
    optional `document?` and `preamble`.
  - `IsabelleSessionConfig` (`validateContexts`, `resolveExecutable`,
    `toProverConfig`, `toProfiles`) and `analyzeIsabelleRequests` run fact and
    optional term contexts in one shared `isabelle vscode_server` session.
  - Profiles may attach overlay-scoped `AnalysisOverlay.collectDiagnostics?` and
    inspect `Document.isInitialVersion`.

## Verso bridge, live editor mode, and sanitization

- **Full Lean 4 `module` system support**:
  - Every `Rosetta`, `RosettaProverProfiles`, and `VersoRosetta` library module
    (including `VersoRosetta.Render`, `VersoRosetta.Manual.Intent`,
    `VersoRosetta.Manual`, and `VersoRosetta`) now uses Lean 4's `module`
    system: `VersoRosetta.Manual.Intent` (`CodeConfig`, `AuthoredSource`,
    `PendingRequest`, `pendingSourceExcerpt`, etc.), `VersoRosetta.Live`, and
    `VersoRosetta.Editor` are exported in both object and `meta` phases;
    elaboration expanders/helpers (`lspCode`, `lspRef`, `pendingCodeRequest`,
    `pendingReferenceRequest`, `projectLivePendingRequest`, `Quote` and
    `FromArgs` instances) are `public meta`; runtime collection, enrichment, and
    HTML rendering helpers stay object-phase.
  - Downstream `module` Verso books can use `import VersoRosetta` (plus
    `meta import RosettaProverProfiles` when invoking prover profiles inside
    `run_cmd`); downstream `module` libraries defining `public meta` expanders
    should use `public import VersoRosetta`. Because `Quote` instances for
    `PendingRequest` / `AuthoredSource` / `SourceTarget` are `meta`, downstream
    `module` structures containing them should derive `Quote` inside a
    `meta section` (`meta section; deriving instance Quote for MyData; end`) or
    write a `meta instance`.
- **Source resolution & enrichment**:
  - `AuthoredSource` stores module name, 64-bit `sourceContentHash`
    (CRLF-normalized), and optional `packageId?` from
    `Environment.getModulePackage?` (keeping `.olean` artifacts relocatable).
  - `resolveModuleSourcesWith locate part` is the core verification engine for
    custom/package-aware locators (such as a Lake workspace graph).
    `resolveModuleSources srcDirs part` is a plain `srcDirs`-only wrapper over
    `resolveModuleSourcesWith` (the former `packageSrcDirs?` parameter was
    removed; use `resolveModuleSourcesWith` for package-scoped lookup).
  - `VersoRosetta.enrich` validates per-context distinct request order and
    membership (preserving first-occurrence order across repeated placements)
    and attaches `Block.lspSource` excerpts.
  - Custom Verso extensions can reuse `pendingCodeRequest`,
    `pendingReferenceRequest`, `pendingSourceExcerpt`, and
    `PendingRequest.toRequest`.
- **Editor projection & opt-in live mode**:
  - `VersoRosetta.Editor` exports `EditorSourceIndex` and
    `projectSnapshotToEditor` (now requiring `[MonadEnv m]`, preferring
    `fullRange?` when present, and projecting `snapshot.tokens` into a
    non-persistent `EnvExtension` merged into Lean/Verso's
    `textDocument/semanticTokens/full` and `textDocument/semanticTokens/range`
    LSP handlers via `Verso.Doc.addSemanticTokens`).
  - `VersoRosetta.Live` (split internally into `VersoRosetta.Live.Session`,
    `VersoRosetta.Live.Hover`, and the `VersoRosetta.Live` facade) adds
    `rosetta.live` (active only when both `rosetta.live = true` and
    `Elab.inServer = true`), `LiveAnalysisOptions` (`requestTimeoutMs?`;
    `LiveAnalysisOptions.toAnalysisOptions` always disables
    `maxQueriesPerCodeBlock` and `includeDefinitions`, while live cancellation
    is driven by Lean's `Core.Context.cancelTk?` via push-based
    `IO.CancelToken.onSet`), `LiveContextConfig` (`{ profile, options }`, with
    registration as the explicit cache-invalidation boundary; dynamic
    `providerCacheKey?` / `LiveContextConfig.ofProfile` removed),
    `registerLiveContext`, `registerLiveProfile`, `projectLiveRequest`,
    `projectLivePendingRequest`, `withDeferredLiveProjections`,
    `closeLiveSession`, `closeLiveSessions`, and a strictly read-only chained
    on-demand `textDocument/hover` handler backed by explicitly published
    `ActiveAnalysis` overlays keyed by a strictly fresh process-unique
    `AnalysisId` (with `Std.Condvar` slot locking woken by `IO.CancelToken.onSet`,
    local `.staleDocument` recovery on healthy clients without cold-restarting
    the LSP server, linear active-chain prefix caching with at most one snapshot
    per prefix step that evicts diverging branches before overlay mutation so
    ordinary code edits and `Ctrl+Z` undos flow through normal `didChange`,
    language-isolated prefix resets, startup-error latching, and safe fallback
    to the underlying Lean/Verso hover when the active `AnalysisId` mismatches,
    such as after deleting a trailing code block).
  - `projectLiveRequest` and `projectLivePendingRequest` accept an optional
    `checkProfile? : Option (ContextProfile → Except String Unit) := none` hook
    evaluated after profile resolution and before client startup, cache lookup,
    or prefix recording.
  - For live external source excerpts (`Block.lspSource`), use
    `DocumentSession.overlayUri?`, `DocumentSession.captureExcerpt`,
    `projectSourceSnapshotToEditor` (bounded to `defaultMaxExcerptDiagnostics`
    diagnostics per directive—prioritizing errors stably before warnings and
    informational messages—with an omitted-count summary),
    `projectLiveSourceExcerpt` (re-capturing directly against the warm session
    on every projection with no persistent excerpt cache; external edits alone
    do not trigger re-elaboration; conflicting keys warn without overwriting or
    erasing earlier entries; colliding static overlays—including `.definition`
    probes on static profiles—release cleanly so code hovers safely fall back
    until the next `projectLiveRequest`, or use separate contexts for
    continuous hovers), and `liveSourceExcerpt? env request` (matching via
    `SourceExcerptSnapshot.matchesRequest`) for read-only Infoview lookup.
- **Hover display and paths.** Render the original rev-3 bundle for rich HTML
  and faithful replay. Existing bundles need no migration. `sanitizeBundle`,
  `sanitizeSnapshot` and `sanitizeSourceSnapshot` now produce `plaintext`
  hovers. Go back to the original evidence if you need the Markdown.
  - The bridge now uses `Lean.Markdown.parseDocument` from the pinned Lean
    toolchain. CommonMark leaves `~~strikethrough~~` literal. Markdown links
    and images retain only their labels. Prover HTML is displayed literally.
    Editors show escaped text and fenced code. HTML may drop inline
    formatting in paragraphs with shortened paths.
  - `sanitizeDiagnosticText` shortens common paths on a best-effort basis.
    It no longer interprets Markdown delimiters in plain diagnostics or code.
    On-demand local hover preserves paths. Use `formatUriLocation?`,
    `formatDefinitionTarget?` or `formatSnapshotDefinitionLocation?` when you
    have structured locations.
  - Keep `analysis.json` private. Display copies still include source text,
    structured URIs and metadata. See
    [the display contract](API.md#hover-display-and-file-locations).
