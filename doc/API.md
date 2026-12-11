# Rosetta API and structured failures

Experimental APIs for the standalone Rosetta core and VersoRosetta bridge.
See the [package overview](../README.md) for installation, toolchain, and runtime requirements.

## The retained surface

`import Rosetta` exposes the Lean/Std core. Call `analyze profiles requests`
to start and close one language server for each context used in the request
list, or `analyzeSharedSession profiles requests` to run multiple contexts
sharing a single compatible `ClientConfig` inside one session. If you already
own an initialized client, pass it to `analyzeWithClient` to run one profile's
requests on that server.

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

Both calls return a portable `Bundle`. The request list describes authored
code blocks and references. The profile supplies the project document,
reference syntax, and a `collectDiagnostics` callback. For live errors, callers
can match on `ClientError`. Saved feature failures carry diagnostic text in
`Outcome.failed`.

### Session ownership

`analyzeWithClient` requires every request to use the profile's context key.
The profile's client configuration must match the initialized client's
configuration after resolving the project root. The composed text is sent
as an unsaved LSP overlay. A relative profile document path is resolved under
the initialized client's project root.

If the caller has that file open, Rosetta uses the URI from the caller's
original `didOpen`. For example, a profile naming `./src/lib.rs` can borrow
an overlay opened as `src/lib.rs`. A symlink to the file works the same way.
Rosetta compares resolved local paths, so separate hard-link names remain
distinct. An unsaved file can also be found through a symlink to its existing
directory. If the path includes a dangling symlink, opening it returns
`ClientError.invalidInput`. Use the target path to open the unsaved file.
The language and composed text must match. A mismatch returns
`ClientError.invalidInput` before Rosetta sends another `didOpen` or any
feature requests. After analysis the caller can keep using the borrowed
overlay. Rosetta sends `didClose` only for a document it opened itself.

Borrowing checks the document version again when the callback returns. To run
overlapping analyses on the same file, open the matching overlay yourself
before starting either analysis. A temporary overlay belongs exclusively to
the scope that opened it. A competing scope fails before its callback runs.
Both kinds of callback receive a query-only `Document`. Use
`snapshotRange document range` inside the callback to read and analyze that
version. To edit a file, retain the `OwnedDocument` returned by
`client.openDocument`. Each successful `owner.change text` returns the owner
of the new version. An edit or close invalidates borrowers of the old version.

When the writer queue is full, a temporary scope waits up to the configured
client timeout to enqueue `didClose`. If that expires, analysis returns
`documentCleanup` and the client keeps the overlay reserved for cleanup.
The error carries the wire URI and version of that scope. Once the queue drains,
pass both directly to `client.retryDocumentClose uri version`. A later version of
the same URI stays open if the caller retries an old error.

### Analysis options

Both analysis calls accept an optional `AnalysisOptions` argument.

| Option | Effect |
| --- | --- |
| `maxQueriesPerCodeBlock` | Select up to this many eligible semantic token positions per code block for hover and definition requests. The default is 32. Zero still collects diagnostics and coloring, and authored references are queried separately. |
| `requestTimeoutMs?` | Set a fresh deadline in milliseconds for each semantic token, hover, or definition request. The default uses the client's request timeout. |
| `cancel?` | Check cancellation between phases and pass the token to the diagnostic callback and feature requests. `analyze` also passes it to each session it starts. A pre-cancelled call exits before launching a server. |

A profile supplies `collectDiagnostics document cancel?`. Forward `cancel?`
to diagnostic requests, `snapshotRange` when reading highlighted source,
and `client.waitForNotification` when waiting for server readiness. A profile
with its own polling loop must check the token in that loop. The profile chooses
its diagnostic deadline. Server initialization and cleanup use their own
lifecycle timeouts. Cancellation between phases reports
`ClientError.cancelled "analysis"`. A cancelled feature request reports its
LSP method. A document release failure preserves any original error inside
`ClientError.documentCleanup`.

A direct call to `Document.semanticTokens` with a pre-cancelled token returns
`ClientError.cancelled "textDocument/semanticTokens"` before choosing the
server's full or range method.

Diagnostics use an exact wire URI when present. For other URIs, versioned
diagnostics require a unique overlay at that version with either the same
decoded local path or the canonical path captured when it opened.
Unversioned diagnostics require a unique match on the decoded path,
including percent-encoded spellings such as `%2B` for `+`. This match uses
no filesystem resolution or dot-segment normalization.

### Client and document operations

| Entry point | Contract |
| --- | --- |
| `Client.withSession config action cancel?` | Start a client, run the action, and close the session on success or failure |
| `Client.start config cancel?` | Acquire a manually owned client in `EIO ClientError` |
| `client.request method params timeoutMs cancel?` | Workspace/session RPC (`"textDocument"` params and `textDocument/*` methods are rejected and require a versioned `Document` handle); return the JSON result or throw `ClientError` |
| `client.notify method params` | Admit a workspace/session notification to the bounded queue |
| `client.latestNotification method` | Observe retained params for a configured general notification method (`BaseIO`) |
| `client.openDocument uri languageId text` | Return an editable `OwnedDocument` for the supplied URI. A second open of the same local file returns `invalidInput`, including through a path alias. |
| `client.withDocument uri languageId text action` | Own a scoped document or borrow an open overlay with matching language and text |
| `client.document? uri` | Return a query-only `Document` with its original wire URI, including when looking up a local file alias. |
| `document.withBorrowed languageId action text?` | Run a callback on this exact admitted version and keep its overlay open. Optionally require matching text |
| `document.text` | Read the exact text through a current versioned handle |
| `document.request method params timeoutMs cancel?` | RPC with matching URI/version (`params.textDocument` when present, rejecting top-level `uri`/`version` alongside it, or top-level `params.{uri,version?}` when absent such as Lean's `textDocument/waitForDiagnostics`), checked at admission and delivery |
| `document.hover position timeoutMs cancel?` | Decode hover contents from this version, including a successful empty result |
| `document.languageId` | Read the language ID supplied when this version was admitted |
| `owner.change text` | Admit an edit and return the owner for the new version |
| `document.diagnostics` | Read the snapshot through a current handle |
| `owner.close` | Close the owned version |
| `document.isInitialVersion` | Return `true` when this admitted handle is the first open of its URI and canonical path in this session and has not been modified via `didChange` |
| `client.retryDocumentClose uri version` | Retry release of a temporary scope whose close could not enter the writer queue |
| `client.close` | Return a shared `CloseReport` in `BaseIO`, including incomplete cleanup |

Pass `(cancel? := some token)` to either startup call to cancel the LSP
handshake. If the token is already cancelled, Rosetta returns
`ClientError.cancelled "initialize"` before spawning the prover. If Rosetta
observes cancellation while the prover is still handling `initialize`, it
closes the transport and terminates the still-running prover (on POSIX, its
`setsid` process group; on Windows, the child process directly) before
returning that error. The prover receives no further LSP requests or
notifications during that wait. Incomplete teardown returns
`ClientError.cleanup` with the close report and the original cancellation.
Once startup succeeds, pass the token explicitly to any requests or waits you
want to cancel.

Fallible operations above use `EIO ClientError`. Deadlines and caller-owned
cancellation tokens remain optional request parameters. The client-wide
capabilities, stderr, and notification observations are `BaseIO` operations.
`document.client` is a plain accessor for session-wide readiness observations;
it does not replace versioned document admission.

A caller that manages its own session can inspect the close report, then use
`report.finish result` to combine it with the action’s `Except ClientError α`.
This preserves the original error if cleanup also failed, as `withSession` does. Workspace and document requests remain separate because
only the latter carry a versioned document handle.

Source composition (`compose`, `Projection.mapRange`), portable bundle
validation/matching (`Bundle.validate`, `Bundle.find`), and the Verso bridge
retain their existing responsibilities. `VersoRosetta.collect resolveSource part`
and `VersoRosetta.enrich resolveSource bundle part` are pure operations on Manual
parts. Both take a `SourceResolver` of type `Lean.Name → Except String String`.

## Workspace symbols and source snapshots

To capture a named symbol, pass its name and optional container separately.
The following call captures a Rust method after the server has indexed the project.

```lean
snapshotSymbol client "rust" "compress" (container? := some "EdwardsPoint")
```

The result is `(Lsp.Location, SourceSnapshot)` containing the indexed location
and portable evidence for the selected slice (clamping oversized UTF-16 columns
to their line ends). The server chooses the range. An index entry spanning
`MyType measure();` yields that declaration. An entry spanning only `measure`
yields only the name.

Use `client.lookupSymbols "compress" (container? := some "EdwardsPoint")`
for an array of distinct `Lsp.Location` values in server order. The array can
be empty or contain several locations. Rosetta sends the name to `workspace/symbol`
and filters candidates by exact name and optional server-reported
`containerName`. It requests `workspaceSymbol/resolve` only for matching
candidates with a deferred range. Duplicate hits at the same URI and range
count as one location. Omitting the container searches across all containers.
`client.lookupSymbol name container?` requires exactly one matching location.
Both calls work on the index alone, including for an unopened non-file URI.
For all search candidates, use `client.workspaceSymbols query`. Both search APIs
reject reversed ranges and reject a resolve response that changes the candidate's
name, kind, URI or previously supplied container.

`workspaceSymbols`, `lookupSymbols`, and `lookupSymbol` take optional
`timeoutMs` and `cancel?` arguments. For Go to Definition, call
`document.definitions position` with the position of the reference you want to
follow. In `MyType measure();`, asking at the start of the declaration can take
you to the definition of `MyType`. Named lookup therefore uses only the indexed
location. The direct definition request returns all targets from the server,
including an empty array or several targets.

Use `snapshotRange doc range options evidence?` for a slice of a live document,
or `snapshotDocument doc options evidence?` for its full admitted text.
`snapshotRange` requires a range in bounds on UTF-16 boundaries. Use
`snapshotLocation client languageId location options collectDiagnostics?` when
you have an `Lsp.Location` (e.g. from `lookupSymbols` or `definitions`), or
`snapshotSymbol client languageId name container? options collectDiagnostics?`
to resolve a unique workspace symbol and capture its indexed range. Both enter
`client.withSourceDocument`: an already-open live overlay is borrowed (requiring
the same `languageId`), and an unopened local file URI without a query or
fragment is read from disk and opened for the duration of the capture. Other
URIs require an open overlay. A competing temporary scope returns
`ClientError.invalidInput`, and a concurrent edit or close that invalidates a
borrowed version is reported at scope release. Both clamp oversized UTF-16
columns on existing lines and reject reversed ranges, missing lines, or
surrogate-pair splits with `ClientError.protocol`.

The resulting `SourceSnapshot` stores the workspace URI, selected range, exact
text (including Unicode and CR, LF, or CRLF line endings), and language ID. It
clips tokens and intersecting diagnostics to the slice and records their ranges
relative to the captured text. The stored workspace range must span exactly the
text's line breaks and UTF-16 columns. Query ranges are also slice-relative.
Definition locations retain their server coordinates. Standalone snapshots have
no request keys or `localTargets`.

Snapshots use the same `AnalysisOptions` as composed analysis, including
`queryTokenTypes`, `maxQueriesPerCodeBlock`, `requestTimeoutMs?` and `cancel?`.
Pass `{ maxQueriesPerCodeBlock := 0 }` when only text, tokens, and diagnostics
are needed. By default they request semantic tokens for the selected range when
the server supports range tokens, fall back to full-document tokens when
available, and use the latest diagnostics admitted for the document version.
Missing token support yields `Outcome.unsupported` and server errors on optional
features yield `Outcome.failed`; explicit `document.semanticTokens range?` calls
still return `ClientError.unsupported` or `ClientError.server`. Supply
`DiagnosticEvidence` (or `collectDiagnostics?`) from a readiness collector for
that version to control diagnostics and optionally supply tokens.

Exact lookup reports `ClientError.invalidInput` if the name or supplied
container is empty. `lookupSymbol` and `snapshotSymbol` also report it when the
server returns zero or several distinct matching locations. Malformed replies,
timeouts, disconnections and source-reading failures propagate.

Initialization options remain caller-owned. For example, rust-analyzer needs
`workspace.symbol.search.kind = "all_symbols"` to include methods. Workspace
indexing readiness is also server-specific. For rust-analyzer, enable status
notifications and retain the latest status before starting the session.

```lean
Client.withSession { config with
    experimentalCapabilities := config.experimentalCapabilities.mergeObj
      (Json.mkObj [("serverStatusNotification", toJson true)])
    retainedNotificationMethods := config.retainedNotificationMethods.push "experimental/serverStatus" } fun client => do
  let _ ← client.waitForNotification "experimental/serverStatus" (fun status =>
    (status.getObjValAs? Bool "quiescent").toOption == some true) 30000
  snapshotSymbol client "rust" "compress" (container? := some "EdwardsPoint")
```

`Client.latestNotification method : BaseIO (Option Json)` returns the latest
params for a configured general notification method. `none` means no retained
value (including an unconfigured method); `some Json.null` means a notification
with null params arrived. Each configured method retains one value, including
updates received during initialization. A newer busy status replaces an older
ready status. The default retains no methods. There is no Rust-specific status
field or API in the core.

`Client.waitForNotification method predicate timeoutMs cancel?` requires that method in
`retainedNotificationMethods`; otherwise it fails with `ClientError.invalidInput`.
It returns the retained JSON params that satisfied the predicate, independent
of journal eviction. It reports `ClientError.cancelled method` when the
supplied token is cancelled and `ClientError.deadline` when the predicate
misses its deadline. The caller configures the method before startup and supplies
its readiness predicate and any experimental capabilities. The returned params
describe the observed status at the time of the wait.

`Client.notifications` independently retains the latest 512 general notifications
with an eviction count. Diagnostics remain in `Document.diagnostics`, outside
both general-notification stores. The generic API accepts server-reported symbol
names and containers without parsing language-specific syntax.

`SourceSnapshot.validate`, `SourceSnapshot.parseJson` and
`SourceSnapshot.toJsonString` check the stored range and slice-relative evidence.
`VersoRosetta.snapshotHtml snapshot` renders a standalone panel using the same
styles and hover table as Manual replay and displays diagnostics with
one-based workspace line numbers.

### Persisting workspace and library excerpts in bundles

To capture and replay `SourceSnapshot` excerpts from existing workspace or
external library files alongside authored snippets without embedding host
filesystem paths, describe each excerpt with a relocatable `SourceTarget`:

- `SourceTarget.symbol name container?` resolves via `snapshotSymbol`.
- `SourceTarget.file path range?` resolves a workspace-relative POSIX file path
  (validating against absolute paths, backslashes, `.`/`..` segments, directory
  targets, and symlink escapes outside `client.config.root`).
- `SourceTarget.definition reference extraLines` probes a reference through the
  profile's `referenceEnvelope` and `textDocument/definition` inside the
  context's single composed overlay (sharing chapter-local scope from preceding
  authored `Request`s while omitting probe-only diagnostics from
  `generatedDiagnostics`), rejects self-hits on the composed overlay (including
  canonical symlink aliases), validates the server's returned range, and opens
  the target file (including external library/toolchain sources) covering full
  lines `[target.range.start.line, min (target.range.end.line + extraLines) lastLine]`.

Pass `excerpts : Array SourceExcerptRequest` (default `#[]`) to `analyze`,
`analyzeSharedSession`, `analyzeWithClient`, or `analyzeIsabelleRequests`.
Source excerpt capture groups resolved excerpts by target document URI so each
target file is opened and analyzed once per context (reusing full semantic
tokens when range tokens are unsupported) while preserving requested excerpt
order. It calls `profile.collectDiagnostics` on the opened target document
(for composed overlays, a profile may also attach an overlay-scoped
`AnalysisOverlay.collectDiagnostics?` collector; `isabelleProfile` uses that
together with `Document.isInitialVersion` so marker-verified PIDE readiness runs
only on the initial open of its generated scratch theory, while existing `.thy`
files validate against bare CR and return `completion.complete := false` with
`tokens := .unsupported` because Isabelle's unversioned `PIDE/decoration`
notifications cannot certify freshness across edits without the trailer marker).
Captured excerpts
are validated by `Bundle.validate` (including checking `.file` range matches),
serialized in `Bundle.excerpts` (optional in rev-3 JSON for compatibility with
bundles containing no excerpts), and looked up via `Bundle.findExcerpt`. Note
that while `SourceTarget` / `SourceExcerptRequest` selectors are relocatable and
replay works offline without a prover, the captured `SourceSnapshot.uri`,
structured `DefinitionTarget.uri`, and machine-facing `ContextObservation`
`completion`/`provenance` JSON retain the capture machine's coordinates—including
after `sanitizeBundle`, which sanitizes display text while preserving structured
URIs and machine metadata for `externalLink` matching and auditing. Render
display locations
through `formatUriLocation?` / `formatDefinitionTarget?` /
`formatSnapshotDefinitionLocation?` (used automatically for `Block.lspSource`'s
`data-rosetta-location` attribute; un-enriched `Block.lspSource` placeholders
carry `data-rosetta-pending="true"`); callers publishing bundles to public
repositories should rewrite structured `uri`, `completion`, and `provenance`
fields if host paths must not appear in the JSON artifact itself.

In `VersoRosetta`, custom extensions can build relocatable excerpt blocks with
`VersoRosetta.pendingSourceExcerpt context target key?` and `Block.lspSource`,
collect them across a Manual with `VersoRosetta.collectExcerpts part`, and
attach their saved snapshots offline via `VersoRosetta.enrich` (which validates
excerpt identities, resolves `externalLink`s on excerpt queries, includes
excerpt-only contexts in `Block.lspContexts`, and renders `data-rosetta-location`
using `formatUriLocation?`).

## Error contract

`ClientError` is the machine-facing failure interface:

| Constructor | Meaning |
| --- | --- |
| `cancelled method` | Caller cancellation |
| `deadline method` | The operation's monotonic deadline elapsed |
| `closed` | Closing/closed client rejected work |
| `staleDocument uri expected actual?` | Handle version differs; `none` means the URI is closed |
| `invalidInput detail` | Invalid local input, query ownership, plan, or saved-data validation |
| `queueFull` / `pendingFull` | Outbound admission or pending-request capacity exhausted |
| `unsupported feature` | A required feature such as document synchronization is unsupported |
| `disconnected` | Transport EOF or retirement |
| `protocol detail` | Malformed framing, JSON-RPC, or server feature data, including incompatible `positionEncoding` or `offsetEncoding` |
| `io cause` | Original `IO.Error`, preserving its constructor and fields |
| `server code message data?` | A valid server error response; arbitrary integer codes survive |
| `documentCleanup uri version cause original?` | Scoped document release failed, retaining any primary failure |
| `cleanup report original?` | Incomplete scoped cleanup, retaining any original typed failure |

Absent server error data is `none`; explicit JSON null is `some Json.null`.
A successful JSON null result stays a successful result. A valid server error
does not poison the transport or cancel an already completed request. Malformed
responses fail the transport as protocol errors.

Normal `IO` actions lift into `EIO ClientError` using `ClientError.io`, including
inside session/profile callbacks. Converting back to `IO` is explicit at the
application boundary. For example, a command-line entry point can choose:

```lean
import Rosetta
open Rosetta

def analyzeIO (profiles : Array ContextProfile) (requests : Array Request) : IO Bundle :=
  (analyze profiles requests).toIO (IO.userError ∘ toString)
```

Library callers can instead catch and match `ClientError`, or use the standard
`EIO.toBaseIO` to obtain `Except ClientError α`. `EIO.asTask` preserves the error
type across concurrent operations. Rendered error wording is diagnostic text,
not a machine interface. The API remains subject to the project's normal
no-compatibility policy between revisions.

## Analysis, snapshots and rendering

The analysis and lookup operations have distinct roles:

- `lspCode` records authored source to analyze in a registered context.
- `lspRef` queries an expression in that context's composed scope, using the
  profile's language-specific wrapper. It does not search a workspace index.
- `lookupSymbols` finds all distinct indexed locations for an exact symbol name
  and optional container. `lookupSymbol` requires one location.
- `snapshotRange` captures reusable evidence for a live workspace slice.
  `snapshotDocument` captures the full document. `snapshotLocation` captures an
  `Lsp.Location` (borrowing an open overlay or opening a local file), and
  `snapshotSymbol` combines indexed lookup and location capture.

`analyze` degrades explicit optional-feature server errors into `Outcome.failed`
and unavailable capabilities into `Outcome.unsupported`. Transport, protocol,
version, cancellation, deadline, IO and cleanup failures abort with their typed
`ClientError`.

Set `AnalysisOptions.queryTokenTypes` to choose which semantic token types
receive eager hover and definition queries in code blocks. It
defaults to `defaultQueryTokenTypes` and works alongside
`maxQueriesPerCodeBlock`. Explicit references are queried independently.

`QuerySnapshot.definitions` preserves the ranges returned by the prover.
For a definition in the composed document, `analyze` maps its selection range
back to the request keys in `localTargets`. Source projection and authored
locations recognize CR, LF and CRLF line endings. A live diagnostic or
definition selection that extends past the end of a line is clamped to that
line. Diagnostics on generated text retain normalized coordinates in the
composed document.

Bundle revision 3 stores portable `RequestSnapshot` records (`key`, `context`,
`kind`, `text`, `languageId`, `tokens`, `diagnostics`, `queries`) with no
authored file `origins` and diagnostics (including Lean's optional `fullRange?`,
cleared when it cannot be represented inside a single request) in request
coordinates.
Use `request.authoredLocations diagnostic.range` with the live `Request` to
recover locations in the authored file.
`Bundle.parseJson` and `Bundle.toJsonString` validate bundles when decoding and
encoding JSON strings. Callers handle reading and writing those strings.
Live semantic tokens and replay share `validateSemanticSpans`: ranges must be
positive, single-line, ordered, non-overlapping and on valid UTF-16 boundaries.

A profile can supply tokens in `DiagnosticEvidence.tokens?`. The default
`none` requests standard LSP semantic tokens. A supplied `Outcome.ok` must
contain valid spans in the full overlay's UTF-16 coordinates. Rosetta validates
them before projecting them into each request. Explicit `Outcome.failed` and
`Outcome.unsupported` are carried to the request snapshots. The same saved
token representation supports offline replay.

Set `ContextProfile.overlay` to an action that supplies the document,
preamble and postamble during analysis preparation. Use
`AnalysisOverlay.static path` for a fixed document, with optional preamble and
postamble arguments. Relative paths resolve under the client's project root.
The envelope can produce generated diagnostics outside the authored request
ranges. Set `ContextProfile.validateSource` to check
each authored input during preparation. A failed check returns
`ClientError.invalidInput` before the overlay opens.

`ContextProfile.referenceEnvelope` supplies the text before and after each
reference. Its index starts at zero in each overlay and advances only for
reference requests. The default supplies two empty strings.

Each `SourceRange` stores its immutable `SourceIndex`. To split a file into
many pieces, construct that index once and pass it to each slice. A second
version of the file gets its own index, even if the URI is the same.

`ContextProfile.provenance : Json` is caller-owned evidence copied into the
context observation. It can record project revision, server version and profile
identity. Rosetta does not verify these values or infer external project freshness.
Replay matches the request key, context, kind and exact text via
`RequestSnapshot.matchesRequest`. `Bundle.find` validates the live line map and
returns the matching portable snapshot.
Both pending and already-enriched Manual parts resolve their compiled intent
using the current resolver. A checkout move or a prose edit that shifts authored
line starts does not alter `RequestSnapshot` request fields, so an existing
bundle can be replayed directly without re-running analysis.
`request.authoredLocations` then reports the current URI and lines. Workspace
definition targets and provenance retain their captured values (and fresh
analysis from a moved checkout can still record new workspace target URIs).
Callers remain responsible for dependency freshness.
Live analysis and Manual enrichment both reject distinct authored requests
with a shared key. Repeated inclusions of the same request are allowed.

Compiled Manuals store an `AuthoredSource` (the exact string components of the
Lean module name, a compact 64-bit `sourceContentHash`, and optional Lake
package identity `packageId?` captured from `Environment.getModulePackage?`
without embedding filesystem paths) and compact maps of UTF-16 line starts.
During elaboration, a physical source path must match the suffix for its named
Lean module. The supplied path or its resolved symlink target can provide that
match. This works for sibling Lake dependencies and non-Lake source layouts.
Angle-bracket placeholders, `untitled:` names, and non-file URIs beginning
with `scheme:/` use `authored:///<input>`. Single-letter prefixes such as
`C:/` and `z://` are reserved for drive paths.

`resolveModuleSourcesWith locate part` builds a pure `SourceResolver` in
`ExceptT String IO` using a caller-supplied `AuthoredSource → ExceptT String IO
System.FilePath` locator (for example backed by a Lake workspace or target
graph). It validates authored metadata, rejects conflicting compiled hashes or
metadata for a single module, requires each located path to be an absolute
regular file, canonicalizes it, and verifies each module's `sourceContentHash`
against the file on disk (normalizing CRLF to LF to match Lean's `FileMap`). A
custom locator remains responsible for any workspace or directory containment
policy beyond regular-file and content-hash verification.

`resolveModuleSources srcDirs part (packageSrcDirs? := none)` builds on
`resolveModuleSourcesWith` to enforce filesystem directory containment and
uniqueness. Supply the current absolute source directories, including the
directories of contributing modules. When `packageSrcDirs?` is supplied
(`Array (String × System.FilePath)`), modules recording `packageId?` resolve
strictly within the source directories registered for that package, while
modules without a package identity fall back to `srcDirs`. `resolveModuleSources`
canonicalizes the configured directories, finds one regular source file per
referenced module, checks that canonical files remain within their source
directories, and rejects missing, ambiguous, or stale modules and symlink
escapes. Repeated matches to the same canonical file count once.

`VersoRosetta.enrich` is pure and trusts its `SourceResolver`: it resolves
compiled authored modules through the supplied resolver, validates request
content and per-context distinct request order/membership (preserving
first-occurrence order across repeated placements), and attaches matching
snapshots for offline replay. A custom `file:` URI must decode to an absolute
local path. Encode whitespace and control characters with percent escapes. Lake's
artifact cache can reuse the compiled Manual across checkouts and
source-directory moves.

Custom Verso code-block and reference extensions can call
`VersoRosetta.pendingCodeRequest` (for code blocks) or
`VersoRosetta.pendingReferenceRequest config text stx` (for single-line inline
references; requires `stx`'s raw source to match `text` directly or the
unescaped quoted literal `"<text>"`, rejecting escaped literals whose source
positions cannot map to a single line start) to build a `PendingRequest` using
the same authored source hash, line-start encoding, and automatic key rules as
`lspCode` / `lspRef`, and convert it into a `Request` via
`PendingRequest.toRequest`.

### Editor projection primitive

`VersoRosetta.projectSnapshotToEditor request snapshot fallbackRef (sourceIndex? := none)`
projects a `RequestSnapshot` onto Lean's `MessageLog` and Verso's
`Verso.Hover.CustomHover` `InfoTree` at exact authored source spans:

- Checks `snapshot.matchesRequest request` first and silently returns if the
  snapshot does not match the current request (guarding against live-edit
  races).
- Sanitizes diagnostics (including `relatedInformation`) and hovers via
  `sanitizeSnapshot` before emitting them.
- Maps diagnostic start and end positions directly through `request.origins`
  (preferring Lean's projected `fullRange?` when present and falling back to
  `range`) so single-line, multiline, and newline-only spans resolve to exact
  authored offsets (falling back to `fallbackRef` only if a range cannot be
  mapped).
- Projects Markdown hovers directly and wraps plaintext hovers in a dynamic
  backtick fence; Verso's Lean LSP `textDocument/hover` handler serves them
  natively.
- When projecting multiple snapshots in the same buffer, construct
  `EditorSourceIndex.ofString (← getFileMap).source` once and pass it as
  `sourceIndex?` to avoid rescanning the file for line offsets or bare CR
  bytes.
- Because Lean's `FileMap` splits lines only on LF, any bare CR (`\r`)
  surviving in `FileMap.source` misaligns Lean's diagnostic and hover
  coordinates against LSP clients; `projectSnapshotToEditor` suppresses spans
  at or after the first surviving `\r`. Note an upstream Lean server limitation:
  in live `lean --server`, `Watchdog` and `FileWorker` each apply `crlfToLf`,
  reducing raw `\r\r\n` to `\n` before Rosetta receives `FileMap.source`. Use
  standard LF or CRLF line endings.

### Opt-in live editor mode

`Rosetta.analyzeWithDocument client profile requests ownedRef options focusKey?`
analyzes one context in a persistent caller-owned document slot (`IO.Ref (Option
OwnedDocument)`), opening the overlay once and updating it via
`OwnedDocument.change` across edits (falling back to close + reopen when a
server does not support document synchronization, and updating `ownedRef`
immediately so cancellations never leave a stale handle). Pass
`focusKey? := some key` to elaborate the full prefix while querying and
returning only the focused snapshot, and `AnalysisOptions.includeDefinitions := false`
to skip `textDocument/definition` RPCs when only diagnostics and hovers are needed.
Use `Client.matchesConfig` to check whether a `ClientConfig` matches a running
client after canonicalizing `root`.

`VersoRosetta` layers opt-in live editing on top of `analyzeWithDocument` and
`projectSnapshotToEditor`:

- Set `set_option rosetta.live true` (default `false`) and register a provider
  with `VersoRosetta.registerLiveProfile context mkProfile options` for static
  profiles (writing `context` once) or `VersoRosetta.registerLiveContext context config`
  for dynamic providers (stored in a non-persistent `EnvExtension`, never
  written to `.olean` files). Use `LiveContextConfig.ofProfile profile options`
  for static configs, or `{ resolve, options }` when dynamic inputs (such as
  `preamble` or `imports`) can change without re-running `registerLiveContext`
  so the `ContextProfile` and its optional cache partition key (`some key`, or
  `none` to disable memoization) are derived atomically from one read.
- Live analysis runs **only** when both `rosetta.live = true` and
  `Elab.inServer = true`; batch `lake build` never spawns a prover.
- **Session pool & caching**: one warm `Rosetta.Client` per registered context
  per Lean file-worker process. Persistent `OwnedDocument`s are reused via
  `didChange` when `profile.overlay` returns a stable document path (e.g.
  `LeanConfig.document? := some "_RosettaLive.lean"`), while preserving fresh
  overlay URIs for profiles that need them (such as Isabelle). Each live request
  queries only the focused placement with `includeDefinitions := false`, and
  caches exact `(providerKey, profile, focusKey, ordered prefix)` entries
  (bounded to 256 entries per context).
- **Lifecycle, cancellation & failure handling**: validates transport health
  (`Client.isAlive`) and canonical `ClientConfig` (`Client.matchesConfig`)
  before cache lookup; invalidates cached prefixes on re-registration or config
  changes; bridges `Core.Context.cancelTk?` via event-driven
  `IO.CancelToken.onSet` (zero polling/sleep overhead on cache hits); latches
  server startup failures once per context for the remainder of the document
  elaboration pass (warning once with the failing executable on the first block
  while continuing to record subsequent blocks in the prefix; re-registering,
  editing the registration or first block, or restarting the file triggers a
  fresh launch);
  evicts retired transports so subsequent requests restart cleanly; and
  propagates incomplete `CloseReport`s via `ClientError.cleanup` even under
  concurrent cancellation.
- **Prefix semantics**: each `lspCode`/`lspRef` block is analyzed against the
  document prefix ending at that block, so authors should finish each foreign
  command within one block.
- `lspCode` and `lspRef` call `VersoRosetta.projectLivePendingRequest`
  automatically (reusing the cached `EditorSourceIndex` for the current
  `FileMap.source`); custom Verso extensions can call
  `projectLivePendingRequest` or `projectLiveRequest` directly.
- Call `VersoRosetta.closeLiveSession context` (`BaseIO (Option CloseReport)`)
  or `VersoRosetta.closeLiveSessions` (`BaseIO (Array (String × CloseReport))`)
  to retire and shut down warm sessions explicitly with observable teardown
  reports. Sessions otherwise stay warm until the Lean file worker exits. See
  [`verso/examples/LiveLeanManual.lean`](../verso/examples/LiveLeanManual.lean)
  for a runnable example you can open directly in VS Code.

`VersoRosetta` strips host filesystem paths (`file:` URIs, multi-segment Unix
absolute paths, Windows drive paths, and Windows UNC paths) at the rendering
boundary across `codeHtml`, `referenceHtml`, `snapshotHtml`, `diagnosticsHtml`,
and Manual HTML/TeX output (`lspCode`, `lspRef`, and `lspContexts`), preserving
basenames, `:line[:col]` suffixes, and structured `DefinitionTarget` URIs for
`externalLink`. Markdown hovers are parsed with `MD4Lean` (dropping untrusted
link/image destinations) and sanitized across inline formatting, entity, and
code boundaries via `parseSanitizedMarkdown?`. `VersoRosetta.enrich` leaves
stored snapshots unchanged; callers that want sanitized data before writing or
inspecting bundles can call `sanitizeDiagnosticText`, `sanitizeSnapshot`,
`sanitizeSourceSnapshot`, `sanitizeContextObservation`, or `sanitizeBundle`
(which also sanitizes `bundle.excerpts`),
which also sanitize `diagnostic.relatedInformation` messages (preserving their
structured locations) and re-serialize Markdown hovers as sanitized CommonMark.
For path-sanitized `<basename>:<1-based line>` display strings from `file:` URIs
(ignoring non-`file:` schemes, UTF-8 percent-decoding `%XX` before splitting `/`
and `\` so Windows `%5C` and UNC paths work across platforms, and rejecting
empty, `.`, `..`, `:`-containing, and control-character basenames), use
`formatUriLocation?`, `formatDefinitionTarget?`, and
`formatSnapshotDefinitionLocation?` (which skips queries with non-empty
`localTargets` so synthetic scratch overlay paths are never surfaced).

For Manual syntax, write `lspCode (context := "rust")` on a code fence or
`` {lspRef (context := "rust")}[`step`] `` in prose. Both accept an optional
positional string key before the context. A reference body is one nonempty,
single-line inline code span or plain-text inline with exact authored text.
Use inline code for prover escapes.

Explicit keys encode `(context, key)`. Automatic keys store a compact hash
of the module, context, kind and exact text together with the zero-based
occurrence index among matching keyless snippets. Keyless requests require a
named Lean module; unnamed virtual buffers such as `_stdin` must supply an
explicit key. Their JSON shape keeps automatic keys disjoint from explicit keys.
Repeated inclusions share analysis and receive unique Verso IDs. Local
definition links select the first occurrence in traversal order across pages.

`VersoRosetta.enrich` and the generic renderers accept
`externalLink : DefinitionTarget → Option String` for a unique definition whose
local link cannot be resolved. Saved bundles remain renderer-neutral; `enrich`
resolves and attaches only the site URLs for that render pass. Supply URLs
trusted by your application. Local links always take precedence.
Markdown hovers are parsed with `MD4Lean` (CommonMark with strikethrough, raw
HTML disabled, and links/images rendered as plain text),
escaping all hover text. Ordinary code shows definition
footers for failed lookups and multiple targets. Explicit references also
report unresolved and unsupported lookups, and show a success footer when
there is no hover content.

Session close is bounded. The writer owns stdin exclusively and dropping it
signals EOF. `CloseReport.workers` records reader, writer, stderr and watchdog
completion sampled after cleanup; `workersStopped` is computed from those fields.
`CloseReport.complete` means the server leader was reaped, Rosetta's own IO
workers stopped, and no teardown errors occurred.
Close waits for the server leader to exit via `IO.Process.Child.tryWait`. If
the leader is still observed running when the grace period expires (or when the
write watchdog claims termination), forced termination invokes
`IO.Process.Child.kill` (signaling the `setsid` process group on POSIX; on
Windows Lean ignores `setsid` and terminates the child directly). Once Rosetta
observes leader exit via `tryWait`, it sends no signal and does not scan `/proc`
(a narrow OS-level race remains if the leader exits between `tryWait` and
`kill`). Termination errors appear in `CloseReport.errors`. A descendant that
outlives the leader (or leaves its process group) and keeps stdio pipes open
causes `CloseReport` to report incomplete worker cleanup (`reaped := true`,
`workersStopped := false`). A descendant that outlives a voluntarily exited
leader with redirected stdio does not hold Rosetta's pipes open, so
`CloseReport.complete` can be `true` while that descendant is still alive;
callers requiring strict descendant containment after voluntary leader exit
should supervise Rosetta under an OS supervisor (such as a Linux subreaper).
See the [uniform process teardown notes](MIGRATION.md#uniform-process-teardown).

## Prover profiles

Import `RosettaProverProfiles` and open `Rosetta.ProverProfiles`. For direct
requests on real project files, use `rustClientConfig`, `coqClientConfig`,
`clangdClientConfig`, `leanClientConfig`, or `isabelleClientConfig` to configure
a session. The `rustDiagnostics`, `coqDiagnostics`, `clangdDiagnostics`, and
`leanDiagnostics` functions take an admitted document plus an optional timeout
and cancellation token. Rocq and clangd wait for a push matching the admitted
document version, including an empty diagnostic set. Rocq then requests its
completion result. Lean calls `textDocument/waitForDiagnostics` for the admitted
document version so all `textDocument/publishDiagnostics` pushes and command
snapshots have finished, and records `$/lean/fileProgress` fatal-error status
when observed. Rust and Rocq each share one diagnostic deadline across readiness
and the subsequent request.

For composed analysis, use `rustProfile key config`, `coqProfile key config`,
`clangdProfile key config`, `leanProfile key config`, or `isabelleProfile key
config`. The Rust, Rocq and clangd configs extend `Config` with the path to a
project member. `LeanConfig` extends `Config` with optional `document?` (leave `none` to open a
fresh virtual scratch `.lean` overlay per analysis without writing to disk, or
pass a fixed path such as `some "_RosettaLive.lean"` so live sessions reuse one
warm Lean file worker via `didChange`) and optional
`preamble` (for example shared `import`/`open` lines; leaving `preamble` empty
allows `import` statements in the first authored block). `leanClientConfig`
forces `initializationOptions.hasWidgets := false` so standard LSP diagnostics
and hovers are preserved, and retains `$/lean/fileProgress`. `leanProfile`
rejects bare CR line endings (including `\r\r\n`) in both `preamble` and
authored sources, wraps references in `#check …`, and queries the final
identifier segment for simple dot-qualified names (including dot-notation field
projections). Configure clangd's compilation database with
`compileCommandsDir?` and control its index with `backgroundIndex`. The client
builder owns those CLI flags and sets `--offset-encoding=utf-16`. Rosetta
rejects non-UTF-16 encodings reported during initialization, including the
clangd extension. Use `preamble` to add generated text before the authored
blocks. Supported clangd language IDs are `c`, `cpp`, `objective-c`, and
`objective-cpp`. The profile wraps each reference in an indexed static function,
so it can contain ordinary expressions and multiple references can share an
authored `#line`. For simple C++ qualified names, Rosetta queries the final
identifier.

## Isabelle profile

Import `RosettaProverProfiles` and register the result of
`Rosetta.ProverProfiles.isabelleProfile key config` with `analyze` or
`analyzeWithClient`. `IsabelleConfig` takes the `executable` and project `root`
and defaults to `logic := "HOL"`, `imports := #["Main"]` and `noBuild := true`.
Set `sessionDirectories` for Isabelle's repeatable `-d` flag. Build the target
session before running with `noBuild := true`, or set `noBuild := false` to allow
Isabelle to build it at startup. For multi-context Isabelle documents (facts
and optional term references), use `IsabelleSessionConfig` (`validateContexts`,
`resolveExecutable`, `toProverConfig`, `toProfiles`) and
`analyzeIsabelleRequests requests cfg options workspaceRoot?` to validate all
inputs up front and run both contexts inside a single shared
`isabelle vscode_server` session.

Each context analysis sends its code and reference commands in a synthetic
`theory … imports … begin … end` overlay at a fresh URI below `root`. The
profile creates no theory file. Isabelle2025-2 keeps these models after
`didClose`, so repeated `analyzeWithClient` calls accumulate theories until
the server exits. Use bounded sessions for repeated analysis.

Supply body commands in `lspCode` and keep local declarations in scope for
later references. The profile accepts LF and CRLF and rejects bare CR before
opening the theory. A reference is passed
to `thm` by default, so a qualified fact name such as `HOL.if_True` works.
A context with `termReferences := true` passes references to
`term \<open>…\<close>`, for example `Suc`. These queries use the syntax and
scope of the composed theory. LSP definition links within the same overlay
project to their authored blocks, and imported definitions keep their LSP
locations.

The profile merges changes to each `PIDE/decoration` class for that URI. It
requires idle indicators and a unique semantic marker in the generated trailer
before returning a completed analysis. Isabelle can report proof errors in a
theory it has processed through the trailer. If the trailer cannot be checked
before `readinessTimeoutMs` and Isabelle has published diagnostics, the profile
returns those diagnostics with `completion.complete := false` and a failed
token outcome. With no diagnostics it reports a deadline. `completion.uri`
identifies the analyzed overlay. Isabelle2025-2 publishes some diagnostics
without a version or severity, which Rosetta leaves absent. Semantic color
spans come from the PIDE text classes, split on lines and validated in UTF-16.

The launcher enables PIDE extensions and sets caret perspective to zero for
headless analysis. On Linux, Poly/ML can run in a separate process group from
the JVM. `Client.close` is bounded and scopes forced teardown to the JVM's
group. Callers that need fault containment for escaped descendants can launch
within their own supervisor or cgroup. The opt-in Linux acceptance uses a
subreaper for this reason. [Run the Isabelle acceptance](../README.md#build-and-test).
