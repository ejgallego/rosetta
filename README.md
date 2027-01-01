# Rosetta

Rosetta analyzes foreign-language code and named references through LSP. Its
core provides owned server sessions, versioned document handles, source
projection, typed failures, and portable analysis snapshots. It imports only
Lean and Std and has **no Lake package dependencies**.

Rosetta is developed independently at
[ejgallego/rosetta](https://github.com/ejgallego/rosetta).
The API is experimental; pin a commit when consuming it. No compatibility is
promised between revisions.

| Directory | Lake package | Lean library | Direct package dependencies |
| --- | --- | --- | --- |
| `.` | `rosetta` | `Rosetta` | None |
| `verso/` | `verso-rosetta` | `VersoRosetta` | `rosetta`, `verso` |

The bridge references the core through `..`, so both packages share one source
checkout. Core-only consumers do not fetch Verso. Neither package depends on
Blueprint. Both packages use Lean v4.38.0-rc2. The bridge pins the matching
Verso v4.38.0-rc2 release.

## Build and test

From this directory:

```sh
lake build
lake test
```

`lake test` runs the deterministic protocol, source-mapping, deadline,
cancellation, and cleanup tests. Tests need Python 3 for the stdio mock peer;
the library needs only Lean and Std. Opt-in acceptance against rust-analyzer and coq-lsp
uses pinned executable checksums and fixture revisions in
[`tests/real_provers/pins.json`](tests/real_provers/pins.json). It copies fixtures
to temporary projects and tests the public analysis API with repeated requests,
Unicode source, hover, definitions, semantic coloring, and valid and invalid
overlays. It checks cancellation and reuse on the same connection, then verifies
process cleanup.

Run the probe with Rust 1.89.0 and coq-lsp 0.2.4 with Rocq 9.1.0 on Linux x86-64.

```sh
python3 scripts/check_real_provers.py \
  --rust-analyzer "$(rustup which rust-analyzer)" \
  --rustc "$(rustup which rustc)" --cargo "$(rustup which cargo)" \
  --coq-lsp "$HOME/.opam/rocq-v9.1/bin/coq-lsp" \
  --rocq "$HOME/.opam/rocq-v9.1/bin/rocq" \
  --output /tmp/rosetta-real-provers-evidence
```

Pass the executable paths reported by `rustup which`. The runner checks
exact `--version` output and SHA-256 before launching a server. These hashes
identify the binaries from the tested installation. The pinned Rocq runtime
and standard library must accompany coq-lsp.
The runner copies the files listed in the fixture manifest into temporary
projects. Its evidence includes tool identity, analysis bundles, cleanup
reports, and a transport trace with request and cancellation IDs.
If a probe times out or the runner receives `SIGINT` or `SIGTERM`, the Linux
runner terminates the probe and reaps its remaining descendants before removing
the temporary projects. The output directory retains any evidence written by
that point.

The optional `RosettaProverProfiles` library supplies Rust, Rocq, clangd, and
Isabelle profiles. Each builder takes a context key followed by its config,
for example `rustProfile key { client, document }` or
`coqProfile key { client, document }`. These profiles use an existing project
member and accept a readiness timeout and caller-owned provenance.

- The Rust profile enables native diagnostics and disables check-on-save, build
  scripts, and proc macros. It records the process-wide status that satisfied
  its quiescence check and pulls diagnostics for the admitted overlay. A
  qualified reference such as `arithmetic::step` selects `step`. A caller can
  set `ContextProfile.referenceQueryOffset` to choose the position in a more
  complex expression.
- The Rocq profile enables final diagnostic publications and disables eager
  intermediate ones. It waits for diagnostics for the admitted document
  version, including an empty set, then calls `coq/getDocument` for the
  terminal result. This preserves both successful completion and failure when
  Rocq reaches its error limit.

For direct requests on project files, use `rustClientConfig`,
`coqClientConfig` or `clangdClientConfig` with `Client.withSession`, then
call the corresponding diagnostic function on an admitted `Document`.

### C and C++ with clangd

Use `clangdProfile key config` with a real C-family project member. Set
`languageId := "c"` for C source. The default is `"cpp"`. Set
`compileCommandsDir?` for a compilation database outside clangd's normal
search path. Relative database paths resolve under the project root.
`backgroundIndex` defaults to false. The profile uses UTF-16 offsets and
waits for versioned push diagnostics. Each reference is an ordinary expression
inside a generated function named by its index in the overlay. Qualified C++ references
such as `::arithmetic::step` query the final identifier.

The opt-in check uses clangd's default diagnostics on C11, C++17 and C++20
fixtures. It compiles the generated overlays with strict warnings treated as
errors, including code-only batches and repeated references at the same
authored `#line`.

```sh
nice -n 10 python3 scripts/check_clangd.py
```

### Isabelle

Use `isabelleProfile key config` for Isabelle2025-2.
Supply an Isabelle executable and project directory in `IsabelleConfig`.
With the defaults it loads the built `HOL` session and imports `Main`. Write
theory commands in `lspCode` using LF or CRLF and omit the outer
`theory … begin … end`. For Pure theories, set `logic := "Pure"` and
`imports := #["Pure"]`.
Write a fact as an `lspRef` role body, for example
`` {lspRef (context := "isabelle")}[`HOL.if_True`] ``, for a `thm` query. Set
`termReferences := true` for term expressions such as `Suc`. The profile
generates a fresh theory overlay and uses Isabelle's semantic decorations,
hover, definitions and diagnostics to produce a replayable `Bundle`.

The opt-in [Linux acceptance harness](verso/tests/IsabelleWorkflow.lean)
runs the live profile and replays its saved bundle
through `VersoRosetta.enrich` and Manual HTML rendering with an empty `PATH`.

```sh
python3 verso/tests/check_isabelle_workflow.py \
  --isabelle "$HOME/research/holistcic/.tools/Isabelle2025-2/bin/isabelle" \
  --output /tmp/rosetta-isabelle-evidence
```

On Linux the Isabelle JVM can launch Poly/ML in a separate process group.
Forced Rosetta teardown is scoped to the server's group. The acceptance runner
uses a subreaper to collect descendants after hung and abrupt shutdown tests.
See the [Isabelle profile API](doc/API.md#isabelle-profile).

Consumers can share `verify_tools`, `copy_fixtures`, and the
`tool_environment(evidence)` context manager from the Python runner. Keep the
context manager open through all sessions so they can resolve the verified
executables and use the explicit `RUSTC` path.

The client uses stdio transport and UTF-16 LSP positions, and relies uniformly on
Lean's `IO.Process.Child` (`tryWait` and `kill`) for bounded teardown without
OS-specific `/proc` scanning. Server commands and project configuration are
caller-owned. See the [process teardown contract](doc/MIGRATION.md#uniform-process-teardown).

## Use Rosetta

A Lean Lake configuration can pin the standalone repository:

```lean
require rosetta from git "https://github.com/ejgallego/rosetta" @ "<commit>"
```

Use an exact commit compatible with your Lean version, then run `lake update
rosetta`. For local development, replace the Git dependency with
`require rosetta from "/path/to/rosetta"`.

Use `import Rosetta`. A generator that already owns an initialized language
server can call `Rosetta.analyzeWithClient client profile requests` for repeated
analyses in that session. To let Rosetta start and close a server for each used
context, call `Rosetta.analyze`. With default analysis options its type is
`Rosetta.analyze : Array ContextProfile → Array Request → EIO ClientError Bundle`.
Use `Bundle.toJsonString` and `Bundle.parseJson` to validate analysis evidence
when encoding or decoding it for replay. Keep this evidence private because it
can contain source code, absolute paths and prover output. A saved bundle can replay after a checkout
move or a prose edit that shifts authored code. Keep the request key, context,
kind and text unchanged. Replay uses the current authored locations.
For a named symbol, `snapshotSymbol client "rust" "compress" (container? := some "EdwardsPoint")`
returns the location from the workspace index and a `SourceSnapshot` of the text
it selects. Use `client.lookupSymbols name container?` to handle zero or
multiple exact matches. Some servers index just the name. To follow a reference
at a known position, use `document.definitions position`. Use `document.hover position`
for hover text. Semantic tokens add coloring when supported.
Use `snapshotRange`, `snapshotDocument`, or `snapshotLocation` to capture text,
tokens, diagnostics, and bounded hover and definition queries from an admitted
document or workspace location.
Each returns portable evidence that can be saved as JSON and rendered offline
with `VersoRosetta.snapshotHtml`.
The caller configures the server and waits for indexing as needed.
Use `ClientConfig.retainedNotificationMethods` and `Client.latestNotification`
when a loading-state update must survive eviction from the notification journal.

See the [API guide](doc/API.md) for sessions, handles, error constructors, and
conversion to an application's `IO` boundary.

For Verso authoring and rendering, use the separate
[VersoRosetta package](verso/README.md). It includes a runnable
[analysis and offline replay example](verso/README.md#a-complete-runnable-workflow).

For toolchain upgrades and earlier snapshots, see the
[migration notes](doc/MIGRATION.md). For local and CI checks, see the
[contribution guide](CONTRIBUTING.md).

The package is licensed under [Apache 2.0](LICENSE).
