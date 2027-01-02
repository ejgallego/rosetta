# VersoRosetta

VersoRosetta is the Verso authoring/rendering bridge for [Rosetta](../README.md).
This is a separate Lake package so the core can remain dependency-free.
Its direct dependencies are the sibling core package and Verso. The lockfile
pins the dependency stack for Lean and Verso v4.38.0-rc2. It does not depend on
Blueprint.

From this directory:

```sh
lake build
lake test
```

The tests compile foreign code/reference authoring and run the workflow CLI
against the repository's deterministic Python mock. They compare the live and
saved-bundle HTML output byte for byte with `PATH` pointing to an empty directory
during replay. They also check source origins, repeated IDs, definition links to
the first code panel in both output modes, Unicode text and escaped hover content.
The tests and mock example require Python 3.

## Live editor mode (VS Code)

To try live diagnostics, hovers, and semantic highlighting inside a Verso manual right away, open the
`verso/` package and [LiveLeanManual.lean](examples/LiveLeanManual.lean) in VS Code:

```sh
code verso verso/examples/LiveLeanManual.lean
```

Hover `Nat`, `n`, `step`, `rfl`, or `myBox.val` (served on demand via
`textDocument/hover`, including Lean top-level constants and tokenless provers
such as `coq-lsp`, while `{lspRef}` remains eagerly queried and
`LiveAnalysisOptions` keeps code-block elaboration free of speculative hover
RPCs), or edit a definition to introduce a type error and undo it (`Ctrl+Z` on
an edited block re-syncs the warm prover via `didChange` so hovers recover
immediately; deleting a trailing code block safely falls back on hover until the
next code edit). Live mode requires both
`set_option rosetta.live true` and `Elab.inServer = true` (batch `lake build`
never spawns a prover). Complete each foreign command within a single `lspCode`
block.

For an external source directive, call `projectLiveSourceExcerpt` with its
request and syntax. The preview shows the last capture. Re-elaborate the
directive after editing the external file. A missing import can prevent the
prover from checking the selected lines, so the preview can report incomplete
analysis even when those lines have no diagnostics.

## A complete runnable workflow

From this directory, run:

```sh
lake exe rosetta-workflow analyze ../tests/lsp/mock_server.py _out/workflow
lake exe rosetta-workflow replay _out/workflow/analysis.json _out/replayed
```

The first command collects the authored requests, configures a temporary mock
project, runs analysis, and saves `analysis.json` alongside `html-single/` and
`html-multi/`. The second command reads that bundle and renders the same compiled
document without starting a server. Serve either HTML directory over HTTP to
inspect its hover popups.

Keep `analysis.json` private. It contains original prover output and may include
local paths and source code. Review the rendered pages and hover data before
publishing an HTML directory.

[RosettaWorkflow.lean](examples/RosettaWorkflow.lean) contains the authoring,
profile and generation stages. [WorkflowMain.lean](examples/WorkflowMain.lean)
handles the command line. Repeated inclusions share analysis while receiving
separate HTML IDs. The example waits for the mock's pull-diagnostic response.
For a real prover, use `RosettaProverProfiles` or supply a `ContextProfile`
with its executable, overlay action, reference wrapper and diagnostic readiness
policy. Use `AnalysisOverlay.static` for a fixed project member.

Bundles match the request key, context, kind and exact code or reference text.
Replay uses the current authored origins, so moving a checkout or shifting code
by editing its surrounding prose can reuse the saved bundle. Pass the current
source resolver when collecting and enriching. The optional `AnalysisOptions`
controls query budgets, request deadlines and cancellation.
`analyzeWithClient` reuses a caller-owned initialized server for one profile.

For standalone workspace source, capture a `Rosetta.SourceSnapshot` with
`snapshotRange`, `snapshotDocument`, `snapshotLocation`, or `snapshotSymbol`. Use
`VersoRosetta.snapshotHtml` in the Verso highlighting monad to render tokens,
hovers and diagnostics from the saved evidence. The panel displays diagnostic
line numbers from the original workspace file and uses the same CSS and hover
assets as Manual replay.

For C-family code blocks, build a `clangdProfile key config` for the
translation unit. Include the declarations or headers needed by the code
and references in the configured preamble or the authored blocks. The same
bundle collection and replay workflow applies. See the [clangd acceptance
command](../README.md#c-and-c-with-clangd).

## Real Rust and Rocq acceptance

[RealProverWorkflow.lean](tests/RealProverWorkflow.lean) uses the optional
`RosettaProverProfiles` library for rust-analyzer and coq-lsp. A code block and
an explicit reference for each prover occur on two pages. Acceptance requires
hover and definition results for the references, Rust semantic tokens, and no
error diagnostics. It checks Rust process quiescence and the admitted version
for native pull diagnostics, plus Rocq final diagnostics and completion
`Yes` for the admitted version. The pinned coq-lsp reports semantic tokens
as unsupported, and the Rocq source still renders.

From the repository root on Linux, provide the tools from the
[acceptance pins](../tests/real_provers/pins.json) and a fresh output directory.

```sh
python3 verso/tests/check_real_workflow.py \
  --rust-analyzer "$(rustup which rust-analyzer)" \
  --rustc "$(rustup which rustc)" --cargo "$(rustup which cargo)" \
  --coq-lsp /path/to/rocq-switch/bin/coq-lsp \
  --rocq /path/to/rocq-switch/bin/rocq \
  --output _out/real-workflow
```

The runner verifies versions and hashes, copies the pinned fixtures into
temporary projects, and configures the verified tools. It saves the tool
identities, live bundle, LSP frame metadata and stage logs. It removes the
projects and replays with an empty `PATH` directory. The bundle and complete
`html-single/` and `html-multi/` trees must match byte for byte. The runner
shares Linux process supervision with the
[core acceptance](../README.md#build-and-test), which also tests cancellation
and reuse on the same connection. The real runs are opt-in.

To check the generated pages in Chromium, hover each reference and follow its
definition in both the live and replayed Manuals using the
[browser acceptance instructions](tests/REAL_BROWSER.md).

For configured projects, run the executable directly from the `verso/` directory.

```sh
lake exe real-verso-workflow analyze /path/to/rust-analyzer /path/to/coq-lsp \
  /path/to/rust-project /path/to/rocq-project _out/live
lake exe real-verso-workflow replay _out/live/analysis.json _out/replayed
```

The harness expects `src/lib.rs` and `Probe.v` to be project members. The
test harnesses share bundle IO and rendering in
[WorkflowSupport.lean](tests/WorkflowSupport.lean).

To pin the bridge from a Lean Lake configuration:

```lean
require «verso-rosetta» from git "https://github.com/ejgallego/rosetta" @ "<commit>" / "verso"
```

Set your consumer's `lean-toolchain` to `leanprover/lean4:v4.38.0-rc2` and use
the same commit for the core and bridge. The bridge resolves the core from its
parent directory within the Git checkout. For local development use
`require «verso-rosetta» from "/path/to/rosetta/verso"`.

`import VersoRosetta` registers the experimental `lspCode` block and `lspRef`
role for Manual documents. All `Rosetta`, `RosettaProverProfiles`, and
`VersoRosetta` library modules use Lean 4's `module` system; in a `module` book
or extension:

```lean
module
public import VersoRosetta -- plain `import VersoRosetta` suffices for books without public expanders
meta import RosettaProverProfiles -- only needed when calling prover profiles in `run_cmd`
```

Pass a context and optionally an explicit key:

~~~text
```lspCode (context := "rust")
fn step(x: i32) -> i32 { x + 1 }
```

See {lspRef (context := "rust")}[`step`].
See {lspRef "step-reference" (context := "rust")}[step].
~~~

A reference body takes one nonempty, single-line code or plain-text inline.
Inline code keeps literal quotes and prover escapes such as `\<forall>`.
Automatic keys hash the Lean module, context, kind and exact text and append the
occurrence index among matching keyless snippets. Moving a checkout or editing
surrounding prose preserves them. Use explicit keys for identities that should
survive edits to their snippets.

Resolve the authored Lean modules using the current
absolute Lake source directories, then use the same resolver for collection and
enrichment.

```lean
let dir ← IO.FS.realPath "examples"
let resolveSource ← IO.ofExcept (← (VersoRosetta.resolveModuleSources #[dir] part).run)
let requests ← IO.ofExcept (VersoRosetta.collect resolveSource part)
-- After Rosetta.analyze has produced a bundle:
let enriched ← IO.ofExcept (VersoRosetta.enrich resolveSource bundle part)
```

Compiled intent stores `AuthoredSource` (Lean module names paired with a 64-bit
`sourceContentHash`) and compact line maps. Lake can reuse these modules across
checkouts and `srcDir` changes with `LAKE_ARTIFACT_CACHE=true`. A resolver can
handle documents from several source directories. Each referenced module must
have a unique source within those directories, and `resolveModuleSources`
verifies that each module's file on disk still matches its compiled content
hash. Synthetic buffers use a non-file URI. Custom Verso code-block extensions
can reuse `VersoRosetta.pendingCodeRequest` to construct compiled requests.

Repeated inclusions share snapshots and receive distinct Verso IDs. Definition
links use Verso's page registry and select the first rendered occurrence,
including in multi-page output. Pass `externalLink` to `VersoRosetta.enrich` or
the generic renderers to map a unique definition target to an application URL
when no local target resolves.

The bridge uses Lean’s CommonMark parser for hovers. It shows HTML as literal
text and keeps only Markdown link and image labels. It shortens common paths
in messages for readability.
A paragraph with shortened paths may lose inline formatting. Local on-demand
hovers retain paths so you can find files on your machine.

Use the original bundle for rich HTML. `sanitizeBundle` makes a display copy
with plaintext hovers and leaves source text and structured locations intact.
See [hover display and file locations](../doc/API.md#hover-display-and-file-locations).

The workflow examples validate bundle JSON with `Rosetta.Bundle.toJsonString`
and `Rosetta.Bundle.parseJson`. Saved bundles use revision 3 and omit authored
file origins. Regenerate older bundles. Replay matches the request key, context,
kind and exact text and uses the current authored URI and lines. Profiles may
record caller-owned provenance for review. Callers remain responsible for
external project freshness.

Run the checkout and `srcDir` artifact-cache regressions from a clean commit with
`python3 verso/tests/check_artifact_relocation.py`.

See the shared [API guide](../doc/API.md). Both packages are covered by the
repository's [Apache 2.0 license](../LICENSE).
