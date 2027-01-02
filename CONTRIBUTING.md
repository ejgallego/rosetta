# Contributing

The default development branch is `main`. The core has no Lake dependencies;
the separate `verso/` package owns Verso authoring and rendering. Keep language
and host-specific policy in consuming applications or profiles.

## Checks

On Linux with Python 3 and the pinned Lean installed:

```sh
lake build
lake test
(cd verso && lake build && lake test)
python3 tests/check_packages.py
```

The last command builds fresh Git consumers and checks dependency isolation.
It requires a complete Git checkout; use `git fetch --unshallow` first if the
repository was cloned with a depth limit. The Verso CI job fetches full history.
It uses temporary output and does not publish a repository. Real Rust and Rocq
probes are opt-in. The root README covers the core probes and the Verso README
covers live analysis and offline replay of a Manual. Blueprint-specific
rendering acceptance belongs to the consuming VBP project.

CI builds and tests both packages with their checked-in Lean v4.38.0-rc2
toolchain. The bridge pins the matching Verso release. The core job also builds
the real prover acceptance targets and exercises the runner with mock tools.
The Verso job compiles the real prover Manual example.
Linux is the validated process-cleanup platform. Do not claim Windows/macOS
support without checking process-group shutdown and descendant cleanup there.

There is no compatibility promise between revisions, including documented APIs
and serialized data. Update affected tests, examples and migration notes with
API changes. Preserve copyright and license notices.

## Design principles

- **Keep evidence and policy separate.** Rosetta owns communication, source
  projection and faithful transport of evidence. Provers own language semantics
  and incremental analysis. Consumers own presentation, review policy and trust
  decisions. Preserve the source and limits of each observation. Distinguish a
  failed or unsupported check from a successful check with no findings. An
  empty list of findings alone cannot establish completeness.
- **One owner per mutable resource.** `Client` owns the prover process,
  `DocumentSession` owns the warm overlay, live elaboration owns overlay writes,
  and interactive LSP handlers (`hover`, `semanticTokens`) are read-only
  consumers that degrade safely when current evidence is unavailable. Avoid
  introducing a second writer for an existing mutable resource.
- **Let each layer own its native state.** LSP servers own incremental buffer
  state (`didChange`), Lake owns package graphs, and Lean/Verso own command
  snapshots (`#doc`). Cache only to avoid redundant work over unchanged inputs
  (matching the active document chain rather than retaining historical undo
  branches that hide edits from the LSP server).
- **Distinguish text identity from analysis freshness.** A source fingerprint
  can tell a reviewer that the displayed text changed. Dependencies, prover
  options or workspace state can change the result even when the text stays
  identical. Reuse analysis across captures only when the inputs that affect
  the result are known to be unchanged.
- **Correctness before availability.** A missing hover (safe fallback) is
  acceptable; evidence from the wrong document, workspace, language, version,
  or prefix is not.
- **Strict boundaries for untrusted data, explicit contracts for trusted Lean
  code.** Harden wire framing/JSON, paths, and HTML/Markdown sanitization
  adversarially. Let Lean parse hover markup. Keep display shortening of
  paths in arbitrary prose separate from strict file access and URI handling.
  For in-process Lean callbacks (`profile`, `overlay`,
  `collectDiagnostics`), document and test cooperative cancellation and
  promptness rather than building thread-abandonment pools.
- **Prefer upstream lifecycle hooks over local inference.** When Rosetta would
  have to infer Lean or Verso lifecycle transitions indirectly, prefer a small
  upstream hook over heavy local reconciliation state.
- **Review complexity against real user workflows.** Before adding a new lock,
  background thread, or state pool, verify which real user workflow it unlocks,
  what failure modes it introduces, and whether a narrower contract delivers
  almost all the value.

## Pull request descriptions

Use a concise, imperative Lean-style `type: summary` for PR titles and commit
subjects, such as `feat: support workspace symbol lookup`. Keep the title about
the change and leave out author or tool prefixes.

Open with a short paragraph beginning "This PR" that explains the problem and
what callers or maintainers will see after the change. Write it so a reader can
understand it without following an issue link or opening the diff. A paragraph
is enough for many PRs.

When a PR changes several independent behaviors, use one paragraph per
behavior or one bullet per behavior. Keep implementation details, edge cases,
and regression evidence with the behavior they explain. For example, a fix
for lone carriage returns belongs with document edits.

Include design rationale, migration steps, or evidence when they help review.
End with any action callers need to take, and link to
[migration notes](doc/MIGRATION.md) for longer instructions. Leave file
inventories and local work notes out. CI records routine checks. Mention a
regression test, measurement, or manual check when its result matters to
review, and flag any validation gap that affects confidence. Revise the
description when review changes the scope or behavior so the final text can
serve as a squash commit message.

Example title and body for a scoped-document fix

```markdown
fix: validate borrowed document scopes

This PR makes `Client.withDocument` borrow an open LSP overlay only when its
language and text match. Previously it could borrow an overlay opened in a
different language and return success even if the document was edited or
closed during the callback. It now reports `ClientError.documentCleanup` if
the borrowed version becomes stale during the callback.

The mock-server tests cover an overlay edit during source highlighting and
verify that cleanup preserves the caller's edited overlay.

Callers constructing `OpenDocument` records directly must supply `languageId`.
```
