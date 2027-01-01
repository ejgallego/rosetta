# Rosetta project notes

This is the independent Rosetta repository. The root Lake package provides
`Rosetta` using only Lean/Std. The nested `verso/` package provides `VersoRosetta`
and depends on the root through `..`. Keep the core independent of Verso,
Blueprint, particular languages, and consuming UI frameworks.

Read CONTRIBUTING.md before implementation. Use `lake build`, `lake test`, and
`(cd verso && lake build && lake test)` for changes affecting both libraries.
`python3 tests/check_packages.py` validates fresh Git consumers and package
isolation. Run long Lean/Lake commands at low priority when practical.

Pin external dependencies. Both packages and their CI jobs use the checked-in
Lean v4.38.0-rc2 toolchain. The Verso dependency uses the matching v4.38.0-rc2 release.
There is no compatibility promise. Update affected callers, tests and
doc/MIGRATION.md coherently. Do not add legacy adapters solely to preserve an
obsolete API. Keep one source of truth and avoid new inductives unless needed.
Use the human author's name in authorship headers.

Follow the design principles in CONTRIBUTING.md: keep one owner per mutable
resource (live elaboration owns overlay writes; interactive hover/semantic-token
handlers are read-only consumers that degrade safely), let LSP servers own
incremental buffer state via `didChange` rather than caching historical undo
branches, keep strict adversarial hardening at external/wire/HTML boundaries
while relying on explicit cooperative contracts for trusted in-process Lean
callbacks, and weigh every new lock, thread, or state pool against real user
workflows with the built-in provers.

Do not push, publish releases, or edit other repositories unless authorized by
the user. Do not infer authorization from historical VBP coordination notes.
