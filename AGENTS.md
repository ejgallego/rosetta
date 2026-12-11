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
Lean v4.37.0-rc2 toolchain. The Verso dependency uses the matching release.
There is no compatibility promise. Update affected callers, tests and
doc/MIGRATION.md coherently. Do not add legacy adapters solely to preserve an
obsolete API. Keep one source of truth and avoid new inductives unless needed.
Use the human author's name in authorship headers.

Do not push, publish releases, or edit other repositories unless authorized by
the user. Do not infer authorization from historical VBP coordination notes.
