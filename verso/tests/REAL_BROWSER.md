# Real Manual browser acceptance

Generate a fresh output directory with `verso/tests/check_real_workflow.py` as
shown in the [VersoRosetta README](../README.md#real-rust-and-rocq-acceptance).
Set `OUTPUT` to that directory.
The workflow runs the pinned Rust and Rocq servers, saves their analysis and
renders both HTML modes. It removes the temporary prover projects before replay
and checks the live and offline trees byte for byte.

From the repository root, run the static checks on both renders:

```sh
for phase in live replay; do
  python3 verso/tests/check_real_rendering.py "$OUTPUT/$phase" \
    --contexts rust rocq --languages rust coq
done
```

The static checks compare Unicode source text and hover content with the saved
analysis, verify unique IDs and check definition links against the first authored
occurrence in the same context. They use DOM order in the single-page render
and the fixture's inclusion and chapter paths in the multi-page render. Each
logical request is expected twice by default.

To exercise the generated sites in Chromium, install the pinned Python packages
and their Chromium release into an isolated environment:

```sh
browser_env=$(mktemp -d "${TMPDIR:-/tmp}/rosetta-browser.XXXXXX")
python3 -m venv "$browser_env"
"$browser_env/bin/python" -m pip install -r verso/tests/browser-requirements.txt
"$browser_env/bin/python" -m playwright install chromium

for phase in live replay; do
  "$browser_env/bin/python" verso/tests/check_real_browser.py "$OUTPUT/$phase" \
    --contexts rust rocq --languages rust coq \
    --evidence "$OUTPUT/browser-$phase.json"
done
```

The browser checker serves the selected output over loopback HTTP. It compares
every Rosetta code panel and reference in the DOM with the saved text. For each
reference it opens the visible tooltip by hovering, checks its text against the
recorded server response and clicks the link. The destination must be the
fragment target and its source must be visible in the viewport. Browser errors,
off-origin requests, failed requests and HTTP errors fail the check. The
evidence records the installed package and Chromium versions, SHA-256 digests
of the bundle and both render trees, and the tooltip text and clicked
destination for each reference.
Pass `--screenshots DIR` to save images of the clicked definitions.

These checks are opt-in. The workflow's `toolchain.json`, recorder traces and
`replay-check.json` capture the server and replay evidence alongside the browser
reports.
