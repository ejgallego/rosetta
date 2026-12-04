#!/usr/bin/env python3
"""Check the real Isabelle2025-2 profile, shutdown bounds, and offline Manual replay."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[2]
VERSO = REPO / "verso"
sys.dont_write_bytecode = True
sys.path.insert(0, str(REPO / "scripts"))
from check_real_provers import _reap_descendants, _run_probe, _supervisor

LAUNCHER = """#!/bin/sh
set -eu
printf '%s\\n' "$$" > "$ROSETTA_ISABELLE_ROOT/server.pid"
exec "$ROSETTA_ISABELLE" env \\
  ISABELLE_HOME_USER="$ROSETTA_ISABELLE_ROOT/user" \\
  ISABELLE_HEAPS="$ROSETTA_ISABELLE_ROOT/user/heaps" \\
  ISABELLE_BROWSER_INFO="$ROSETTA_ISABELLE_ROOT/user/browser_info" \\
  "$ROSETTA_ISABELLE" "$@"
"""


def tree(directory):
    return {path.relative_to(directory): path.read_bytes()
            for path in directory.rglob("*") if path.is_file()}


def fault(exe, mode, wrapper, root, env, output, check_interrupted):
    check_interrupted()
    with (output / f"{mode}.stdout").open("w") as out, (output / f"{mode}.stderr").open("w") as err:
        try:
            subprocess.run([exe, mode, wrapper, root], cwd=VERSO, env=env, stdout=out, stderr=err,
                           check=True, timeout=100, start_new_session=True)
        finally:
            # Even when Rosetta reaps its group, the prover may own a different
            # process group. The Linux subreaper owns and cleans those survivors.
            forced = _reap_descendants()
    check_interrupted()
    return dict(json.loads((output / f"{mode}.stdout").read_text()), supervisorForced=forced)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isabelle", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    isabelle = args.isabelle.resolve(strict=True)
    release = subprocess.check_output([isabelle, "version"], text=True, timeout=10).strip()
    identifier = subprocess.check_output([isabelle, "version", "-i"], text=True, timeout=10).strip()
    if (release, identifier) != ("Isabelle2025-2", "89701cf1768e"):
        raise RuntimeError(f"Expected pinned Isabelle2025-2 (89701cf1768e), got {release} ({identifier})")
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise RuntimeError(f"Output must be empty: {output}")
    subprocess.run(["nice", "-n", "10", "lake", "build", "isabelle-verso-workflow"],
                   cwd=VERSO, check=True)
    exe = VERSO / ".lake/build/bin/isabelle-verso-workflow"
    live, replay = output / "live", output / "replay"
    with _supervisor() as check_interrupted:
        with tempfile.TemporaryDirectory(prefix="rosetta-isabelle-") as directory:
            root = Path(directory) / "root+dir"
            (root / "user").mkdir(parents=True)
            wrapper = root / "isabelle"
            wrapper.write_text(LAUNCHER)
            wrapper.chmod(0o700)
            env = dict(os.environ, ROSETTA_ISABELLE=str(isabelle), ROSETTA_ISABELLE_ROOT=str(root))
            status = _run_probe([exe, "analyze", wrapper, root, live], VERSO, env,
                                output / "live.stdout", output / "live.stderr",
                                check_interrupted, timeout=160)
            if status:
                raise RuntimeError(f"Isabelle live workflow failed; see {output / 'live.stderr'}")
            observations = dict(item for line in (output / "live.stdout").read_text().splitlines()
                                if line.startswith("{") for item in json.loads(line).items())
            faults = [fault(exe, mode, wrapper, root, env, output, check_interrupted)
                      for mode in ("hung", "abrupt")]
        with tempfile.TemporaryDirectory(prefix="rosetta-isabelle-offline-") as empty_path:
            status = _run_probe([exe, "replay", live / "analysis.json", replay], VERSO,
                                dict(os.environ, PATH=empty_path), output / "replay.stdout",
                                output / "replay.stderr", check_interrupted, timeout=80)
            if status:
                raise RuntimeError(f"Isabelle offline replay failed; see {output / 'replay.stderr'}")

    for mode in ("html-single", "html-multi"):
        files = tree(live / mode)
        if Path("index.html") not in files or files != tree(replay / mode):
            raise RuntimeError(f"{mode} differed between live and replay")
        html = b"".join(contents for path, contents in files.items() if path.suffix == ".html")
        if b'class="lsp-keyword"' not in html or b'class="lsp-comment"' not in html:
            raise RuntimeError(f"{mode} did not render source coloring")
        if not any(b"free variable" in contents and b"HOL.if_True" in contents
                   for path, contents in files.items() if path.name == "-verso-docs.json"):
            raise RuntimeError(f"{mode} did not render the saved hover evidence")
    (output / "acceptance.json").write_text(json.dumps({
        "isabelle": release, "identifier": identifier, "byteIdenticalManualReplay": True,
        "offlineWithEmptyPath": True, "observations": observations, "faults": faults,
    }, indent=2) + "\n")
    print(f"Isabelle profile and byte-identical offline Manual replay passed: {output}")


if __name__ == "__main__":
    main()
