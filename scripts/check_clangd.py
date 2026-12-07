"""Run opt-in clangd acceptance and compile the actual Rosetta overlays."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from check_real_provers import _run_probe, _supervisor


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clangd", default="clangd-18")
    parser.add_argument("--clang", default="clang-18")
    parser.add_argument("--clangxx", default="clang++-18")
    args = parser.parse_args()
    executables = {}
    for name, requested in vars(args).items():
        executable = shutil.which(requested)
        if executable is None:
            parser.error(f"{requested} is unavailable. Supply --{name}.")
        # Keep the driver name. clang++ can be a symlink to clang.
        executables[name] = str(Path(executable).absolute())

    repo = Path(__file__).resolve().parents[1]
    subprocess.run(["lake", "build", "rosetta-real-provers"], cwd=repo, check=True)
    with (tempfile.TemporaryDirectory(prefix="rosetta-clangd-") as directory,
          _supervisor() as check_interrupted):
        root = Path(directory).resolve()
        project = root / "project"
        shutil.copytree(repo / "tests/real_provers/clangd", project)
        batches = ("references", "code-only")
        database = root / "compile-db"
        database.mkdir()
        flags = ["-DROSETTA_STEP=1", "-Wall", "-Wextra", "-Werror"]
        # clangd parses a separate C preamble. Apply the extra lint flags to complete overlays.
        syntax_flags = [*flags, "-Wpedantic", "-Wreserved-identifier", "-Wunused-macros"]
        stdout, stderr = root / "probe.stdout", root / "probe.stderr"

        def run(command, timeout):
            status = _run_probe(command, repo, os.environ, stdout, stderr, check_interrupted, timeout=timeout)
            print(stdout.read_text(errors="replace"), end="", flush=True)
            if status:
                raise RuntimeError(f"{command[0]} failed ({status}): {stderr.read_text(errors='replace')}")

        run([executables["clangd"], "--version"], timeout=10)
        for dialect in ("c++17", "c++20"):
            cases = [
                ("probe.c", executables["clang"], "-std=c11"),
                ("probe.cpp", executables["clangxx"], f"-std={dialect}"),
            ]
            (database / "compile_commands.json").write_text(json.dumps([
                {"directory": str(project), "file": str(project / file),
                 "arguments": [compiler, standard, *flags, "-c", str(project / file)]}
                for file, compiler, standard in cases
            ]), encoding="utf-8")
            overlays = root / dialect
            for batch in batches:
                (overlays / batch).mkdir(parents=True)
            run([str(repo / ".lake/build/bin/rosetta-real-provers"), "clangd",
                 executables["clangd"], str(project), str(overlays)], timeout=120)
            for batch in batches:
                for file, compiler, standard in cases:
                    run([compiler, standard, *syntax_flags, "-fsyntax-only", str(overlays / batch / file)], timeout=30)
                    print(f"{batch}/{file}: generated overlay compiled with {standard} and strict warnings", flush=True)


if __name__ == "__main__":
    main()
