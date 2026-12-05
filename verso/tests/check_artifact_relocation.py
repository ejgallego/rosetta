"""Verify that cached Manual modules resolve authored origins in a fresh checkout."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def run(command, cwd, env=None):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        tail = "\n".join(result.stdout.splitlines()[-60:])
        raise RuntimeError(f"{command} failed in {cwd}:\n{tail}")
    return result.stdout


def main():
    repo = Path(__file__).resolve().parents[2]
    revision = run(["git", "rev-parse", "HEAD"], repo).strip()
    run(["git", "diff", "--exit-code", "HEAD"], repo)
    with tempfile.TemporaryDirectory(prefix="rosetta-artifact-relocation-") as directory:
        root = Path(directory).resolve()
        first, second = root / "checkout-a", root / "checkout-b"
        for checkout in (first, second):
            run(["git", "clone", "--quiet", "--no-hardlinks", "--no-checkout", str(repo), str(checkout)], root)
            run(["git", "checkout", "--quiet", "--detach", revision], checkout)
        env = dict(os.environ, LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true",
                   LAKE_CACHE_DIR=str(root / "lake-cache"))
        build = ["nice", "-n", "10", "lake", "-v", "build", "VersoRosettaTests"]
        library = Path(".lake/build/lib/lean")
        names = ("VersoRosettaTests.olean", "RosettaWorkflow.olean")
        run(build, first / "verso", env)
        artifacts = {name: (first / "verso" / library / name).read_bytes() for name in names}
        for name, contents in artifacts.items():
            if os.fsencode(first) in contents:
                raise RuntimeError(f"{name} embeds the original checkout path")
        shutil.rmtree(first)

        log = run(build, second / "verso", env)
        for name, contents in artifacts.items():
            if not any("restored artifact from cache to:" in line and line.rstrip().endswith("/" + name)
                       for line in log.splitlines()):
                raise RuntimeError(f"Lake did not report restoring {name} in the second checkout")
            if (second / "verso" / library / name).read_bytes() != contents:
                raise RuntimeError(f"{name} differs from the original cached artifact")
        exe = second / "verso/.lake/build/bin/VersoRosettaTests"
        result = run([str(exe), "check-origins"], second / "verso", env)
        if (second / "verso").as_uri() not in result:
            raise RuntimeError("the restored Manual did not report the second checkout")
        outside = root / "Outside.lean"
        outside.write_text("""import VersoRosetta
open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) outside "Outside the workspace" :=
:::::::
{lspRef "ref" "x" (context := "demo")}[]
:::::::
""", encoding="utf-8")
        rejected = subprocess.run(["lake", "env", "lean", str(outside)], cwd=second / "verso",
                                  env=env, text=True, capture_output=True)
        if rejected.returncode == 0 or "outside the workspace directory" not in rejected.stdout + rejected.stderr:
            raise RuntimeError(f"Outside source should fail during elaboration:\n{rejected.stdout}{rejected.stderr}")
        print(result.strip())
        print("Elaboration rejected a real source file outside the workspace.")
        print(f"Restored both Manual modules from Lake's cache after removing checkout A ({revision}).")


if __name__ == "__main__":
    main()
