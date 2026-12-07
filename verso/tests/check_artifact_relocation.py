"""Verify authored origins when Lake reuses Manual modules across paths and source directories."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile


MOVE_BOOK = """import VersoRosetta
open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace MoveBook

#docs (Genre.Manual) book "A movable Manual" :=
:::::::
FENCElspCode "body" (context := "demo")
movable source
FENCE
:::::::

end MoveBook
""".replace("FENCE", chr(96) * 3)

CHECK_MOVE = """import MoveBook
open VersoRosetta

def main : IO Unit := do
  let dir ← IO.FS.realPath "source-b"
  let part := MoveBook.book.toPart
  let resolveSource ← IO.ofExcept (← (resolveModuleSources #[dir] part).run)
  let #[request] ← IO.ofExcept (collect resolveSource part)
    | throw (IO.userError "expected one request in the moved Manual")
  let uri := System.Uri.pathToUri (dir / "MoveBook.lean")
  unless request.text == "movable source\\n" &&
      request.origins == #[⟨uri, 8, 0⟩, ⟨uri, 9, 0⟩] do
    throw (IO.userError s!"unexpected origins for the moved Manual: {Lean.toJson request.origins}")
  IO.println s!"Checked moved Manual origins at {uri}"
"""


PATH_BOOK = """open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) book "A Manual with an unusual path" :=
:::::::
{lspRef "ref" "visible" (context := "demo")}[]
:::::::
"""

CHECK_PATHS = r"""import VersoRosetta

run_cmd do
  let env ← Lean.getEnv
  let options ← Lean.getOptions
  for (path, name) in #[("Docs:stable/Book.lean", "Book"), ("Docs:stable/Alias.lean", "Book"),
      ("Docs:stable/«Book».lean", "«Book»"), ("Docs:stable/#Book.lean", "#Book"),
      ("Docs:stable/Book.v1.lean", "Book.v1"), ("file:stable/Book.lean", "Book")] do
    let authored ← IO.FS.readFile path
    let source := authored ++ "\n#guard (collect (fun mod => if mod == Lean.Name.mkSimple " ++
      reprStr name ++ " then .ok \"file:///book.lean\" else .error \"module name changed\") book.toPart)" ++
      ".toOption.any fun requests => requests[0]?.any (·.origins[0]?.any (·.uri == \"file:///book.lean\"))"
    let (_, messages) ← Lean.Elab.process source (env.setMainModule (Lean.Name.mkSimple name))
      options (some path)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data
  let authored ← IO.FS.readFile "untitled:Untitled-1"
  let source := authored ++ r#"
#guard (collect (fun _ => .error "virtual source resolved a module") book.toPart).toOption.any
  fun requests => requests[0]?.any (·.origins[0]?.any (·.uri == "authored:///<input>"))
"#
  for path in #["untitled:Untitled-1", "UNTITLED:Untitled-1", "inmemory://Book.lean",
      "vscode-notebook-cell://Book.lean"] do
    let (_, messages) ← Lean.Elab.process source env options (some path)
    for message in messages.toList do
      if message.severity == .error then Lean.logError message.data
"""


def run(command, cwd, env=None):
    result = subprocess.run(command, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        tail = "\n".join(result.stdout.splitlines()[-60:])
        raise RuntimeError(f"{command} failed in {cwd}:\n{tail}")
    return result.stdout


def check_source_paths(verso, env):
    directory = verso / "Docs:stable"
    directory.mkdir()
    for filename in ("Book.lean", "«Book».lean", "#Book.lean", "Book.v1.lean"):
        (directory / filename).write_text(PATH_BOOK, encoding="utf-8")
    (directory / "Alias.lean").symlink_to("Book.lean")
    (verso / "file:stable").mkdir()
    (verso / "file:stable/Book.lean").write_text(PATH_BOOK, encoding="utf-8")
    (verso / "untitled:Untitled-1").write_text(PATH_BOOK, encoding="utf-8")
    (verso / "CheckPaths.lean").write_text(CHECK_PATHS, encoding="utf-8")
    run(["lake", "env", "lean", "CheckPaths.lean"], verso, env)
    print("Checked colon-directory, symlink, virtual-buffer, and exact module-name elaboration.")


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
        for checkout, src_dir in ((first, "source-a"), (second, "source-b")):
            verso = checkout / "verso"
            (verso / src_dir).mkdir()
            (verso / src_dir / "MoveBook.lean").write_text(MOVE_BOOK, encoding="utf-8")
            with (verso / "lakefile.toml").open("a", encoding="utf-8") as lakefile:
                lakefile.write(f'\n[[lean_lib]]\nname = "MoveBook"\nsrcDir = "{src_dir}"\n')
        env = dict(os.environ, LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true",
                   LAKE_CACHE_DIR=str(root / "lake-cache"))
        build = ["nice", "-n", "10", "lake", "-v", "build", "VersoRosettaTests", "MoveBook"]
        library = Path(".lake/build/lib/lean")
        names = ("VersoRosettaTests.olean", "RosettaWorkflow.olean", "MoveBook.olean")
        print("Building the first checkout with an empty Lake artifact cache.", flush=True)
        run(build, first / "verso", env)
        artifacts = {name: (first / "verso" / library / name).read_bytes() for name in names}
        for name, contents in artifacts.items():
            if os.fsencode(first) in contents:
                raise RuntimeError(f"{name} embeds the original checkout path")
        if b"source-a/MoveBook.lean" in artifacts["MoveBook.olean"]:
            raise RuntimeError("MoveBook.olean embeds its old source directory")
        shutil.rmtree(first)
        print("Checking cache restoration in checkout B with MoveBook in source-b.", flush=True)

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
        if (second / "verso/source-a").exists():
            raise RuntimeError("the moved Manual still has its original source directory")
        (second / "verso/CheckMove.lean").write_text(CHECK_MOVE, encoding="utf-8")
        moved = run(["lake", "env", "lean", "--run", "CheckMove.lean"], second / "verso", env)
        if (second / "verso/source-b/MoveBook.lean").as_uri() not in moved:
            raise RuntimeError("the restored MoveBook did not report its new source directory")
        check_source_paths(second / "verso", env)
        outside_source = """import VersoRosetta
open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

#docs (Genre.Manual) outside "A standalone Manual" :=
:::::::
{lspRef "ref" "x" (context := "demo")}[]
:::::::
"""
        outside = root / "Outside.lean"
        outside.write_text(outside_source, encoding="utf-8")
        stdin_file = root / "_stdin.lean"
        stdin_file.write_text(outside_source, encoding="utf-8")
        for unnamed in (outside, stdin_file):
            rejected = subprocess.run(["lake", "env", "lean", str(unnamed)], cwd=second / "verso",
                                      env=env, text=True, capture_output=True)
            if rejected.returncode == 0 or "requires a named Lean module" not in rejected.stdout + rejected.stderr:
                raise RuntimeError(f"Elaboration should require a named module for {unnamed.name}:\n{rejected.stdout}{rejected.stderr}")
        run(["lake", "env", "lean", f"--root={root}", str(outside)], second / "verso", env)
        print(result.strip())
        print(moved.strip())
        print("Checked standalone Manual elaboration with and without a named Lean module.")
        print(f"Restored all three Manual modules from Lake's cache after removing checkout A ({revision}).")


if __name__ == "__main__":
    main()
