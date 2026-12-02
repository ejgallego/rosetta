"""Exercise the resolver and Rosetta's JSON decoder with Isabelle2025-2."""

import argparse
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
PROBE = r'''
theory Probe imports Main begin

text \<open>Source offsets before declarations: 😀 \<alpha> α\<close>

definition same :: "nat" where
  "same \<equiv> 7"

lemma (* 😀 \<alpha> *) same_eq: "same = 7"
  by (simp add: same_def)

fun length1 :: "'a list \<Rightarrow> nat" where
  "length1 [] = 0"
| "length1 (_ # xs) = Suc (length1 xs)"

abbreviation alias1 :: nat where "alias1 \<equiv> same"

primrec add1 :: "nat \<Rightarrow> nat" where
  "add1 0 = 1"
| "add1 (Suc n) = Suc (add1 n)"

function inc1 :: "nat \<Rightarrow> nat" where "inc1 n = Suc n"
  by pat_completeness auto
termination by lexicographic_order

definition "beta" :: "nat" where "beta \<equiv> 13"

lemma "αfoo": "True"
  by simp

lemma "\<alpha>foo": "True"
  by simp

lemma "\195\169foo": "True"
  by simp

lemma "multi
line": "True"
  by simp

lemma "q\127DEL": "True"
  by simp

lemma "escaped\013\010line": "True"
  by simp

end
'''.lstrip()
OTHER = r'''
theory Other imports Main begin

definition same :: "nat" where "same \<equiv> 12"

(* A bare carriage return follows.\rThe comment continues here. *)
lemma after_cr: "same = 12"
  by (simp add: same_def)

end
'''.lstrip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("isabelle", type=Path)
    isabelle = parser.parse_args().isabelle.resolve()
    with tempfile.TemporaryDirectory(prefix="rosetta-isabelle-") as scratch:
        root = Path(scratch)
        project = root / "project dir"
        project.mkdir()
        probe = project / "Probe.thy"
        probe_bytes = PROBE.replace("\n", "\r\n").encode()
        probe.write_bytes(probe_bytes)
        (project / "Other.thy").write_bytes(OTHER.replace(r"\r", "\r").encode())
        failed = project / "failed"
        failed.mkdir()
        (failed / "Broken.thy").write_text(
            'theory Broken imports Main begin\n'
            r'ML \<open>error "Intentional failed child session"\<close>' '\n'
            'end\n',
            encoding="utf-8",
        )
        (project / "ROOT").write_text(
            "session Rosetta_Fixture = HOL +\n"
            "  options [document = false, export_theory = true]\n"
            "  theories Probe Other\n"
            "\n"
            "session Rosetta_Failed in failed = HOL +\n"
            "  options [document = false]\n"
            "  theories Broken\n",
            encoding="utf-8",
        )
        home = root / "user"
        home.mkdir()
        isolated = [
            str(isabelle), "env", f"ISABELLE_HOME_USER={home}",
            f"ISABELLE_HEAPS={home / 'heaps'}",
            f"ISABELLE_BROWSER_INFO={home / 'browser_info'}", str(isabelle),
        ]
        build = [*isolated, "build", "-j", "1", "-o", "threads=2", "-d", str(project)]
        subprocess.run([*build, "Rosetta_Fixture"], cwd=REPO, check=True)
        resolve = [*isolated, "scala", "isabelle/resolve.scala", "-d", str(project)]
        resolver = [*resolve, "Rosetta_Fixture"]
        theory = "Rosetta_Fixture.Probe"
        result = subprocess.run(
            [*resolver, theory, "constant", "Probe.same", theory, "theorem", "Probe.same_eq",
             theory, "constant", "Probe.length1", theory, "constant", "Probe.alias1",
             theory, "constant", "Probe.add1", theory, "constant", "Probe.inc1",
             theory, "constant", "Probe.beta", theory, "theorem", "Probe.αfoo",
             theory, "theorem", r"Probe.\<alpha>foo", theory, "theorem", "Probe.éfoo",
             theory, "theorem", "Probe.multi\nline", theory, "theorem", "Probe.qDEL",
             theory, "theorem", "Probe.escaped\n\nline",
             "Rosetta_Fixture.Other", "constant", "Other.same",
             "Rosetta_Fixture.Other", "theorem", "Other.after_cr", "HOL.HOL", "theorem", "HOL.if_True"],
            cwd=REPO, capture_output=True, text=True, encoding="utf-8",
        )
        if result.returncode != 0:
            raise SystemExit(result.stderr)
        result_path = root / "declarations.json"
        result_path.write_text(result.stdout, encoding="utf-8")
        data = json.loads(result.stdout)
        assert (data["version"], data["isabelle"], data["session"]) == (
            2, "Isabelle2025-2", "Rosetta_Fixture",
        )
        entries = data["declarations"]
        assert [item["name"] for item in entries] == [
            "Probe.same", "Probe.same_eq", "Probe.length1", "Probe.alias1",
            "Probe.add1", "Probe.inc1", "Probe.beta", "Probe.αfoo", r"Probe.\<alpha>foo",
            "Probe.éfoo", "Probe.multi\nline", "Probe.qDEL", "Probe.escaped\n\nline",
            "Other.same", "Other.after_cr", "HOL.if_True",
        ]
        assert entries[0]["sourceSha1"] == hashlib.sha1(probe_bytes).hexdigest()
        snippets = ["".join(piece["text"] for piece in d["excerpt"]["pieces"]) for d in entries]
        assert snippets == [
            'definition same :: "nat" where\r\n  "same \\<equiv> 7"',
            'lemma (* 😀 \\<alpha> *) same_eq: "same = 7"',
            'fun length1 :: "\'a list \\<Rightarrow> nat" where\r\n'
            '  "length1 [] = 0"\r\n| "length1 (_ # xs) = Suc (length1 xs)"',
            'abbreviation alias1 :: nat where "alias1 \\<equiv> same"',
            'primrec add1 :: "nat \\<Rightarrow> nat" where\r\n'
            '  "add1 0 = 1"\r\n| "add1 (Suc n) = Suc (add1 n)"',
            'function inc1 :: "nat \\<Rightarrow> nat" where "inc1 n = Suc n"',
            'definition "beta" :: "nat" where "beta \\<equiv> 13"',
            'lemma "αfoo": "True"',
            'lemma "\\<alpha>foo": "True"',
            'lemma "\\195\\169foo": "True"',
            'lemma "multi\r\nline": "True"',
            'lemma "q\\127DEL": "True"',
            'lemma "escaped\\013\\010line": "True"',
            'definition same :: "nat" where "same \\<equiv> 12"',
            'lemma after_cr: "same = 12"',
            'lemma if_True [code]: "(if True then x else y) = x"',
        ]
        assert entries[1]["selectionRange"] == {
            "start": {"line": 7, "character": 24},
            "end": {"line": 7, "character": 31},
        }
        for entry, command in zip(entries[6:9], snippets[6:9], strict=True):
            line = PROBE.splitlines().index(command)
            prefix, binding, _ = command.split('"', 2)
            start = len(prefix) + 1
            assert entry["selectionRange"] == {
                "start": {"line": line, "character": start},
                "end": {"line": line, "character": start + len(binding)},
            }
        expected_selections = json.dumps({
            "Probe.éfoo": r"195\169foo",
            "Probe.multi\nline": "multi\r\nline",
            "Probe.qDEL": r"q\127DEL",
            "Probe.escaped\n\nline": r"escaped\013\010line",
        })
        subprocess.run(
            ["lake", "env", "lean", "--run", "tests/isabelle/Check.lean", str(result_path),
             expected_selections],
            cwd=REPO, check=True,
        )

        def reject(kind, name, message):
            result = subprocess.run(
                [*resolver, theory, kind, name], cwd=REPO, capture_output=True, text=True,
            )
            assert result.returncode != 0 and not result.stdout and message in result.stderr, result

        reject("constant", "same", "found 0")
        reject("theorem", "Probe.same_def", "No supported source command")
        probe.write_bytes(probe_bytes.replace(b"where", b"where ", 1))
        reject("constant", "Probe.same", "Source differs from the build database")
        failed_build = subprocess.run(
            [*build, "Rosetta_Failed"], cwd=REPO, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT, text=True, encoding="utf-8",
        )
        assert failed_build.returncode != 0 and "Intentional failed child session" in failed_build.stdout, (
            failed_build.stdout
        )
        failed_lookup = subprocess.run(
            [*resolve, "Rosetta_Failed", "HOL.HOL", "theorem", "HOL.if_True"],
            cwd=REPO, capture_output=True, text=True, encoding="utf-8",
        )
        assert failed_lookup.returncode != 0 and not failed_lookup.stdout, failed_lookup
        assert "No successful build for Rosetta_Failed" in failed_lookup.stderr, failed_lookup
        print("Isabelle definitions, statement ranges, exact names, stale source and build checks passed")


if __name__ == "__main__":
    main()
