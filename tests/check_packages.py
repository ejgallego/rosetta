"""Build fresh pinned Git consumers and verify the core/Verso boundary."""

import argparse
import json
import shutil
from pathlib import Path
import subprocess
import tempfile


CHAPTER = """module

public import VersoRosetta

public section

open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

namespace CHAPTER_NAME

#docs (Genre.Manual) book "A chapter in a sibling package" :=
:::::::
```lspCode "body" (context := "demo")
alpha
  βeta
```

😀 {lspRef "ref" (context := "demo")}[`target`].
:::::::

end CHAPTER_NAME
"""

MODULE_EXT = """module

public import VersoRosetta
public import VersoManual

public section

open Verso Verso.Doc Verso.Doc.Elab Verso.Genre.Manual VersoRosetta Rosetta

namespace ModuleExt

@[code_block]
public meta def customLspBlock : CodeBlockExpanderOf CodeConfig
  | config, contents => do
    -- Construct a fresh `CodeConfig` literal to verify `CodeConfig.mk` is available in `meta`.
    let cfg : CodeConfig := { key? := config.key?, context := config.context }
    let req ← pendingCodeRequest cfg contents
    projectLivePendingRequest req (← Lean.getRef)
    ``(Block.other (Block.lspCode $(Lean.quote req)) #[])

@[role]
public meta def customLspRef : RoleExpanderOf CodeConfig
  | config, contents => do
    let #[inline] := contents | Lean.throwError "expected one inline"
    let some code := Lean.Doc.CodeView.of inline | Lean.throwError "expected inline code"
    let req ← pendingReferenceRequest config code.getVersoCode code.content.raw
    projectLivePendingRequest req (← Lean.getRef)
    ``(Inline.other (Inline.lspReference $(Lean.quote req)) #[])

@[directive]
public meta def customExcerpt : DirectiveExpanderOf CodeConfig
  | config, _ => do
    let ex ← pendingSourceExcerpt config.context (.definition "Nat.add" 1) config.key?
    projectLiveSourceExcerpt ex (← Lean.getRef)
    let _ := liveSourceExcerpt? (← Lean.getEnv) ex.key
    let _ := liveSourceSnapshot? (← Lean.getEnv) ex.key
    ``(Block.other (Block.lspSource $(Lean.quote ex)) #[])

@[directive]
public meta def txWrap : DirectiveExpanderOf Unit
  | (), blocks => do
    let some elaborated ← VersoRosetta.withDeferredLiveProjections do
      return some (← blocks.mapM elabBlock)
      | ``(Block.concat #[])
    ``(Block.concat #[$elaborated,*])

end ModuleExt
"""

MODULE_CHAPTER = """module

public import VersoRosetta
public import VersoManual
public import ModuleExt
meta import RosettaProverProfiles

public section

open Verso Verso.Doc Verso.Genre.Manual VersoRosetta ModuleExt

namespace CHAPTER_NAME

set_option rosetta.live true

run_cmd VersoRosetta.registerLiveProfile "demo" (Rosetta.ProverProfiles.leanProfile · {
  client := { command := "lean", args := #["--server"], root := ".", timeoutMs := 60000 }
  document? := some "_ModuleConsumerLive.lean"
})

#docs (Genre.Manual) book "A module chapter in a sibling package" :=
:::::::
::::txWrap
```customLspBlock "body" (context := "demo")
alpha
  βeta
```

😀 {customLspRef "ref" (context := "demo")}[`target`].

:::customExcerpt "ex-add" (context := "demo")
:::
::::
:::::::

end CHAPTER_NAME
"""

CHECK_SIBLING_ORIGINS = r"""module

public import VersoRosetta
public import DepChapter
public import LeanChapter

public section

open VersoRosetta

#check VersoRosetta.snapshotHtml
#check VersoRosetta.pendingSourceExcerpt
#check VersoRosetta.SourceExcerptPayload
#check VersoRosetta.Block.lspSource
#check VersoRosetta.collectExcerpts
#check VersoRosetta.AuthoredSource
#check VersoRosetta.PendingRequest.toRequest
#check VersoRosetta.resolveModuleSourcesWith
#check VersoRosetta.EditorSourceIndex
#check VersoRosetta.EditorSourceIndex.ofString
#check VersoRosetta.projectSnapshotToEditor
#check VersoRosetta.LiveAnalysisOptions
#check VersoRosetta.LiveAnalysisOptions.toAnalysisOptions
#check VersoRosetta.LiveContextConfig
#check VersoRosetta.LiveContextConfig.profile
#check VersoRosetta.registerLiveContext
#check VersoRosetta.registerLiveProfile
#check VersoRosetta.projectLiveRequest
#check VersoRosetta.withDeferredLiveProjections
#check VersoRosetta.closeLiveSession
#check VersoRosetta.closeLiveSessions
#check VersoRosetta.sourceContentHash
#check VersoRosetta.sanitizeDiagnosticText
#check VersoRosetta.sanitizeSnapshot
#check VersoRosetta.sanitizeSourceSnapshot
#check VersoRosetta.sanitizeContextObservation
#check VersoRosetta.sanitizeBundle
#check VersoRosetta.formatUriLocation?
#check VersoRosetta.formatDefinitionTarget?
#check VersoRosetta.formatSnapshotDefinitionLocation?

meta section
#check VersoRosetta.pendingCodeRequest
#check VersoRosetta.pendingReferenceRequest
#check VersoRosetta.projectLivePendingRequest
end

-- Compile callers of polymorphic HTML renderers to verify `@[nospecialize]` under `module`.
def compileRenderers (snap : Rosetta.SourceSnapshot) :
    Verso.Code.HighlightHtmlM Verso.Genre.Manual Lean.Html := do
  let _ ← VersoRosetta.sourceHtml "x" none
  let _ ← VersoRosetta.codeHtml "x" none
  let _ ← VersoRosetta.referenceHtml "x" none
  VersoRosetta.snapshotHtml snap

public def main : IO Unit := do
  let tomlDir ← IO.FS.realPath "../dep-pkg/modules/chapters"
  let leanDir ← IO.FS.realPath "../lean-dep/nested/modules/chapters"
  for (part, file, expectedPkg, bodyLine, refLine, refCol, expectedExcerpts) in #[
      (DepChapter.book.toPart, tomlDir / "DepChapter.lean", "SiblingDep", 24, 28, 45, 1),
      (LeanChapter.book.toPart, leanDir / "LeanChapter.lean", "LeanSibling", 13, 17, 39, 0)] do
    let resolve ← IO.ofExcept (← (resolveModuleSources #[tomlDir, leanDir] part).run)
    let resolvePkg ← IO.ofExcept (← (resolveModuleSourcesWith (fun src => do
      unless src.packageId? == some expectedPkg do
        throw s!"unexpected packageId {repr src.packageId?} (expected {expectedPkg})"
      pure file) part).run)
    let #[body, ref] ← IO.ofExcept (collect resolve part)
      | throw (IO.userError "expected the code block and reference")
    let excerpts ← IO.ofExcept (collectExcerpts part)
    unless excerpts.size == expectedExcerpts do
      throw (IO.userError s!"unexpected excerpt count for {expectedPkg}: {excerpts.size}")
    let pkgReqs ← IO.ofExcept (collect resolvePkg part)
    unless pkgReqs == #[body, ref] do
      throw (IO.userError s!"package-aware resolution differed from srcDirs resolution: {Lean.toJson pkgReqs}")
    let uri := System.Uri.pathToUri file
    unless body.kind == .code && body.text == "alpha\n  βeta\n" &&
        body.origins == #[⟨uri, bodyLine, 0⟩, ⟨uri, bodyLine + 1, 0⟩, ⟨uri, bodyLine + 2, 0⟩] &&
        ref.kind == .reference && ref.text == "target" && ref.origins == #[⟨uri, refLine, refCol⟩] do
      throw (IO.userError s!"unexpected authored origins: {Lean.toJson #[body, ref]}")
  IO.FS.withTempDir fun temporary => do
    let dir ← IO.FS.realPath temporary
    let part := DepChapter.book.toPart
    let checkRejected (dirs : Array System.FilePath) (message : String) : IO Unit := do
      let .error error ← (resolveModuleSources dirs part).run
        | throw (IO.userError s!"expected source resolution error: {message}")
      unless error.startsWith message do
        throw (IO.userError s!"expected {message}, got {error}")
    checkRejected #[dir / "missing"] "cannot resolve authored source path"
    checkRejected #[dir] "missing authored source for DepChapter"
    let linked ← IO.Process.output { cmd := "ln", args := #[
      "-s", (tomlDir / "DepChapter.lean").toString, (dir / "DepChapter.lean").toString] }
    unless linked.exitCode == 0 do throw (IO.userError linked.stderr)
    checkRejected #[dir] "authored source for DepChapter escapes source directory"
"""

def sibling_dependencies(root, repo, revision):
    toml_dep = root / "dep-pkg"
    lean_dep = root / "lean-dep/nested"
    for package, chapter, template in (
        (toml_dep, "DepChapter", MODULE_CHAPTER),
        (lean_dep, "LeanChapter", CHAPTER),
    ):
        source = package / f"modules/chapters/{chapter}.lean"
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text(template.replace("CHAPTER_NAME", chapter), encoding="utf-8")
    (toml_dep / "modules/chapters/ModuleExt.lean").write_text(MODULE_EXT, encoding="utf-8")
    # Give both sibling packages their own declared dependency on the same pinned revision.
    (toml_dep / "lakefile.toml").write_text(
        'name = "SiblingDep"\n[[lean_lib]]\nname = "ModuleExt"\nsrcDir = "modules/chapters"\n'
        '[[lean_lib]]\nname = "DepChapter"\nsrcDir = "modules/chapters"\n'
        f'\n[[require]]\nname = "verso-rosetta"\ngit = {json.dumps(repo.as_uri())}\n'
        f'rev = "{revision}"\nsubDir = "verso"\n')
    (lean_dep / "lakefile.lean").write_text(
        'import Lake\nopen Lake DSL\npackage LeanSibling\n\nlean_lib LeanChapter where\n'
        f'  srcDir := "modules/chapters"\n\nrequire «verso-rosetta» from git {json.dumps(repo.as_uri())} '
        f'@ "{revision}" / "verso"\n', encoding="utf-8")
    return ('\n[[require]]\nname = "SiblingDep"\npath = "../dep-pkg"\n'
            '\n[[require]]\nname = "LeanSibling"\npath = "../lean-dep/nested"\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[1]
    if subprocess.check_output(["git", "rev-parse", "--is-shallow-repository"], cwd=repo, text=True).strip() == "true":
        raise SystemExit("Package consumer checks need a complete Git checkout; run git fetch --unshallow first.")
    subprocess.run(["git", "diff", "--exit-code", "HEAD"], cwd=repo, check=True)
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    bridge_manifest = json.loads((repo / "verso/lake-manifest.json").read_text())
    with tempfile.TemporaryDirectory(prefix="rosetta-consumers-") as temporary:
        output = args.output.resolve() if args.output else Path(temporary)
        for name, dependency, imports, subdir in [
            ("core", "rosetta", "module\npublic import Rosetta\n#check Rosetta.analyze\n"
             "#check Rosetta.analyzeSharedSession\n"
             "#check Rosetta.DocumentSession\n"
             "#check Rosetta.DocumentSession.new\n"
             "#check Rosetta.DocumentSession.syncOverlay\n"
             "#check Rosetta.DocumentSession.overlayUri?\n"
             "#check Rosetta.DocumentSession.analyze\n"
             "#check Rosetta.DocumentSession.captureExcerpt\n"
             "#check Rosetta.DocumentSession.release\n"
             "#check Rosetta.Client.withDocumentSession\n"
             "#check Rosetta.ActiveAnalysis\n"
             "#check Rosetta.ActiveAnalysis.hover\n"
             "#check Rosetta.Projection.projectPosition?\n"
             "#check Rosetta.Document.belongsTo\n"
             "#check Rosetta.Document.isInitialVersion\n"
             "#check Rosetta.Client.isAlive\n"
             "#check Rosetta.ClientConfig.matches\n"
             "#check Rosetta.Client.matchesConfig\n"
             "#check Rosetta.AnalysisOptions.includeDefinitions\n"
             "#check Rosetta.Document.hover\n#check Rosetta.Client.lookupSymbols\n"
             "#check Rosetta.Bundle.parseJson\n#check Rosetta.Bundle.toJsonString\n"
             "#check Rosetta.Bundle.findExcerpt\n"
             "#check Rosetta.SourceTarget\n#check Rosetta.SourceTarget.fileLines\n#check Rosetta.SourceTarget.validate\n"
             "#check Rosetta.SourceExcerptRequest\n#check Rosetta.SourceExcerptSnapshot\n"
             "#check Rosetta.SourceExcerptSnapshot.matchesRequest\n"
             "#check Rosetta.contentHash\n"
             "#check Rosetta.HoleKind\n"
             "#check Rosetta.ObservedHole\n"
             "#check Rosetta.RequestSnapshot.contentHash\n"
             "#check Rosetta.RequestSnapshot.hasObservedHoles\n"
             "#check Rosetta.SourceSnapshot.contentHash\n"
             "#check Rosetta.SourceSnapshot.hasObservedHoles\n"
             "#check Rosetta.RequestSnapshot.matchesRequest\n#check Rosetta.SourceSnapshot.parseJson\n"
             "#check Rosetta.snapshotRange\n#check Rosetta.snapshotDocument\n"
             "#check Rosetta.snapshotLocation\n#check Rosetta.snapshotSymbol\n"
             "#check Rosetta.AnalysisOverlay.static\n"
             "#check Rosetta.AnalysisOptions.queryTokenTypes\n", None),
            ("bridge", "verso-rosetta", CHECK_SIBLING_ORIGINS, "verso"),
        ]:
            consumer = output / name
            consumer.mkdir(parents=True, exist_ok=True)
            (consumer / "lean-toolchain").write_bytes((repo / "lean-toolchain").read_bytes())
            config = (f'name = "{name}_consumer"\ndefaultTargets = ["Consumer"]\n'
                      f'[[require]]\nname = "{dependency}"\ngit = {json.dumps(repo.as_uri())}\n'
                      f'rev = "{revision}"\n')
            if subdir:
                config += 'subDir = "verso"\n' + sibling_dependencies(output, repo, revision)
                # Copy exact warmed dependencies into this consumer's package directory.
                for entry in bridge_manifest["packages"]:
                    if entry["type"] != "git":
                        continue
                    package = entry["name"].strip("«»")
                    source = repo / "verso/.lake/packages" / package
                    if not source.exists():
                        continue
                    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip()
                    assert actual == entry["rev"], f"dependency revision differs: {package}"
                    subprocess.run(["git", "diff", "--exit-code", "HEAD"], cwd=source, check=True)
                    destination = consumer / ".lake/packages" / package
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    if not destination.exists():
                        shutil.copytree(source, destination, symlinks=True)
            extra_targets = '[[lean_lib]]\nname = "Consumer"\n'
            if subdir:
                extra_targets += '[[lean_exe]]\nname = "consumer"\nroot = "Consumer"\n'
            (consumer / "lakefile.toml").write_text(config + extra_targets)
            (consumer / "Consumer.lean").write_text(imports, encoding="utf-8")
            subprocess.run(["lake", "build"], cwd=consumer, check=True)
            manifest = json.loads((consumer / "lake-manifest.json").read_text())
            names = {entry["name"].strip("«»") for entry in manifest["packages"]}
            if subdir:
                assert {"rosetta", "verso-rosetta", "verso"} <= names
                assert not {"VersoBlueprint", "lean_vir", "verso-slides", "proofwidgets"} & names
                forbidden = "VersoBlueprint"
            else:
                assert names == {"rosetta"}
                forbidden = "Verso"
            unavailable = consumer / "Unavailable.lean"
            unavailable.write_text(f"import {forbidden}\n")
            result = subprocess.run(["lake", "lean", unavailable.name], cwd=consumer,
                                    capture_output=True, text=True)
            assert result.returncode != 0 and forbidden in result.stdout + result.stderr
            print(f"{name}: pinned Git consumer and import isolation passed", flush=True)
            if subdir:
                subprocess.run(["lake", "exe", "consumer"], cwd=consumer, check=True)
                print("bridge: sibling sources, exact UTF-16 origins and resolver checks passed", flush=True)
            else:
                # Check the optional profiles after verifying the core consumer's isolation.
                profile_api = consumer / "ProfileAPI.lean"
                profile_api.write_text(
                    "module\npublic import RosettaProverProfiles\nopen Rosetta.ProverProfiles\n" +
                    "".join(f"#check {name}\n" for name in (
                        "RustConfig", "CoqConfig", "ClangdConfig", "LeanConfig", "IsabelleConfig",
                        "rustClientConfig", "rustDiagnostics", "rustProfile",
                        "coqClientConfig", "coqDiagnostics", "coqProfile",
                        "clangdClientConfig", "clangdDiagnostics", "clangdProfile",
                        "leanClientConfig", "leanDiagnostics", "leanProfile",
                        "isabelleClientConfig", "isabelleProfile",
                        "IsabelleSessionConfig", "analyzeIsabelleRequests",
                        "ProverKind", "ProfileSpec", "ProfileSpec.validate",
                        "ProfileSpec.toProfile", "parseProfileSpecs",
                        "loadProfiles", "loadProfilesFromFile",
                        "observeLeanHoles", "observeCoqHoles",
                        "observeIsabelleHoles", "observeIsabellePideHoles",
                        "observeRustHoles",
                    )), encoding="utf-8")
                subprocess.run(["lake", "build", "rosetta/RosettaProverProfiles"], cwd=consumer, check=True)
                subprocess.run(["lake", "env", "lean", profile_api.name], cwd=consumer, check=True)


if __name__ == "__main__":
    main()
