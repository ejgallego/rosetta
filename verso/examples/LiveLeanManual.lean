/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import VersoRosetta
import RosettaProverProfiles

open Verso Verso.Doc Verso.Genre.Manual VersoRosetta

-- Opt in to live Rosetta analysis while editing this file in VS Code / Lean LSP.
-- Batch `lake build` never spawns a prover (live mode only runs when `Elab.inServer = true`).
set_option rosetta.live true

run_cmd VersoRosetta.registerLiveContext "lean" <| LiveContextConfig.ofProfile <|
  Rosetta.ProverProfiles.leanProfile "lean" {
    client := { command := "lean", args := #["--server"], root := ".", timeoutMs := 60000 }
    document? := some "_RosettaLive.lean"
    preamble := "open Nat"
  }

#docs (Genre.Manual) liveLeanDoc "Live Lean 4 via Rosetta" :=
:::::::
Open this file in VS Code (`code verso/`) to edit the Lean blocks below live
through a persistent `lean --server` session managed by Rosetta. Hover `n`,
`step`, `Nat.add`, or `myBox.val`, or introduce a type error to see live
diagnostics.

```lspCode "defs" (context := "lean")
structure Box where
  val : Nat

def step (n : Nat) : Nat := succ n
def myBox : Box := ⟨step 1⟩
```

```lspCode "proof" (context := "lean")
theorem example_step : myBox.val = 2 := rfl
```

References in prose resolve against the composed overlay:
{lspRef "ref-step" (context := "lean")}[`step`],
{lspRef "ref-add" (context := "lean")}[`Nat.add`], and
{lspRef "ref-field" (context := "lean")}[`myBox.val`].
:::::::
