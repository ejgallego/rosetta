/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

import RealProverWorkflow

private def usage : IO.Error := IO.userError
  ("usage: real-verso-workflow analyze RUST_ANALYZER COQ_LSP RUST_PROJECT ROCQ_PROJECT OUTPUT " ++
   "[--record CAPTURE.py TRACE_DIRECTORY] | replay BUNDLE OUTPUT")

public def main (args : List String) : IO UInt32 := do
  let resolveSource ← WorkflowSupport.sourceResolver #["tests"] RealProverWorkflow.document
  let (bundle, output) ← match args with
    | "analyze" :: rust :: coq :: rustRoot :: rocqRoot :: output :: rest => do
      let recording? : Option (System.FilePath × System.FilePath) ← match rest with
        | [] => pure none
        | ["--record", recorder, directory] => pure (some (recorder, directory))
        | _ => throw usage
      let bundle ← (RealProverWorkflow.analyzeDocument resolveSource rust coq rustRoot rocqRoot recording?).toIO
        (IO.userError ∘ toString)
      pure (bundle, output)
    | ["replay", saved, output] => do
      let bundle ← WorkflowSupport.loadBundle saved
      IO.ofExcept <| RealProverWorkflow.validateEvidence bundle
      pure (bundle, output)
    | _ => throw usage
  IO.FS.createDirAll output
  WorkflowSupport.saveBundle (System.FilePath.mk output / "analysis.json") bundle
  WorkflowSupport.renderDocument resolveSource bundle RealProverWorkflow.document output (features := {.search})
