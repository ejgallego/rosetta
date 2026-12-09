/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

namespace Rosetta.Internal

private def waitForChildExit {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (timeoutMs : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  repeat
    if (← child.tryWait).isSome then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 2
  return false

private def watchdogJoinTimeoutMs : Nat := 500

/-- Returns whether a signal was attempted and any errors. Lean 4.37 reaps the
leader in the background (see Lean PR #16418); Rosetta skips `child.kill` once
it observes exit via `child.tryWait`, uniformly across OSes and without
scanning `/proc`. Because `tryWait` and `child.kill` are separate operations,
a leader can still exit between them; on POSIX `child.kill` signals the
`setsid` process group, while on Windows Lean ignores `setsid` and terminates
the child directly. Each session attempts forced termination at most once. -/
private def forceTerminate {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (needed : IO Bool) (onSignal : BaseIO Unit := pure ()) : BaseIO (Bool × Array String) := do
  match ← needed.toBaseIO with
  | .error error => return (false, #[s!"could not determine whether to terminate: {error}"])
  | .ok false => return (false, #[])
  | .ok true =>
    onSignal
    if let .error error ← child.kill.toBaseIO then
      return (true, #[s!"force termination failed: {error}"])
    return (true, #[])

private partial def drainStderr (handle : IO.FS.Handle) (bytes : IO.Ref ByteArray) : IO Unit := do
  repeat
    let chunk ← handle.read 4096
    if chunk.isEmpty then break
    bytes.modify fun old =>
      let combined := old ++ chunk
      combined.extract (combined.size - min combined.size 65536) combined.size

private def waitFor (timeoutMs : Nat) (ready : BaseIO Bool) : BaseIO Bool := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  repeat
    if ← ready then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 2
  return false

end Rosetta.Internal
