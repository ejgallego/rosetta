/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

import Std.Data.HashSet

namespace Rosetta.Internal

private def waitForChildExit {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (timeoutMs : Nat) : IO Bool := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  repeat
    if (← child.tryWait).isSome then return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 2
  return false

private def isLiveGroupMember (group : Nat) (stat : ByteArray) : IO Bool := do
  -- The process name may contain parentheses and arbitrary non-UTF-8 bytes.
  let mut lastParen := none
  for i in [:stat.size] do
    if stat[i]! == ')'.toUInt8 then lastParen := some i
  let some i := lastParen | throw <| IO.userError "invalid proc process status"
  let some fields := String.fromUTF8? (stat.extract (i + 1) stat.size)
    | throw <| IO.userError "invalid proc process fields"
  let fields := (fields.split ' ').filter (!·.isEmpty)
  let header := (fields.take 4).toArray
  let (some status, some pgid, some session) :=
    (header[0]?, header[2]?.bind String.Slice.toNat?, header[3]?.bind String.Slice.toNat?)
    | throw <| IO.userError "invalid proc process group status"
  -- setsid makes both identifiers equal to the original leader PID. A group
  -- formed by setpgid in another session can reuse the PGID alone.
  unless pgid == group && session == group do return false
  unless status == "Z".toSlice || status == "X".toSlice do return true
  -- A zombie main thread can still have live siblings.
  let some threads := (fields.atIdxSlow? 17).bind String.Slice.toNat?
    | throw <| IO.userError "invalid proc process thread count"
  return threads > 1

private def readProcStat? (path : System.FilePath) : IO (Option ByteArray) := do
  try
    let handle ← IO.FS.Handle.mk path .read
    -- Procfs emits a short stat record and reports a file size of zero.
    let stat ← handle.read 4096
    return if stat.isEmpty then none else some stat
  catch error =>
    match error with
    -- A proc entry can vanish before open (ENOENT) or between open and read (ESRCH).
    | .noFileOrDirectory .. | .noSuchThing _ 3 _ => return none
    | _ => throw error

/-- A member can fork after a directory read and then exit or leave the session
before its stat is inspected. On a negative scan, check for newly visible PIDs
without reopening entries already inspected in this observation. -/
private def hasLiveGroupMember (group : UInt32) (deadline : Nat) : IO Bool := do
  let group := group.toNat
  let mut inspected : Std.HashSet String := {}
  let checkDeadline : IO Unit := do
    if (← IO.monoMsNow) ≥ deadline then
      throw <| IO.userError "process-group inspection timed out"
  repeat
    checkDeadline
    let mut foundNewPid := false
    for entry in ← System.FilePath.readDir "/proc" do
      if inspected.contains entry.fileName || entry.fileName.toNat?.isNone then continue
      checkDeadline
      inspected := inspected.insert entry.fileName
      foundNewPid := true
      if let some stat ← readProcStat? (entry.path / "stat") then
        if ← isLiveGroupMember group stat then return true
    unless foundNewPid do
      checkDeadline
      return false
  return false

private def groupScanTimeoutMs : Nat := 500
private def groupStopTimeoutMs : Nat := 500

private def groupHasStopped (group : UInt32) : IO Bool := do
  let deadline := (← IO.monoMsNow) + groupStopTimeoutMs
  repeat
    unless ← hasLiveGroupMember group deadline do return true
    if (← IO.monoMsNow) ≥ deadline then return false
    IO.sleep 2
  return false

/-- Returns whether a signal was attempted and any errors. Lean 4.37 reaps the
leader in the background. Group signaling is best effort because Linux can
reuse the PGID once the last member exits, including between inspection and
signaling (leanprover/lean4#16418). Each session attempts the signal at most once. -/
private def forceTerminate {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg)
    (needed : IO Bool) : BaseIO (Bool × Array String) := do
  match ← needed.toBaseIO with
  | .error error => return (false, #[s!"could not determine whether to terminate: {error}"])
  | .ok false => return (false, #[])
  | .ok true =>
    if let .error error ← child.kill.toBaseIO then
      return (true, #[s!"force termination failed: {error}"])
    if System.Platform.isLinux then
      match ← (groupHasStopped child.pid).toBaseIO with
      | .ok true => pure ()
      | .ok false => return (true, #["could not confirm the process group stopped"])
      | .error error => return (true, #[s!"process-group inspection failed: {error}"])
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
