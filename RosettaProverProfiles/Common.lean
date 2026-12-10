/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module
public import Rosetta
public section
namespace Rosetta.ProverProfiles
open Lean

/-- Caller-owned process/project configuration; profiles add protocol policy only.
The caller must provide an existing project member and a working server environment. -/
structure Config where
  client : ClientConfig
  readinessTimeoutMs : Nat := 60000
  provenance : Json := .null

namespace Internal

private def objectOptions (value : Json) (name : String) : EIO ClientError Json := do
  if value == .null then return Json.mkObj []
  unless value.getObj?.isOk do throw <| ClientError.invalidInput s!"{name} must be an object or null"
  return value

private def isIdentifierCandidate (segment : String) : Bool :=
  let isStart (character : Char) :=
    character.isAlpha || character == '_' || character.toNat ≥ 128
  match segment.toList with
  | [] => false
  | first :: rest => isStart first && rest.all (fun character => isStart character || character.isDigit)

private def qualifiedReferenceOffset (sep : String) (dropLeading? : Option String)
    (isSegment : String → Bool) (reference : String) : Nat := Id.run do
  let stripped := match dropLeading? with
    | some p => (reference.dropPrefix p).toString
    | none => reference
  let segments := stripped.splitOn sep
  if segments.all isSegment then
    if let some last := segments.getLast? then
      return reference.utf8ByteSize - last.utf8ByteSize
  return 0

private def validateNoBareCR (language text : String) : Except String Unit := do
  unless (text.splitOn "\r").drop 1 |>.all (·.startsWith '\n') do
    throw s!"{language} source has a bare CR line ending. Use LF or CRLF."

private def remainingTime (operation : String) (deadline : Nat) : EIO ClientError Nat := do
  let now ← IO.monoMsNow
  if now ≥ deadline then throw (.deadline operation)
  return deadline - now

private def waitForVersionDiagnostics (operation : String) (doc : Document) (deadline : Nat)
    (cancel? : Option Std.CancellationToken) : EIO ClientError DiagnosticSnapshot := do
  repeat
    if let some token := cancel? then
      if ← token.isCancelled then throw <| ClientError.cancelled operation
    if let some snapshot ← doc.diagnostics then
      if snapshot.version? == some doc.version then return snapshot
    let now ← IO.monoMsNow
    if now ≥ deadline then throw <| ClientError.deadline operation
    IO.sleep (min 10 (deadline - now)).toUInt32
  throw <| ClientError.protocol "unreachable diagnostic wait"

end Internal
end Rosetta.ProverProfiles
