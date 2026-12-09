/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Lean.Data.Json

public section

namespace Rosetta
open Lean

/-- Completion of the independently owned session workers. -/
structure WorkerStatus where
  reader : Bool := false
  writer : Bool := false
  stderr : Bool := false
  watchdog : Bool := false
  deriving Inhabited, Repr

def WorkerStatus.complete (status : WorkerStatus) : Bool :=
  status.reader && status.writer && status.stderr && status.watchdog

/-- Cleanup succeeds when the server leader is reaped, every Rosetta IO worker
stops, and no teardown errors occur. Descendants with redirected stdio that
outlive a voluntarily exited leader are not tracked here. An incomplete report
is retained for repeated/concurrent close callers. -/
structure CloseReport where
  reaped : Bool := false
  workers : WorkerStatus := {}
  forced : Bool := false
  errors : Array String := #[]
  deriving Inhabited, Repr

def CloseReport.workersStopped (report : CloseReport) : Bool := report.workers.complete

def CloseReport.complete (report : CloseReport) : Bool :=
  report.reaped && report.workersStopped && report.errors.isEmpty

/-- Operational failures are distinct from valid empty results. Server codes
are open integers, and absent error data differs from explicit JSON null.
Only the constructors/fields, not their rendered wording, are machine APIs. -/
inductive ClientError where
  | cancelled (method : String)
  | deadline (method : String)
  | closed
  | staleDocument (uri : String) (expected : Int) (actual? : Option Int)
  | invalidInput (detail : String)
  | queueFull
  | pendingFull
  | unsupported (feature : String)
  | disconnected
  | protocol (detail : String)
  | io (cause : IO.Error)
  | server (code : Int) (message : String) (data? : Option Json)
  | documentCleanup (uri : String) (version : Int) (cause : ClientError) (original? : Option ClientError)
  | cleanup (report : CloseReport) (original? : Option ClientError)

/-- Combine an action's result with its session close report, retaining both failures. -/
def CloseReport.finish (report : CloseReport) (result : Except ClientError α) : Except ClientError α :=
  if report.complete then result
  else match result with
    | .ok _ => .error (.cleanup report none)
    | .error cause => .error (.cleanup report (some cause))

partial def ClientError.toString : ClientError → String
    | .cancelled method => s!"request cancelled: {method}"
    | .deadline method => s!"request deadline exceeded: {method}"
    | .closed => "client is closing or closed"
    | .staleDocument uri expected actual? =>
      s!"stale document handle: {uri} (expected {expected}, current {repr actual?})"
    | .invalidInput detail => s!"invalid input: {detail}"
    | .queueFull => "outbound queue capacity exceeded"
    | .pendingFull => "pending request capacity exceeded"
    | .unsupported feature => s!"unsupported: {feature}"
    | .disconnected => "LSP transport disconnected or retired"
    | .protocol detail => s!"LSP protocol error: {detail}"
    | .io cause => cause.toString
    | .server code message data? =>
      s!"server error {code}: {message}" ++ (data?.map (fun data => s!" ({data.compress})") |>.getD "")
    | .documentCleanup uri version cause original? =>
      let detail := s!"document cleanup failed for {uri} at version {version}: {ClientError.toString cause}"
      original?.map (fun original => s!"{ClientError.toString original}; {detail}") |>.getD detail
    | .cleanup report original? =>
      let cleanup := s!"session cleanup incomplete: {repr report}"
      original?.map (fun original => s!"{ClientError.toString original}; {cleanup}") |>.getD cleanup

instance : ToString ClientError := ⟨ClientError.toString⟩

instance : Repr ClientError where
  reprPrec error _ := repr error.toString

/-- Standard IO can be used in session/profile actions without erasing the
original IO error. Conversion back to IO belongs at the application's boundary. -/
instance : MonadLift IO (EIO ClientError) where
  monadLift := IO.toEIO ClientError.io

end Rosetta
