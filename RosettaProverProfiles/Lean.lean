/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module
public import RosettaProverProfiles.Common
import Rosetta.FileUri
import all RosettaProverProfiles.Common
public section
namespace Rosetta.ProverProfiles
open Lean _root_.Rosetta.ProverProfiles.Internal

/-- Lean 4 server and overlay configuration. Set `document?` to a fixed project
member or stable virtual path (e.g. `some "_RosettaLive.lean"`) so persistent
live sessions reuse one warm Lean file worker via `didChange`. Leave it `none`
to open a fresh virtual scratch path per analysis without writing to disk. -/
structure LeanConfig extends Config where
  document? : Option System.FilePath := none
  preamble : String := ""

private def isLeanIdentifierSegment (segment : String) : Bool :=
  match segment.toList with
  | [] => false
  | first :: rest => Lean.isIdFirst first && rest.all Lean.isIdRest

private def leanReferenceOffset : String → Nat :=
  qualifiedReferenceOffset "." none isLeanIdentifierSegment

private def leanFileProgressMethod : String := "$/lean/fileProgress"

private initialize leanSerial : Std.Mutex Nat ← Std.Mutex.new 0

private def leanScratchOverlay (root : System.FilePath) (preamble : String) :
    EIO ClientError AnalysisOverlay := do
  let root ← IO.FS.realPath root
  let serial ← leanSerial.atomically do
    let serial ← get
    set (serial + 1)
    return serial
  let document := root / s!"Rosetta_{← IO.Process.getPID}_{← IO.monoNanosNow}_{serial}.lean"
  if ← document.pathExists then
    throw (.invalidInput s!"Lean scratch file already exists: {document}")
  return { document, preamble }

private def matchesLeanFileProgress (doc : Document) (params : Json) : Bool :=
  let td := params.getObjValD "textDocument"
  (td.getObjValAs? String "uri").toOption.any (sameDocumentUri doc.uri) &&
    (td.getObjValAs? Int "version").toOption == some doc.version

private def leanFileProgressIsFatal (params : Json) : Bool :=
  ((params.getObjValAs? (Array Json) "processing").toOption.getD #[]).any fun item =>
    (item.getObjValAs? Nat "kind").toOption == some 2

private def latestLeanFileProgress? (doc : Document) : BaseIO (Option (Json × Bool)) := do
  if let some params ← doc.client.latestNotification leanFileProgressMethod then
    if matchesLeanFileProgress doc params then
      return some (params, leanFileProgressIsFatal params)
  let (notifications, _) ← doc.client.notifications
  let mut i := notifications.size
  while i > 0 do
    i := i - 1
    let msg := notifications[i]!
    if msg.getObjValD "method" == toJson leanFileProgressMethod then
      let params := msg.getObjValD "params"
      if matchesLeanFileProgress doc params then
        return some (params, leanFileProgressIsFatal params)
  return none

/-- Configure a Lean 4 LSP session (`lean --server` or `lake serve`) for
standard non-widget diagnostics/hovers and retain `$/lean/fileProgress`. -/
def leanClientConfig (client : ClientConfig) : EIO ClientError ClientConfig := do
  let options ← objectOptions client.initializationOptions "initializationOptions"
  let retained :=
    if client.retainedNotificationMethods.contains leanFileProgressMethod then
      client.retainedNotificationMethods
    else
      client.retainedNotificationMethods.push leanFileProgressMethod
  return { client with
    initializationOptions := options.mergeObj <| Json.mkObj [("hasWidgets", toJson false)]
    retainedNotificationMethods := retained }

/-- Wait for Lean 4's `textDocument/waitForDiagnostics` for this admitted
document version, guaranteeing that all `textDocument/publishDiagnostics`
notifications and command snapshots for this version have completed. Rejects
bare CR line endings (including `\r\r\n`) on both generated overlays and
external/borrowed Lean documents before collecting evidence, because Lean's
server normalizes `\r\n` differently from bare `\r`. -/
def leanDiagnostics (doc : Document) (timeoutMs : Nat := 60000)
    (cancel? : Option Std.CancellationToken := none) : EIO ClientError DiagnosticEvidence := do
  if doc.version < 0 then
    throw <| ClientError.invalidInput s!"invalid negative Lean document version: {doc.version}"
  EIO.ofExcept <| (validateNoBareCR "Lean" (← doc.text)).mapError ClientError.invalidInput
  let params := Json.mkObj [("uri", toJson doc.uri), ("version", toJson doc.version.toNat)]
  discard <| doc.request "textDocument/waitForDiagnostics" params timeoutMs cancel?
  let snapshot? ← doc.diagnostics
  let fileProgress? ← latestLeanFileProgress? doc
  let fatalError := fileProgress?.any (·.2)
  let completionFields : List (String × Json) := [
    ("uri", toJson doc.uri),
    ("admittedDocumentVersion", toJson doc.version),
    ("diagnosticsObserved", toJson snapshot?.isSome)
  ] ++ match fileProgress? with
    | some (progress, fatal) => [("fatalError", toJson fatal), ("fileProgress", progress)]
    | none => []
  return {
    incompleteReason? := if fatalError then some "Lean reported a fatal header or elaboration error" else none
    coverage := if fatalError then
        "Lean 4 waitForDiagnostics and push diagnostics (fatal header/elaboration error)"
      else "Lean 4 waitForDiagnostics and push diagnostics"
    completion := Json.mkObj completionFields
    diagnostics := snapshot?.map (·.diagnostics) |>.getD #[] }

/-- Analyze Lean 4 code blocks and `#check` references using a caller-configured
`lean --server` or `lake serve` session. When `config.document?` is `none`,
each analysis opens a fresh virtual `.lean` overlay under `client.root` without
writing to disk. Simple dot-qualified references query their final identifier
segment. -/
def leanProfile (key : String) (config : LeanConfig) : EIO ClientError ContextProfile := do
  EIO.ofExcept <| (validateNoBareCR "Lean" config.preamble).mapError ClientError.invalidInput
  let preamble := config.preamble ++
    (if config.preamble.isEmpty || config.preamble.endsWith "\n" then "" else "\n")
  let client ← leanClientConfig config.client
  let overlay ← match config.document? with
    | some document =>
      if document.toString.isEmpty || document.toString.contains '\x00' then
        throw (.invalidInput "Lean document path must be a nonempty path without NUL")
      pure (AnalysisOverlay.static document preamble)
    | none =>
      pure (leanScratchOverlay client.root preamble)
  return {
    key, languageId := "lean4", client, overlay
    referenceEnvelope := fun _ => ("#check ", "")
    referenceQueryOffset := leanReferenceOffset
    validateSource := validateNoBareCR "Lean"
    provenance := config.provenance
    collectDiagnostics := fun doc cancel? => leanDiagnostics doc config.readinessTimeoutMs cancel? }

end Rosetta.ProverProfiles
