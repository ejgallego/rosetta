/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

import all VersoRosetta.Live.Session
import VersoRosetta.Editor
import VersoUtil.InfoTree
import Lean.DocString.Syntax

namespace VersoRosetta
open Lean Lean.Elab Rosetta

private def findLiveHoverTarget (env : Environment) (pos : Lsp.Position) :
    Option (String × SessionPrivate.AnalysisId × Request × Lsp.Position) := Id.run do
  let prefixes := SessionPrivate.livePrefixExt.getState env
  if prefixes.isEmpty then return none
  for (context, state) in prefixes do
    let some analysisId := state.activeAnalysisId? | continue
    if let some (req, reqPos) := state.requests.findSomeRev? fun req =>
        (Internal.authoredToRequestPositionChecked? req pos).map (req, ·) then
      return some (context, analysisId, req, reqPos)
  return none

private def hasCustomHoverAt (snap : Server.Snapshots.Snapshot) (pos : String.Pos.Raw) : Bool :=
  Verso.foldCustomInfoAt Verso.Hover.CustomHover snap.cmdState.infoState pos (init := false)
    fun stx _ found =>
      if found then true
      else match stx.getPos?, stx.getTailPos? with
        | some start, some stop => pos ≥ start && pos < stop
        | _, _ => false

/-- Return `true` only when `hover` is the generic syntax docstring attached to
Verso's literal code parser nodes (`versoCode`, `versoCodeLine`, `versoCodeBlock`)
and no explicit `Verso.Hover.CustomHover` covers `pos`. Preserves both explicit
custom hovers and native Lean semantic hovers (such as `Nat : Type`) even if a
direct `projectLiveRequest` overlaps native Lean code. -/
private def isGenericVersoCodeParserHover (snap : Server.Snapshots.Snapshot)
    (pos : String.Pos.Raw) (hover : Lsp.Hover) : IO Bool := do
  if hasCustomHoverAt snap pos then return false
  let some stack := snap.stx.findStack? (·.getRange?.any (·.contains pos)) | return false
  for (stx, _) in stack do
    if let .node _ kind _ := stx then
      if kind == ``Lean.Doc.Parser.versoCodeLine ||
          kind == ``Lean.Doc.Parser.versoCode ||
          kind == ``Lean.Doc.Parser.versoCodeBlock then
        if let some docStr ← findDocString? snap.env kind then
          if hover.contents.value.trimAscii == docStr.trimAscii then
            return true
  return false

private def handleLiveHover (p : Lsp.HoverParams)
    (prev : Server.RequestTask (Option Lsp.Hover)) :
    Server.RequestM (Server.RequestTask (Option Lsp.Hover)) := do
  let doc ← Server.RequestM.readDoc
  let text := doc.meta.text
  let rc ← readThe Server.RequestContext
  Server.RequestM.bindRequestTaskCheap prev fun prevHover? => do
    Server.RequestM.checkCancelled
    if ← rc.cancelTk.wasCancelledByEdit then
      return Server.ServerTask.pure (.ok prevHover?)
    let some cursorByte := Internal.authoredPositionByteOffset? text p.position
      | return Server.ServerTask.pure (.ok prevHover?)
    let snaps := doc.cmdSnaps.waitUntil (·.endPos > ⟨cursorByte⟩)
    Server.RequestM.bindTaskCostly snaps fun (snaps, _) => do
      Server.RequestM.checkCancelled
      if ← rc.cancelTk.wasCancelledByEdit then
        return Server.ServerTask.pure (.ok prevHover?)
      -- Preserve native Lean semantic hovers and explicit `CustomHover` leaves
      -- (including lazy InfoTree holes), superseding only generic Verso literal
      -- code parser docstrings inside `lspCode` / `lspRef`.
      if let some prevHover := prevHover? then
        let supersede ← match snaps.getLast? with
          | some s => isGenericVersoCodeParserHover s ⟨cursorByte⟩ prevHover
          | none => pure false
        unless supersede do
          return Server.ServerTask.pure (.ok prevHover?)
      let (finishedSnaps, _, _) ← doc.cmdSnaps.getFinishedPrefix
      let some snap := Internal.latestSnapshot? snaps finishedSnaps
        | return Server.ServerTask.pure (.ok prevHover?)
      let some (context, expectedId, req, reqPos) := findLiveHoverTarget snap.env p.position
        | return Server.ServerTask.pure (.ok prevHover?)
      if Internal.hasCRUpTo text.source cursorByte then
        return Server.ServerTask.pure (.ok prevHover?)
      let some slot ← SessionPrivate.getSlot? context
        | return Server.ServerTask.pure (.ok prevHover?)
      if ← slot.retired.get then
        return Server.ServerTask.pure (.ok prevHover?)
      let restore := do
        let isFrontierStillCurrent : BaseIO Bool := do
          let (curFinished, _, _) ← doc.cmdSnaps.getFinishedPrefix
          match curFinished.getLast? with
          | some latest =>
            return latest.endPos ≥ snap.endPos &&
              (SessionPrivate.livePrefixExt.getState latest.env)[context]?.bind
                SessionPrivate.LivePrefixState.activeAnalysisId? == some expectedId
          | none => return false
        SessionPrivate.restoreCachedOverlay context snap.env expectedId slot rc.cancelTk isFrontierStillCurrent
      let active? ← match ← slot.activeRef.get with
        | some active =>
          if active.analysisId == expectedId then pure (some active) else restore
        | none => restore
      let some active := active?
        | do
          Server.RequestM.checkCancelled
          return Server.ServerTask.pure (.ok prevHover?)
      unless active.analysisId == expectedId do
        return Server.ServerTask.pure (.ok prevHover?)
      -- Bridge both explicit LSP cancellation and edit cancellation to the foreign RPC,
      -- running outside `SessionSlot.inUse` so mouse movement never queues behind elaboration.
      let cancel ← Std.CancellationToken.new
      rc.cancelTk.cancelledByCancelRequest.onSet cancel.cancel
      rc.cancelTk.cancelledByEdit.onSet cancel.cancel
      if ← rc.cancelTk.wasCancelled then cancel.cancel
      match ← (active.analysis.hover req.key reqPos active.hoverTimeoutMs (some cancel)).toBaseIO with
      | .error _ =>
        Server.RequestM.checkCancelled
        return Server.ServerTask.pure (.ok prevHover?)
      | .ok none =>
        Server.RequestM.checkCancelled
        return Server.ServerTask.pure (.ok prevHover?)
      | .ok (some hover) =>
        Server.RequestM.checkCancelled
        if ← rc.cancelTk.wasCancelledByEdit then
          return Server.ServerTask.pure (.ok prevHover?)
        if ← slot.retired.get then
          return Server.ServerTask.pure (.ok prevHover?)
        let some stillActive ← slot.activeRef.get
          | return Server.ServerTask.pure (.ok prevHover?)
        unless stillActive.generation == active.generation do
          return Server.ServerTask.pure (.ok prevHover?)
        let some md := Internal.hoverMarkdown? hover
          | return Server.ServerTask.pure (.ok prevHover?)
        return Server.ServerTask.pure (.ok (some {
          contents := { kind := .markdown, value := md }
          range? := none }))

initialize
  Server.chainLspRequestHandler "textDocument/hover"
    Lsp.HoverParams (Option Lsp.Hover) handleLiveHover

end VersoRosetta
