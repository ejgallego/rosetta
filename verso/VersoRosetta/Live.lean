/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import VersoRosetta.Live.Session
import all VersoRosetta.Live.Session
public import VersoRosetta.Live.Hover
public import VersoRosetta.Editor

namespace VersoRosetta
open Lean Lean.Elab Rosetta

private def projectGeneratedErrors {m : Type → Type} [Monad m] [MonadLog m] [AddMessageContext m]
    [MonadOptions m] (context : String) (errors : Array Lsp.Diagnostic) (fallbackRef : Syntax) : m Unit := do
  for diagnostic in errors do
    let msg := sanitizeDiagnosticText diagnostic.message
    Lean.logAt fallbackRef (MessageData.ofFormat (.text s!"[rosetta:{context}] {msg}")) .error

private inductive DeferredLiveItem where
  | request (request : Request)
  | excerpt (excerpt : SourceExcerptRequest) (addHover : Bool)

private def DeferredLiveItem.context : DeferredLiveItem → String
  | .request r => r.context
  | .excerpt e _ => e.context

private structure DeferredLiveProjection where
  item : DeferredLiveItem
  fallbackRef : Syntax
  sourceIndex? : Option EditorSourceIndex
  checkProfile? : Option (ContextProfile → Except String Unit)
  registrationId : Nat
  originCancelTk? : Option IO.CancelToken

private initialize deferredLiveExt : EnvExtension (List (Array DeferredLiveProjection)) ←
  registerEnvExtension (pure []) (asyncMode := .local)

private def collectCoreCancels (origin? current? : Option IO.CancelToken) : Array IO.CancelToken :=
  match origin?, current? with
  | none, none => #[]
  | some tk, none | none, some tk => #[tk]
  | some origin, some current => #[origin, current]

/-- Record `excerpt`'s identity with no live snapshot (clearing any stale
snapshot for the exact same `SourceExcerptRequest`) while never erasing an entry
belonging to a different conflicting request. -/
private def clearLiveSourceExcerptSnapshot {m : Type → Type} [Monad m] [MonadEnv m]
    (excerpt : SourceExcerptRequest) : m Unit :=
  modifyEnv fun env =>
    let map := SessionPrivate.liveSourceExcerptsExt.getState env
    match map[excerpt.key]? with
    | some existing =>
      if existing.request == excerpt then
        SessionPrivate.liveSourceExcerptsExt.setState env
          (map.insert excerpt.key { request := excerpt, snapshot? := none })
      else env
    | none =>
      SessionPrivate.liveSourceExcerptsExt.setState env
        (map.insert excerpt.key { request := excerpt, snapshot? := none })

private def transitionExcerptPrefixState (registrationId : Nat)
    (prevState : SessionPrivate.LivePrefixState) (langId? : Option String)
    (overlayReleased failedStartup : Bool) : SessionPrivate.LivePrefixState :=
  let langChanged := match langId? with
    | some lang => prevState.languageId?.any (· != lang)
    | none => false
  { registrationId
    languageId? := langId? <|> prevState.languageId?
    analysisId? := if failedStartup || overlayReleased || langChanged then none else prevState.analysisId?
    requests := if langChanged then #[] else prevState.requests
    generatedErrors := if langChanged then #[] else prevState.generatedErrors
    startupFailed := failedStartup }

private def prevPrefixState (env : Environment) (context : String)
    (registered : SessionPrivate.RegisteredLiveContext) : SessionPrivate.LivePrefixState :=
  match (SessionPrivate.livePrefixExt.getState env)[context]? with
  | some st =>
    if st.registrationId == registered.registrationId then st
    else { registrationId := registered.registrationId }
  | none => { registrationId := registered.registrationId }

private def tryEnqueueDeferred {m : Type → Type} [Monad m] [MonadEnv m]
    [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (item : DeferredLiveItem) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex)
    (checkProfile? : Option (ContextProfile → Except String Unit)) : m Bool := do
  let env ← getEnv
  match deferredLiveExt.getState env with
  | top :: tail =>
    let some registered := (SessionPrivate.liveContextsExt.getState env)[item.context]? | return true
    let originCancelTk? := (← readThe Core.Context).cancelTk?
    if ← SessionPrivate.isAnyCancelled (collectCoreCancels originCancelTk? none) then return true
    let entry : DeferredLiveProjection := {
      item, fallbackRef, sourceIndex?, checkProfile?
      registrationId := registered.registrationId
      originCancelTk? }
    modifyEnv fun env =>
      deferredLiveExt.setState env (top.push entry :: tail)
    return true
  | [] => return false

private def projectLiveSourceExcerptNow {m : Type → Type} [Monad m] [MonadEnv m] [MonadFileMap m]
    [MonadInfoTree m] [MonadLog m] [AddMessageContext m] [MonadOptions m]
    [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (excerpt : SourceExcerptRequest) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none)
    (addHover : Bool := true)
    (originCancelTk? : Option IO.CancelToken := none) : m Unit := do
  let env ← getEnv
  let some registered := (SessionPrivate.liveContextsExt.getState env)[excerpt.context]? | return ()
  let coreCancels := collectCoreCancels originCancelTk? (← readThe Core.Context).cancelTk?
  let isCancelledNow : BaseIO Bool := SessionPrivate.isAnyCancelled coreCancels
  if ← isCancelledNow then return ()
  if let some existing := (SessionPrivate.liveSourceExcerptsExt.getState env)[excerpt.key]? then
    if existing.request != excerpt then
      Lean.logWarningAt fallbackRef s!"[rosetta:{excerpt.context}] conflicting source excerpt identity: {excerpt.key}"
      return ()
  let prevState := prevPrefixState env excerpt.context registered
  match ← (SessionPrivate.analyzeLiveExcerpt excerpt.context registered prevState excerpt coreCancels checkProfile? : BaseIO _) with
  | .cancelled => return ()
  | .latched =>
    if ← isCancelledNow then return ()
    clearLiveSourceExcerptSnapshot excerpt
  | .profileRejected msg =>
    if ← isCancelledNow then return ()
    clearLiveSourceExcerptSnapshot excerpt
    Lean.logWarningAt fallbackRef s!"[rosetta:{excerpt.context}] {msg}"
  | .failed err failedCmd? langId? overlayReleased =>
    let cancelled ← isCancelledNow
    let failedStartup := failedCmd?.isSome
    if !cancelled then
      clearLiveSourceExcerptSnapshot excerpt
      if failedStartup || overlayReleased then
        let updated := transitionExcerptPrefixState registered.registrationId prevState
          langId? overlayReleased failedStartup
        modifyEnv fun env =>
          SessionPrivate.livePrefixExt.setState env ((SessionPrivate.livePrefixExt.getState env).insert excerpt.context updated)
    if !cancelled || err matches .cleanup .. then
      let detail := match failedCmd? with
        | some cmd => s!"could not start '{cmd}': {err}"
        | none => s!"{err}"
      Lean.logWarningAt fallbackRef s!"[rosetta:{excerpt.context}] live source excerpt failed: {detail}"
  | .ok captured langId overlayReleased =>
    if ← isCancelledNow then return ()
    let updated := transitionExcerptPrefixState registered.registrationId prevState
      (some langId) overlayReleased false
    modifyEnv fun env =>
      let env := SessionPrivate.livePrefixExt.setState env
        ((SessionPrivate.livePrefixExt.getState env).insert excerpt.context updated)
      SessionPrivate.liveSourceExcerptsExt.setState env
        ((SessionPrivate.liveSourceExcerptsExt.getState env).insert captured.key
          { request := excerpt, snapshot? := some captured })
    projectSourceSnapshotToEditor excerpt.context captured.snapshot fallbackRef sourceIndex? addHover

private def projectLiveRequestNow {m : Type → Type} [Monad m] [MonadEnv m] [MonadFileMap m]
    [MonadInfoTree m] [MonadLog m] [AddMessageContext m] [MonadOptions m]
    [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (request : Request) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none)
    (originCancelTk? : Option IO.CancelToken := none) : m Unit := do
  let env ← getEnv
  let some registered := (SessionPrivate.liveContextsExt.getState env)[request.context]? | return ()
  let coreCancels := collectCoreCancels originCancelTk? (← readThe Core.Context).cancelTk?
  let isCancelledNow : BaseIO Bool := SessionPrivate.isAnyCancelled coreCancels
  if ← isCancelledNow then return ()
  let prevState := prevPrefixState env request.context registered
  match ← (SessionPrivate.analyzeLivePrefix request.context registered prevState request coreCancels checkProfile? : BaseIO _) with
  | .cancelled => return ()
  | .failed err failedCmd? prefixMeta? =>
    let cancelled ← isCancelledNow
    let failedStartup := failedCmd?.isSome
    if !cancelled then
      if let some prefixMeta := prefixMeta? then
        if !prefixMeta.isDuplicate || failedStartup || prefixMeta.resetGenErrors then
          let updated : SessionPrivate.LivePrefixState := {
            registrationId := registered.registrationId
            languageId? := some prefixMeta.languageId
            analysisId? := none
            requests := prefixMeta.requests
            generatedErrors := if prefixMeta.resetGenErrors then #[] else prevState.generatedErrors
            startupFailed := failedStartup }
          modifyEnv fun env =>
            SessionPrivate.livePrefixExt.setState env ((SessionPrivate.livePrefixExt.getState env).insert request.context updated)
    if !cancelled || err matches .cleanup .. then
      let detail := match failedCmd? with
        | some cmd => s!"could not start '{cmd}': {err}"
        | none => s!"{err}"
      Lean.logWarningAt fallbackRef s!"[rosetta:{request.context}] live analysis failed: {detail}"
  | .latched requests isDuplicate =>
    if ← isCancelledNow then return ()
    unless isDuplicate do
      let updated := { prevState with requests }
      modifyEnv fun env =>
        SessionPrivate.livePrefixExt.setState env ((SessionPrivate.livePrefixExt.getState env).insert request.context updated)
  | .conflict key =>
    if ← isCancelledNow then return ()
    Lean.logWarningAt fallbackRef s!"[rosetta:{request.context}] conflicting request identity: {key}"
  | .profileRejected msg =>
    if ← isCancelledNow then return ()
    Lean.logWarningAt fallbackRef s!"[rosetta:{request.context}] {msg}"
  | .ok result prefixMeta =>
    if ← isCancelledNow then return ()
    let prevGenErrorJson := if prefixMeta.resetGenErrors then #[] else prevState.generatedErrors
    let newGenErrors := result.generatedErrors.filter fun d => !prevGenErrorJson.contains (toJson d)
    let allGenErrorJson := result.generatedErrors.map toJson
    let updated : SessionPrivate.LivePrefixState := {
      registrationId := registered.registrationId
      languageId? := some prefixMeta.languageId
      analysisId? := some result.analysisId
      requests := prefixMeta.requests
      generatedErrors := allGenErrorJson
      startupFailed := false }
    modifyEnv fun env =>
      SessionPrivate.livePrefixExt.setState env ((SessionPrivate.livePrefixExt.getState env).insert request.context updated)
    if !newGenErrors.isEmpty then
      projectGeneratedErrors request.context newGenErrors fallbackRef
    if let some snapshot := result.snapshot? then
      projectSnapshotToEditor request snapshot fallbackRef sourceIndex?

public section

/-- Enable live Rosetta analysis of `lspCode`, `lspRef` and source excerpts against
registered prover sessions while editing inside the Lean LSP server
(`Elab.inServer = true`). Always inert during batch builds (`lake build`). -/
register_option rosetta.live : Bool := {
  defValue := false
  descr := "Analyze lspCode, lspRef and source excerpts with registered Rosetta prover sessions while editing in the Lean server."
}

/-- If `rosetta.live` and `Elab.inServer` are enabled and a live provider is
registered for `request.context`, analyze the document's request prefix up to
`request` in a persistent warm Rosetta session and project `request`'s
diagnostics, hovers, and semantic tokens onto Lean's `MessageLog`, Verso's
`CustomHover` `InfoTree`, and the chained LSP semantic-token and on-demand
hover handlers. Inside `withDeferredLiveProjections`, records the projection in
authored order without running prover work until the outermost transactional
scope commits. When `checkProfile?` is supplied, it runs after resolving the
profile and before client startup, prefix-cache lookup, or prefix recording;
returning `.error msg` logs a warning at `fallbackRef` and returns early.
Switching languages (e.g., via `registerLiveContext` / `registerLiveProfile`)
resets the accumulated prefix for `request.context` so requests from different
languages are never mixed. Never fails document elaboration:
cancellations return silently and other server errors emit a warning at
`fallbackRef`. -/
@[nospecialize]
def projectLiveRequest {m : Type → Type} [Monad m] [MonadEnv m] [MonadFileMap m]
    [MonadInfoTree m] [MonadLog m] [AddMessageContext m] [MonadOptions m]
    [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (request : Request) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none) : m Unit := do
  let opts ← getOptions
  unless rosetta.live.get opts && Elab.inServer.get opts do return ()
  if ← tryEnqueueDeferred (.request request) fallbackRef sourceIndex? checkProfile? then return ()
  projectLiveRequestNow request fallbackRef sourceIndex? checkProfile?

/-- If `rosetta.live` and `Elab.inServer` are enabled and a live provider is
registered for `excerpt.context`, re-capture `excerpt` directly against the
persistent warm Rosetta session (freshness is the last capture; no persistent
excerpt cache is maintained across projections, and editing external files alone
does not trigger Lean re-elaboration—re-elaboration or explicit reprojection is
required to refresh). Records the captured `SourceExcerptSnapshot` in `env` for
read-only editor/Infoview consumers (`liveSourceExcerpt? env excerpt`) and
projects its bounded sanitized diagnostics (errors prioritized stably before
warnings and informational messages) and optional excerpt hover preview onto
`fallbackRef`. Pass a reusable `EditorSourceIndex` when projecting multiple
directives in the same buffer.

Conflicting requests sharing `excerpt.key` with a different context or target
emit a warning without running the prover or overwriting/erasing the earlier
entry; repeated identical placements are allowed. If the excerpt target (or a
`.definition` probe on a static-overlay profile, which reuses the profile's
overlay URI even when the resolved definition is external) collides with the
warm overlay for `excerpt.context`, the held overlay is released so on-demand
code-block hovers safely fall back until a subsequent `projectLiveRequest`
re-establishes the overlay (register separate contexts when continuous code
hovers alongside `.definition` excerpts are important). Inside
`withDeferredLiveProjections`, enqueues the excerpt in authored order alongside
`projectLiveRequest` calls and flushes only on outermost commit. Never fails
document elaboration: cancellations return silently and other errors clear any
stale snapshot for the exact same `excerpt` and emit a warning at
`fallbackRef`. -/
@[nospecialize]
def projectLiveSourceExcerpt {m : Type → Type} [Monad m] [MonadEnv m] [MonadFileMap m]
    [MonadInfoTree m] [MonadLog m] [AddMessageContext m] [MonadOptions m]
    [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (excerpt : SourceExcerptRequest) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none)
    (addHover : Bool := true) : m Unit := do
  let opts ← getOptions
  unless rosetta.live.get opts && Elab.inServer.get opts do return ()
  if ← tryEnqueueDeferred (.excerpt excerpt addHover) fallbackRef sourceIndex? checkProfile? then return ()
  projectLiveSourceExcerptNow excerpt fallbackRef sourceIndex? checkProfile? addHover

/-- Run `action` inside a transactional live-projection scope. Inert (no-op
wrapper) unless both `rosetta.live` and `Elab.inServer` are enabled. While
active, calls to `projectLiveRequest` and `projectLiveSourceExcerpt` (including
`lspCode`, `lspRef`, and `projectLivePendingRequest`) skip unregistered or
already-cancelled contexts and otherwise enqueue projections in authored order —
capturing the active registration revision and originating
`Core.Context.cancelTk?` — without touching `livePrefixExt` or starting a
prover. Scopes nest cleanly: committing (`some _`) an inner scope appends its
queued entries to the outer scope, and only committing the outermost scope
flushes queued projections in exact authored order (honoring both originating
and flush-time cancellation tokens). Re-registering a context via
`registerLiveContext` inside a deferred scope discards earlier still-queued
entries for that context (even if same-language), while preserving
already-analyzed same-language prefixes from before the scope. Rolling back
(`none`) or exiting `action` via any exception (including `CoreM` resource
limits and interrupts) restores any outer queue via `try`/`finally` and discards
the scope's queued entries with zero prover work (once outer flushing begins,
earlier flushed LSP writes cannot roll back). Callers restoring an
`Environment` savepoint inside `action` must capture it within the active scope
and must not restore an inner savepoint after `withDeferredLiveProjections`
returns (violating this contract fails silently by leaving subsequent
projections queued and unflushed). -/
@[nospecialize]
def withDeferredLiveProjections
    {m : Type → Type} {α : Type} [Monad m] [MonadEnv m] [MonadFileMap m] [MonadInfoTree m]
    [MonadLog m] [AddMessageContext m] [MonadOptions m] [MonadReaderOf Core.Context m]
    [MonadLiftT BaseIO m] [MonadFinally m]
    (action : m (Option α)) : m (Option α) := do
  let opts ← getOptions
  unless rosetta.live.get opts && Elab.inServer.get opts do
    return ← action
  let outerStack := deferredLiveExt.getState (← getEnv)
  modifyEnv fun env => deferredLiveExt.setState env (#[] :: outerStack)
  let (result, queued) ← try
      let result ← action
      let queued := (deferredLiveExt.getState (← getEnv)).head?.getD #[]
      pure (result, queued)
    finally
      modifyEnv fun env => deferredLiveExt.setState env outerStack
  match result with
  | some value =>
    match outerStack with
    | outerTop :: outerTail =>
      modifyEnv fun env =>
        deferredLiveExt.setState env ((outerTop ++ queued) :: outerTail)
    | [] =>
      for entry in queued do
        let env ← getEnv
        if let some registered := (SessionPrivate.liveContextsExt.getState env)[entry.item.context]? then
          if registered.registrationId == entry.registrationId then
            match entry.item with
            | .request request =>
              projectLiveRequestNow request entry.fallbackRef entry.sourceIndex? entry.checkProfile?
                entry.originCancelTk?
            | .excerpt excerpt addHover =>
              projectLiveSourceExcerptNow excerpt entry.fallbackRef entry.sourceIndex? entry.checkProfile?
                addHover entry.originCancelTk?
    return some value
  | none =>
    return none

end

end VersoRosetta
