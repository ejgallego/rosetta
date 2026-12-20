/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import VersoRosetta.Live.Session
import all VersoRosetta.Live.Session
import VersoRosetta.Live.Hover
public import VersoRosetta.Editor

namespace VersoRosetta
open Lean Lean.Elab Rosetta

private def projectGeneratedErrors {m : Type → Type} [Monad m] [MonadLog m] [AddMessageContext m]
    [MonadOptions m] (context : String) (errors : Array Lsp.Diagnostic) (fallbackRef : Syntax) : m Unit := do
  for diagnostic in errors do
    let msg := sanitizeDiagnosticText diagnostic.message
    Lean.logAt fallbackRef (MessageData.ofFormat (.text s!"[rosetta:{context}] {msg}")) .error

private structure DeferredLiveProjection where
  request : Request
  fallbackRef : Syntax
  sourceIndex? : Option EditorSourceIndex
  checkProfile? : Option (ContextProfile → Except String Unit)
  registrationId : Nat
  originCancelTk? : Option IO.CancelToken

private structure DeferredScope where
  scopeId : Nat
  alive : IO.Ref Bool
  entries : Array DeferredLiveProjection

private initialize deferredLiveExt : EnvExtension (List DeferredScope) ←
  registerEnvExtension (pure []) (asyncMode := .local)

private def liveDeferredStack (stack : List DeferredScope) : BaseIO (List DeferredScope) := do
  let mut rest := stack
  while true do
    match rest with
    | [] => return []
    | top :: tail =>
      if ← top.alive.get then return rest
      rest := tail
  return []

private def collectCoreCancels (origin? current? : Option IO.CancelToken) : Array IO.CancelToken :=
  match origin?, current? with
  | none, none => #[]
  | some tk, none | none, some tk => #[tk]
  | some origin, some current => #[origin, current]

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
  let isCancelledNow : BaseIO Bool := SessionPrivate.isAnyCancelled coreCancels registered.config.options.cancel?
  if ← isCancelledNow then return ()
  let prevState : SessionPrivate.LivePrefixState :=
    match (SessionPrivate.livePrefixExt.getState env)[request.context]? with
    | some st => if st.registrationId == registered.registrationId then st else { registrationId := registered.registrationId }
    | none => { registrationId := registered.registrationId }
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

/-- Enable live Rosetta analysis of `lspCode` and `lspRef` blocks against
registered prover sessions while editing inside the Lean LSP server
(`Elab.inServer = true`). Always inert during batch builds (`lake build`). -/
register_option rosetta.live : Bool := {
  defValue := false
  descr := "Analyze lspCode and lspRef blocks live against registered Rosetta prover sessions while editing in the Lean server."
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
Switching languages (either via `registerLiveContext` or dynamically in
`resolve`) resets the accumulated prefix for `request.context` so requests from
different languages are never mixed. Never fails document elaboration:
cancellations return silently and other server errors emit a warning at
`fallbackRef`. -/
def projectLiveRequest {m : Type → Type} [Monad m] [MonadEnv m] [MonadFileMap m]
    [MonadInfoTree m] [MonadLog m] [AddMessageContext m] [MonadOptions m]
    [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (request : Request) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none) : m Unit := do
  let opts ← getOptions
  unless rosetta.live.get opts && Elab.inServer.get opts do return ()
  let env ← getEnv
  match ← (liveDeferredStack (deferredLiveExt.getState env) : BaseIO _) with
  | top :: tail =>
    let some registered := (SessionPrivate.liveContextsExt.getState env)[request.context]? | return ()
    let originCancelTk? := (← readThe Core.Context).cancelTk?
    let coreCancels := collectCoreCancels originCancelTk? none
    if ← SessionPrivate.isAnyCancelled coreCancels registered.config.options.cancel? then return ()
    let item : DeferredLiveProjection := {
      request, fallbackRef, sourceIndex?, checkProfile?
      registrationId := registered.registrationId
      originCancelTk? }
    modifyEnv fun env =>
      deferredLiveExt.setState env ({ top with entries := top.entries.push item } :: tail)
    return ()
  | [] =>
    projectLiveRequestNow request fallbackRef sourceIndex? checkProfile?

/-- Run `action` inside a transactional live-projection scope. Inert (no-op
wrapper) unless both `rosetta.live` and `Elab.inServer` are enabled. While
active, calls to `projectLiveRequest` (including `lspCode`, `lspRef`, and
`projectLivePendingRequest`) skip unregistered or already-cancelled contexts and
otherwise enqueue projections in authored order — capturing the active
registration revision and originating `Core.Context.cancelTk?` — without
touching `livePrefixExt` or starting a prover. Scopes nest cleanly: committing
(`some _`) an inner scope appends its queued entries to the outer scope, and
only committing the outermost scope flushes queued projections in exact authored
order (honoring both originating and flush-time cancellation tokens).
Re-registering a context via `registerLiveContext` inside a deferred scope
discards earlier still-queued entries for that context (even if same-language),
while preserving already-analyzed same-language prefixes from before the scope.
Rolling back (`none`) or exiting `action` via any exception (including `CoreM`
resource limits and interrupts) restores any outer queue via `try`/`finally` and
discards the scope's queued entries with zero prover work (once outer flushing
begins, earlier flushed LSP writes cannot roll back). Because the queue lives in
a branch-local `EnvExtension` stack of liveness-tracked frames, any environment
savepoint restored before projecting further inside `action` must be taken inside
the active transaction; restoring a completed inner scope's savepoint skips dead
frames to reach the nearest enclosing live transaction (or runs directly once no
live transaction remains). -/
def withDeferredLiveProjections
    {m : Type → Type} {α : Type} [Monad m] [MonadEnv m] [MonadFileMap m] [MonadInfoTree m]
    [MonadLog m] [AddMessageContext m] [MonadOptions m] [MonadReaderOf Core.Context m]
    [MonadLiftT BaseIO m] [MonadFinally m]
    (action : m (Option α)) : m (Option α) := do
  let opts ← getOptions
  unless rosetta.live.get opts && Elab.inServer.get opts do
    return ← action
  let outerStack ← (liveDeferredStack (deferredLiveExt.getState (← getEnv)) : BaseIO _)
  let scopeId ← (SessionPrivate.allocGeneration : BaseIO Nat)
  let alive ← (IO.mkRef true : BaseIO (IO.Ref Bool))
  modifyEnv fun env => deferredLiveExt.setState env ({ scopeId, alive, entries := #[] } :: outerStack)
  let (result, queued, endParentStack) ← try
      let result ← action
      let liveNow ← (liveDeferredStack (deferredLiveExt.getState (← getEnv)) : BaseIO _)
      let (queued, endParentStack) := match liveNow with
        | top :: tail =>
          if top.scopeId == scopeId then (top.entries, tail)
          else (#[], liveNow)
        | [] => (#[], [])
      pure (result, queued, endParentStack)
    finally
      (alive.set false : BaseIO Unit)
      modifyEnv fun env => deferredLiveExt.setState env outerStack
  match result with
  | some value =>
    match outerStack with
    | outerTop :: outerTail =>
      let (targetTop, targetTail) := match endParentStack with
        | parentTop :: parentTail =>
          if outerStack.any (·.scopeId == parentTop.scopeId) then (parentTop, parentTail)
          else (outerTop, outerTail)
        | [] => (outerTop, outerTail)
      modifyEnv fun env =>
        deferredLiveExt.setState env ({ targetTop with entries := targetTop.entries ++ queued } :: targetTail)
    | [] =>
      for item in queued do
        let env ← getEnv
        if let some registered := (SessionPrivate.liveContextsExt.getState env)[item.request.context]? then
          if registered.registrationId == item.registrationId then
            projectLiveRequestNow item.request item.fallbackRef item.sourceIndex? item.checkProfile?
              item.originCancelTk?
    return some value
  | none =>
    return none

end

end VersoRosetta
