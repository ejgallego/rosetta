/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import Rosetta
import VersoRosetta.Editor

namespace VersoRosetta
open Lean Lean.Elab Rosetta

/-- Enable live Rosetta analysis of `lspCode` and `lspRef` blocks against
registered prover sessions while editing inside the Lean LSP server
(`Elab.inServer = true`). Always inert during batch builds (`lake build`). -/
register_option rosetta.live : Bool := {
  defValue := false
  descr := "Analyze lspCode and lspRef blocks live against registered Rosetta prover sessions while editing in the Lean server."
}

/-- Live analysis provider for one Rosetta context key while editing in the
Lean server (`rosetta.live = true` and `Elab.inServer = true`). `resolve`
returns the `ContextProfile` together with its optional cache partition key
from a single read of any dynamic provider inputs (`some key` partitions the
prefix cache by `key`; `none` disables memoization). -/
structure LiveContextConfig where
  resolve : EIO ClientError (ContextProfile × Option String)
  options : AnalysisOptions := {}

/-- Construct a `LiveContextConfig` for a profile with a fixed cache partition
key (memoized by registration, canonical `ClientConfig`, language, provenance,
and ordered prefix). -/
def LiveContextConfig.ofProfile (profile : EIO ClientError ContextProfile)
    (options : AnalysisOptions := {}) : LiveContextConfig :=
  { resolve := do return (← profile, some ""), options }

private structure RegisteredLiveContext where
  registrationId : Nat
  config : LiveContextConfig

private initialize nextRegistrationId : Std.Mutex Nat ← Std.Mutex.new 0

private initialize liveContextsExt : EnvExtension (Std.HashMap String RegisteredLiveContext) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

private initialize livePrefixExt : EnvExtension (Std.HashMap String (Array Request × Array Json × Bool)) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Register a live Rosetta prover profile for `context` in the current
document environment (non-persistent; never written to `.olean` files).
Re-registering bumps the context revision so edited preambles, overlays, or
options invalidate cached snapshots automatically and resets any latched
startup failure for `context`. -/
def registerLiveContext {m : Type → Type} [Monad m] [MonadEnv m] [MonadLiftT BaseIO m]
    (context : String) (config : LiveContextConfig) : m Unit := do
  let registrationId ← (nextRegistrationId.atomically do
    let id ← get
    set (id + 1)
    return id : BaseIO Nat)
  modifyEnv fun env =>
    let env := liveContextsExt.setState env <|
      (liveContextsExt.getState env).insert context { registrationId, config }
    match (livePrefixExt.getState env)[context]? with
    | some (reqs, genErrs, true) =>
      livePrefixExt.setState env <| (livePrefixExt.getState env).insert context (reqs, genErrs, false)
    | _ => env

/-- Convenience wrapper over `registerLiveContext` for static prover profiles:
passes `context` to `mkProfile` lazily so the context key is written only once. -/
def registerLiveProfile {m : Type → Type} [Monad m] [MonadEnv m] [MonadLiftT BaseIO m]
    (context : String) (mkProfile : String → EIO ClientError ContextProfile)
    (options : AnalysisOptions := {}) : m Unit :=
  registerLiveContext context (LiveContextConfig.ofProfile (mkProfile context) options)

private structure PrefixItem where
  key : String
  kind : RequestKind
  text : String
deriving BEq, Hashable

private structure PrefixCacheKey where
  providerKey : String
  languageId : String
  provenance : String
  maxQueriesPerCodeBlock : Nat
  queryTokenTypes : Array String
  focusKey : String
  items : Array PrefixItem
deriving BEq, Hashable, Inhabited

private structure CachedPrefix where
  snapshot? : Option RequestSnapshot
  generatedErrors : Array Lsp.Diagnostic
deriving Inhabited

private def maxPrefixCacheEntries : Nat := 256

private structure LiveSessionState where
  registrationId : Nat
  client : Client
  ownedRef : IO.Ref (Option OwnedDocument)
  cache : Std.HashMap PrefixCacheKey CachedPrefix := {}
  cacheOrder : Array PrefixCacheKey := #[]

private structure SessionSlot where
  inUse : Std.Mutex Bool
  released : Std.Condvar
  retired : IO.Ref Bool
  stateRef : IO.Ref (Option LiveSessionState)

private initialize liveSessionSlots : Std.Mutex (Std.HashMap String SessionSlot) ←
  Std.Mutex.new {}

private def getOrCreateSlot (context : String) : BaseIO SessionSlot :=
  liveSessionSlots.atomically do
    let map ← get
    if let some slot := map[context]? then
      return slot
    let slot : SessionSlot := {
      inUse := ← Std.Mutex.new false
      released := ← Std.Condvar.new
      retired := ← IO.mkRef false
      stateRef := ← IO.mkRef none }
    set (map.insert context slot)
    return slot

private def isEitherCancelled (coreCancel? : Option IO.CancelToken)
    (userCancel? : Option Std.CancellationToken) : BaseIO Bool := do
  if let some tk := coreCancel? then
    if ← tk.isSet then return true
  if let some u := userCancel? then
    if ← u.isCancelled then return true
  return false

private def tryAcquireSlot (slot : SessionSlot) : BaseIO Bool :=
  slot.inUse.atomically do
    if ← get then return false
    set true
    return true

private def releaseSlot (slot : SessionSlot) : BaseIO Unit :=
  slot.inUse.atomically do
    set false
    slot.released.notifyAll

private def acquireSlotBlocking (slot : SessionSlot) : BaseIO Unit :=
  slot.inUse.atomicallyOnce slot.released (return !(← get)) (set true)

private def acquireSlot (slot : SessionSlot) (coreCancel? : Option IO.CancelToken)
    (userCancel? : Option Std.CancellationToken) : EIO ClientError Unit := do
  if ← isEitherCancelled coreCancel? userCancel? then
    throw <| ClientError.cancelled "analysis"
  if ← tryAcquireSlot slot then return ()
  if coreCancel?.isNone && userCancel?.isNone then
    acquireSlotBlocking slot
  else
    -- Check both original cancellation sources directly (avoiding worker-pool-dispatched
    -- `Selectable.one` / `CancellationToken.wait`) so `-j1` cancellation always completes
    -- before slot release regardless of which token fires.
    repeat
      IO.sleep 5
      if ← isEitherCancelled coreCancel? userCancel? then
        throw <| ClientError.cancelled "analysis"
      if ← tryAcquireSlot slot then return ()

private def withSlotLock (slot : SessionSlot) (coreCancel? : Option IO.CancelToken)
    (userCancel? : Option Std.CancellationToken)
    (action : EIO ClientError α) : EIO ClientError α := do
  acquireSlot slot coreCancel? userCancel?
  try action
  finally releaseSlot slot

private def retireAndCloseSlot (slot : SessionSlot) : BaseIO (Option CloseReport) := do
  acquireSlotBlocking slot
  try
    slot.retired.set true
    if let some state ← slot.stateRef.get then
      slot.stateRef.set none
      return some (← state.client.close)
    return none
  finally
    releaseSlot slot

/-- Close and retire the persistent live Rosetta session for `context`, if open,
returning its `CloseReport` so teardown failures remain observable. Detaches the
current slot from the pool before retiring it, so a concurrent call for `context`
allocates a fresh slot rather than sharing the retiring session. -/
def closeLiveSession (context : String) : BaseIO (Option CloseReport) := do
  let slot? ← liveSessionSlots.atomically do
    let map ← get
    let slot? := map[context]?
    set (map.erase context)
    return slot?
  match slot? with
  | some slot => retireAndCloseSlot slot
  | none => return none

/-- Close and retire all persistent live Rosetta sessions currently registered in
this process, returning each closed session's context name and `CloseReport`.
Detaches existing slots before retiring them. -/
def closeLiveSessions : BaseIO (Array (String × CloseReport)) := do
  let entries ← liveSessionSlots.atomically do
    let map ← get
    set ({} : Std.HashMap String SessionSlot)
    return map.toArray
  let mut reports := #[]
  for (context, slot) in entries do
    if let some report ← retireAndCloseSlot slot then
      reports := reports.push (context, report)
  return reports

private def cacheInsert (state : LiveSessionState) (key : PrefixCacheKey) (value : CachedPrefix) :
    LiveSessionState :=
  if state.cache.contains key then
    { state with cache := state.cache.insert key value }
  else if state.cacheOrder.size ≥ maxPrefixCacheEntries then
    let evicted := state.cacheOrder[0]!
    let order := (state.cacheOrder.extract 1 state.cacheOrder.size).push key
    let cache := (state.cache.erase evicted).insert key value
    { state with cache, cacheOrder := order }
  else
    { state with cache := state.cache.insert key value, cacheOrder := state.cacheOrder.push key }

private def closeSlotState (slot : SessionSlot) (state : LiveSessionState)
    (cause? : Option ClientError := none) : EIO ClientError Unit := do
  slot.stateRef.set none
  let report ← state.client.close
  unless report.complete do
    throw <| ClientError.cleanup report cause?

private def startFreshState (registrationId : Nat) (profile : ContextProfile)
    (cancel? : Option Std.CancellationToken) (startupFailedRef : IO.Ref (Option String)) :
    EIO ClientError LiveSessionState := do
  match ← (Client.start profile.client cancel?).toBaseIO with
  | .ok client =>
    let ownedRef ← IO.mkRef none
    return { registrationId, client, ownedRef }
  | .error err =>
    unless err matches .cancelled _ do
      startupFailedRef.set (some profile.client.command)
    throw err

private def isRestartableError : ClientError → Bool
  | .disconnected | .closed | .staleDocument .. => true
  | _ => false

private def withCancelBridge (coreCancel? : Option IO.CancelToken)
    (userCancel? : Option Std.CancellationToken)
    (action : Option Std.CancellationToken → EIO ClientError α) : EIO ClientError α := do
  match coreCancel?, userCancel? with
  | none, _ => action userCancel?
  | some coreTk, none =>
    if ← coreTk.isSet then
      throw <| ClientError.cancelled "analysis"
    let combined ← Std.CancellationToken.new
    coreTk.onSet combined.cancel
    action (some combined)
  | some coreTk, some u =>
    if (← coreTk.isSet) || (← u.isCancelled) then
      throw <| ClientError.cancelled "analysis"
    let combined ← Std.CancellationToken.new
    coreTk.onSet combined.cancel
    let done ← IO.mkRef false
    -- Use a dedicated thread rather than `Selectable.one` (which dispatches via the
    -- default worker pool) so user cancellation still propagates mid-flight under `-j1`.
    let bridgeTask ← IO.asTask (prio := .dedicated) do
      repeat
        if ← u.isCancelled then
          combined.cancel
          break
        if ← done.get then break
        IO.sleep 5
    try action (some combined)
    finally
      done.set true
      discard <| IO.wait bridgeTask

private def validateProfileInSlot (context : String) (registered : RegisteredLiveContext)
    (coreCancel? : Option IO.CancelToken) (checkProfile : ContextProfile → Except String Unit) :
    EIO ClientError (Except String Unit) := do
  let userCancel? := registered.config.options.cancel?
  let checkCancelledNow : EIO ClientError Unit := do
    if ← isEitherCancelled coreCancel? userCancel? then
      throw <| ClientError.cancelled "analysis"
  repeat
    checkCancelledNow
    let slot ← getOrCreateSlot context
    let outcome ← withSlotLock slot coreCancel? userCancel? do
      if ← slot.retired.get then
        return none
      checkCancelledNow
      let (profile, _) ← registered.config.resolve
      checkCancelledNow
      unless profile.key == context do
        throw <| ClientError.invalidInput
          s!"live profile key '{profile.key}' does not match registered context '{context}'"
      match checkProfile profile with
      | .ok () =>
        checkCancelledNow
        return some (.ok ())
      | .error msg =>
        checkCancelledNow
        return some (.error msg)
    if let some res := outcome then
      return res
  throw <| ClientError.protocol "unreachable live validation loop"

private def analyzeLivePrefix (context : String) (registered : RegisteredLiveContext)
    (requests : Array Request) (focusKey : String) (coreCancel? : Option IO.CancelToken)
    (startupFailedRef : IO.Ref (Option String)) (profileCheckedRef : IO.Ref Bool)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none) :
    EIO ClientError (Except String CachedPrefix) := do
  let options := registered.config.options
  let checkCancelledNow : EIO ClientError Unit := do
    if ← isEitherCancelled coreCancel? options.cancel? then
      throw <| ClientError.cancelled "analysis"
  repeat
    checkCancelledNow
    let slot ← getOrCreateSlot context
    let outcome ← withSlotLock slot coreCancel? options.cancel? do
      if ← slot.retired.get then
        return none
      checkCancelledNow
      let (profile, providerCacheKey?) ← registered.config.resolve
      checkCancelledNow
      unless profile.key == context do
        throw <| ClientError.invalidInput
          s!"live profile key '{profile.key}' does not match registered context '{context}'"
      if let some checkProfile := checkProfile? then
        match checkProfile profile with
        | .ok () => checkCancelledNow
        | .error msg =>
          checkCancelledNow
          return some (.error msg)
      checkCancelledNow
      profileCheckedRef.set true
      let cacheKey? : Option PrefixCacheKey := providerCacheKey?.map fun providerKey => {
        providerKey
        languageId := profile.languageId
        provenance := profile.provenance.compress
        maxQueriesPerCodeBlock := options.maxQueriesPerCodeBlock
        queryTokenTypes := options.queryTokenTypes
        focusKey
        items := requests.map fun r => ⟨r.key, r.kind, r.text⟩ }
      let existing? ← slot.stateRef.get
      let reusable? ← match existing? with
        | some existing =>
          if (← existing.client.isAlive) && (← existing.client.matchesConfig profile.client) then
            if existing.registrationId == registered.registrationId then
              checkCancelledNow
              if let some cacheKey := cacheKey? then
                if let some hit := existing.cache[cacheKey]? then
                  return some (.ok hit)
              pure (some existing)
            else
              pure (some { existing with
                registrationId := registered.registrationId
                cache := {}
                cacheOrder := #[] })
          else
            pure none
        | none => pure none
      -- Start the dual-token cancellation bridge only on the slow path (client startup
      -- or LSP analysis) so warm cache hits never spawn or join a polling thread.
      checkCancelledNow
      withCancelBridge coreCancel? options.cancel? fun cancel? => do
        let checkCancelledSlow : EIO ClientError Unit := do
          if ← isEitherCancelled coreCancel? options.cancel? then
            if let some tok := cancel? then tok.cancel
            throw <| ClientError.cancelled "analysis"
        let runOptions := { options with cancel?, includeDefinitions := false }
        let state ← match reusable? with
          | some state => pure state
          | none =>
            if let some existing := existing? then
              checkCancelledSlow
              closeSlotState slot existing
            checkCancelledSlow
            startFreshState registered.registrationId profile cancel? startupFailedRef
        slot.stateRef.set (some state)
        let runOnce (s : LiveSessionState) : EIO ClientError Bundle :=
          analyzeWithDocument s.client profile requests s.ownedRef runOptions (focusKey? := some focusKey)
        let (bundle, activeState) ← match ← (runOnce state).toBaseIO with
          | .ok b => pure (b, state)
          | .error err =>
            let alive ← state.client.isAlive
            if !alive || isRestartableError err then
              closeSlotState slot state (some err)
              if isRestartableError err then
                checkCancelledSlow
                let restarted ← startFreshState registered.registrationId profile cancel? startupFailedRef
                slot.stateRef.set (some restarted)
                match ← (runOnce restarted).toBaseIO with
                | .ok b => pure (b, restarted)
                | .error retryErr =>
                  if !(← restarted.client.isAlive) then
                    closeSlotState slot restarted (some retryErr)
                  throw retryErr
              else
                throw err
            else
              throw err
        let generatedErrors := match bundle.contexts[0]? with
          | some ctxObs => ctxObs.generatedDiagnostics.filter (·.severity? == some .error)
          | none => #[]
        let entry : CachedPrefix := {
          snapshot? := bundle.requests.find? (·.key == focusKey)
          generatedErrors }
        let updated := match cacheKey? with
          | some cacheKey => cacheInsert activeState cacheKey entry
          | none => activeState
        slot.stateRef.set (some updated)
        return some (.ok entry)
    if let some result := outcome then
      return result
  throw <| ClientError.protocol "unreachable live session loop"

private def projectGeneratedErrors {m : Type → Type} [Monad m] [MonadLog m] [AddMessageContext m]
    [MonadOptions m] (context : String) (errors : Array Lsp.Diagnostic) (fallbackRef : Syntax) : m Unit := do
  for diagnostic in errors do
    let msg := sanitizeDiagnosticText diagnostic.message
    Lean.logAt fallbackRef (MessageData.ofFormat (.text s!"[rosetta:{context}] {msg}")) .error

/-- If `rosetta.live` and `Elab.inServer` are enabled and a live provider is
registered for `request.context`, analyze the document's request prefix up to
`request` in a persistent warm Rosetta session and project `request`'s
diagnostics, hovers, and semantic tokens onto Lean's `MessageLog`, Verso's
`CustomHover` `InfoTree`, and the chained LSP semantic-token handlers. When
`checkProfile?` is supplied, it runs after resolving the profile and before
client startup, prefix-cache lookup, or prefix recording; returning `.error msg`
logs a warning at `fallbackRef` and returns early. Never fails document
elaboration: cancellations return silently and other server errors emit a
warning at `fallbackRef`. -/
def projectLiveRequest {m : Type → Type} [Monad m] [MonadEnv m] [MonadFileMap m]
    [MonadInfoTree m] [MonadLog m] [AddMessageContext m] [MonadOptions m]
    [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (request : Request) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none) : m Unit := do
  let opts ← getOptions
  unless rosetta.live.get opts && Elab.inServer.get opts do return ()
  let env ← getEnv
  let some registered := (liveContextsExt.getState env)[request.context]? | return ()
  let coreCancel? := (← readThe Core.Context).cancelTk?
  let isCancelledNow : BaseIO Bool := isEitherCancelled coreCancel? registered.config.options.cancel?
  if ← isCancelledNow then return ()
  let (existingPrefix, prevGenErrorJson, startupFailed) :=
    (livePrefixExt.getState env)[request.context]?.getD (#[], #[], false)
  let (nextPrefix, isDuplicate) ← match existingPrefix.find? (·.key == request.key) with
    | some prev =>
      if prev == request then
        pure (existingPrefix, true)
      else
        Lean.logWarningAt fallbackRef
          s!"[rosetta:{request.context}] conflicting request identity: {request.key}"
        return ()
    | none =>
      pure (existingPrefix.push request, false)
  if startupFailed then
    if let some checkProfile := checkProfile? then
      match ← (validateProfileInSlot request.context registered coreCancel? checkProfile).toBaseIO with
      | .error (.cancelled _) => return ()
      | .error err =>
        if !(← isCancelledNow) then
          Lean.logWarningAt fallbackRef s!"[rosetta:{request.context}] live analysis failed: {err}"
        return ()
      | .ok (.error msg) =>
        if !(← isCancelledNow) then
          Lean.logWarningAt fallbackRef s!"[rosetta:{request.context}] {msg}"
        return ()
      | .ok (.ok ()) => pure ()
    if ← isCancelledNow then return ()
    unless isDuplicate do
      modifyEnv fun env =>
        livePrefixExt.setState env ((livePrefixExt.getState env).insert request.context (nextPrefix, prevGenErrorJson, true))
    return ()
  let startupFailedRef ← (IO.mkRef (none : Option String) : BaseIO _)
  let profileCheckedRef ← (IO.mkRef checkProfile?.isNone : BaseIO _)
  match ← (analyzeLivePrefix request.context registered nextPrefix request.key coreCancel?
      startupFailedRef profileCheckedRef checkProfile?).toBaseIO with
  | .error (.cancelled _) => return ()
  | .error err =>
    let cancelled ← isCancelledNow
    let failedCmd? ← (startupFailedRef.get : BaseIO _)
    let failedStartup := failedCmd?.isSome
    let profileChecked ← (profileCheckedRef.get : BaseIO _)
    if !cancelled && profileChecked && (!isDuplicate || failedStartup) then
      modifyEnv fun env =>
        livePrefixExt.setState env ((livePrefixExt.getState env).insert request.context (nextPrefix, prevGenErrorJson, failedStartup))
    if !cancelled || err matches .cleanup .. then
      let detail := match failedCmd? with
        | some cmd => s!"could not start '{cmd}': {err}"
        | none => s!"{err}"
      Lean.logWarningAt fallbackRef s!"[rosetta:{request.context}] live analysis failed: {detail}"
  | .ok (.error msg) =>
    if ← isCancelledNow then return ()
    Lean.logWarningAt fallbackRef s!"[rosetta:{request.context}] {msg}"
  | .ok (.ok result) =>
    if ← isCancelledNow then return ()
    let newGenErrors := result.generatedErrors.filter fun d => !prevGenErrorJson.contains (toJson d)
    let allGenErrorJson := result.generatedErrors.map toJson
    modifyEnv fun env =>
      livePrefixExt.setState env ((livePrefixExt.getState env).insert request.context (nextPrefix, allGenErrorJson, false))
    if !newGenErrors.isEmpty then
      projectGeneratedErrors request.context newGenErrors fallbackRef
    if let some snapshot := result.snapshot? then
      projectSnapshotToEditor request snapshot fallbackRef sourceIndex?

end VersoRosetta
