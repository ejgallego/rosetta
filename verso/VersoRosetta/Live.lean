/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import Rosetta
import VersoRosetta.Editor
import VersoUtil.InfoTree
import Lean.DocString.Syntax

namespace VersoRosetta
open Lean Lean.Elab Rosetta

/-- Enable live Rosetta analysis of `lspCode` and `lspRef` blocks against
registered prover sessions while editing inside the Lean LSP server
(`Elab.inServer = true`). Always inert during batch builds (`lake build`). -/
register_option rosetta.live : Bool := {
  defValue := false
  descr := "Analyze lspCode and lspRef blocks live against registered Rosetta prover sessions while editing in the Lean server."
}

/-- Controls for a live Rosetta editor session (`rosetta.live = true`).
Field defaults always disable speculative per-token code-block queries (served
on demand by `textDocument/hover` instead) and omit batch-only definition
capture, so partial overrides such as `{ requestTimeoutMs? := some 2000 }`
never re-enable eager code-block hover bursts. Explicit `{lspRef}` references
remain eagerly queried. -/
structure LiveAnalysisOptions where
  /-- Deadline for each feature request in milliseconds (defaults to
  `ClientConfig.timeoutMs` during elaboration and `min 2000 client.timeoutMs`
  for on-demand live hover). -/
  requestTimeoutMs? : Option Nat := none
  /-- Checked between live analysis phases and forwarded to session startup,
  `collectDiagnostics`, and feature RPCs. -/
  cancel? : Option Std.CancellationToken := none

/-- Convert live options into core `AnalysisOptions` with speculative
code-block queries and definitions disabled. -/
def LiveAnalysisOptions.toAnalysisOptions (options : LiveAnalysisOptions)
    (cancel? : Option Std.CancellationToken := options.cancel?) : AnalysisOptions :=
  { maxQueriesPerCodeBlock := 0
    includeDefinitions := false
    requestTimeoutMs? := options.requestTimeoutMs?
    cancel? }

/-- Live analysis provider for one Rosetta context key while editing in the
Lean server (`rosetta.live = true` and `Elab.inServer = true`). `resolve`
returns the `ContextProfile` together with its optional cache partition key
from a single read of any dynamic provider inputs (`some key` partitions the
prefix cache by `key`; `none` disables memoization). -/
structure LiveContextConfig where
  resolve : EIO ClientError (ContextProfile × Option String)
  options : LiveAnalysisOptions := {}

/-- Construct a `LiveContextConfig` for a profile with a fixed cache partition
key (memoized by registration, canonical `ClientConfig`, language, provenance,
and ordered prefix). -/
def LiveContextConfig.ofProfile (profile : EIO ClientError ContextProfile)
    (options : LiveAnalysisOptions := {}) : LiveContextConfig :=
  { resolve := do return (← profile, some ""), options }

private structure RegisteredLiveContext where
  registrationId : Nat
  config : LiveContextConfig

private structure PrefixItem where
  key : String
  kind : RequestKind
  text : String
deriving BEq, Hashable

private structure ActiveOverlayIdentity where
  registrationId : Nat
  sessionId : Nat
  providerKey : String
  languageId : String
  provenance : String
  items : Array PrefixItem
deriving BEq

private structure ActiveOverlay where
  generation : Nat
  identity : ActiveOverlayIdentity
  analysis : ActiveAnalysis
  hoverTimeoutMs : Nat

private structure LivePrefixState where
  registrationId : Nat
  sessionId? : Option Nat := none
  providerKey : String := ""
  languageId? : Option String := none
  provenance : String := ""
  requests : Array Request := #[]
  generatedErrors : Array Json := #[]
  startupFailed : Bool := false

private def LivePrefixState.overlayIdentity? (state : LivePrefixState) :
    Option ActiveOverlayIdentity := do
  guard (!state.startupFailed && !state.requests.isEmpty && !state.providerKey.isEmpty)
  let sessionId ← state.sessionId?
  let languageId ← state.languageId?
  return {
    registrationId := state.registrationId
    sessionId
    providerKey := state.providerKey
    languageId
    provenance := state.provenance
    items := state.requests.map fun r => ⟨r.key, r.kind, r.text⟩ }

private initialize nextRegistrationId : Std.Mutex Nat ← Std.Mutex.new 0

private initialize nextOverlayGeneration : Std.Mutex Nat ← Std.Mutex.new 0

private def allocGeneration : BaseIO Nat :=
  nextOverlayGeneration.atomically do
    let id ← get
    set (id + 1)
    return id

private initialize liveContextsExt : EnvExtension (Std.HashMap String RegisteredLiveContext) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

private initialize livePrefixExt : EnvExtension (Std.HashMap String LivePrefixState) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Register a live Rosetta prover profile for `context` in the current
document environment (non-persistent; never written to `.olean` files).
Re-registering bumps the context revision, clears any latched startup failure
and active hover identity for `context`, and invalidates cached snapshots
automatically. Accumulated prefix requests are preserved if the new profile
keeps the same `languageId` and reset automatically if `languageId` changes. -/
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
    | some st =>
      livePrefixExt.setState env <| (livePrefixExt.getState env).insert context
        { st with registrationId, sessionId? := none, providerKey := "", startupFailed := false }
    | none => env

/-- Convenience wrapper over `registerLiveContext` for static prover profiles:
passes `context` to `mkProfile` lazily so the context key is written only once. -/
def registerLiveProfile {m : Type → Type} [Monad m] [MonadEnv m] [MonadLiftT BaseIO m]
    (context : String) (mkProfile : String → EIO ClientError ContextProfile)
    (options : LiveAnalysisOptions := {}) : m Unit :=
  registerLiveContext context (LiveContextConfig.ofProfile (mkProfile context) options)

private structure PrefixCacheKey where
  providerKey : String
  languageId : String
  provenance : String
  focusKey : String
  items : Array PrefixItem
deriving BEq, Hashable, Inhabited

private structure CachedPrefix where
  snapshot? : Option RequestSnapshot
  generatedErrors : Array Lsp.Diagnostic
deriving Inhabited

private def maxPrefixCacheEntries : Nat := 256

private def defaultLiveHoverTimeoutMs : Nat := 2000

private structure LiveSessionState where
  sessionId : Nat
  registrationId : Nat
  session : DocumentSession
  cache : Std.HashMap PrefixCacheKey CachedPrefix := {}
  cacheOrder : Array PrefixCacheKey := #[]

private structure SessionSlot where
  inUse : Std.Mutex Bool
  released : Std.Condvar
  retired : IO.Ref Bool
  stateRef : IO.Ref (Option LiveSessionState)
  activeRef : IO.Ref (Option ActiveOverlay)

private initialize liveSessionSlots : Std.Mutex (Std.HashMap String SessionSlot) ←
  Std.Mutex.new {}

private def getSlot? (context : String) : BaseIO (Option SessionSlot) :=
  liveSessionSlots.atomically do
    return (← get)[context]?

private def getOrCreateSlot (context : String) : BaseIO SessionSlot :=
  liveSessionSlots.atomically do
    let map ← get
    if let some slot := map[context]? then
      return slot
    let slot : SessionSlot := {
      inUse := ← Std.Mutex.new false
      released := ← Std.Condvar.new
      retired := ← IO.mkRef false
      stateRef := ← IO.mkRef none
      activeRef := ← IO.mkRef none }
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
    slot.activeRef.set none
    if let some state ← slot.stateRef.get then
      slot.stateRef.set none
      return some (← state.session.client.close)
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

private structure PostAdmissionError where
  err : ClientError
  failedCmd? : Option String := none

private def PostAdmissionError.ofClientError (err : ClientError) : PostAdmissionError :=
  { err }

private def closeSlotState (slot : SessionSlot) (state : LiveSessionState)
    (cause? : Option ClientError := none) : EIO ClientError Unit := do
  slot.activeRef.set none
  slot.stateRef.set none
  let report ← state.session.client.close
  unless report.complete do
    throw <| ClientError.cleanup report cause?

private def startFreshState (registrationId : Nat) (profile : ContextProfile)
    (cancel? : Option Std.CancellationToken) :
    EIO PostAdmissionError LiveSessionState := do
  match ← (Client.start profile.client cancel?).toBaseIO with
  | .ok client =>
    let sessionId ← allocGeneration
    let session ← DocumentSession.new client
    return { sessionId, registrationId, session }
  | .error err =>
    let failedCmd? := if err matches .cancelled _ then none else some profile.client.command
    throw { err, failedCmd? }

private def isRestartableError : ClientError → Bool
  | .disconnected | .closed | .staleDocument .. => true
  | _ => false

private def withCancelBridge {ε α : Type} (mkCancelled : String → ε)
    (coreCancel? : Option IO.CancelToken)
    (userCancel? : Option Std.CancellationToken)
    (action : Option Std.CancellationToken → EIO ε α) : EIO ε α := do
  match coreCancel?, userCancel? with
  | none, _ => action userCancel?
  | some coreTk, none =>
    if ← coreTk.isSet then
      throw <| mkCancelled "analysis"
    let combined ← Std.CancellationToken.new
    coreTk.onSet combined.cancel
    action (some combined)
  | some coreTk, some u =>
    if (← coreTk.isSet) || (← u.isCancelled) then
      throw <| mkCancelled "analysis"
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

private structure ResolvedPrefixMeta where
  requests : Array Request
  isDuplicate : Bool
  languageId : String
  provenance : String
  providerKey : String
  resetGenErrors : Bool

private inductive LiveRunOutcome where
  | ok (entry : CachedPrefix) (sessionId : Nat) (prefixMeta : ResolvedPrefixMeta)
  | latched (requests : Array Request) (isDuplicate : Bool)
  | profileRejected (msg : String)
  | conflict (key : String)
  | cancelled
  | failed (err : ClientError) (failedCmd? : Option String) (prefixMeta? : Option ResolvedPrefixMeta)

private def analyzeLivePrefix (context : String) (registered : RegisteredLiveContext)
    (prevState : LivePrefixState) (request : Request) (coreCancel? : Option IO.CancelToken)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none) :
    BaseIO LiveRunOutcome := do
  let options := registered.config.options
  let checkCancelledNow : EIO ClientError Unit := do
    if ← isEitherCancelled coreCancel? options.cancel? then
      throw <| ClientError.cancelled "analysis"
  repeat
    if ← isEitherCancelled coreCancel? options.cancel? then
      return .cancelled
    let slot ← getOrCreateSlot context
    let outcome ← (withSlotLock slot coreCancel? options.cancel? do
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
          return some (.profileRejected msg)
      checkCancelledNow
      let languageChanged := prevState.languageId?.any (· != profile.languageId)
      let basePrefix := if languageChanged then #[] else prevState.requests
      let (requests, isDuplicate) ← match basePrefix.find? (·.key == request.key) with
        | some prev =>
          if prev == request then
            pure (basePrefix, true)
          else
            return some (.conflict request.key)
        | none =>
          pure (basePrefix.push request, false)
      -- Keep startup failures latched while the resolved language is unchanged
      -- (avoiding repeated spawns of a missing binary), but unlatch and reuse
      -- this exact resolved profile whenever `profile.languageId` changes.
      if prevState.startupFailed && !languageChanged then
        return some (.latched requests isDuplicate)
      let provenance := profile.provenance.compress
      let resolvedProviderKey ← match providerCacheKey? with
        | some providerKey => pure s!"k:{providerKey}"
        | none => pure s!"run:{← allocGeneration}"
      let prefixMeta : ResolvedPrefixMeta := {
        requests, isDuplicate, languageId := profile.languageId, provenance
        providerKey := resolvedProviderKey, resetGenErrors := languageChanged }
      let postAdmission : EIO PostAdmissionError (CachedPrefix × Nat) := do
        let checkCancelledPost : EIO PostAdmissionError Unit := do
          if ← isEitherCancelled coreCancel? options.cancel? then
            throw <| PostAdmissionError.ofClientError (ClientError.cancelled "analysis")
        let liftClient {α} (act : EIO ClientError α) : EIO PostAdmissionError α :=
          act.adapt PostAdmissionError.ofClientError
        let items := requests.map fun r => ⟨r.key, r.kind, r.text⟩
        let cacheKey? : Option PrefixCacheKey := providerCacheKey?.map fun providerKey => {
          providerKey
          languageId := profile.languageId
          provenance
          focusKey := request.key
          items }
        let existing? ← slot.stateRef.get
        let reusable? ← match existing? with
          | some existing =>
            if (← existing.session.client.isAlive) && (← liftClient <| existing.session.client.matchesConfig profile.client) then
              if existing.registrationId == registered.registrationId then
                checkCancelledPost
                if let some cacheKey := cacheKey? then
                  if let some hit := existing.cache[cacheKey]? then
                    -- Never establish active overlay identity from a cache hit alone:
                    -- `slot.activeRef` retains the last actually analyzed overlay.
                    return (hit, existing.sessionId)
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
        checkCancelledPost
        withCancelBridge (fun op => PostAdmissionError.ofClientError (ClientError.cancelled op))
            coreCancel? options.cancel? fun cancel? => do
          let checkCancelledSlow : EIO PostAdmissionError Unit := do
            if ← isEitherCancelled coreCancel? options.cancel? then
              if let some tok := cancel? then tok.cancel
              throw <| PostAdmissionError.ofClientError (ClientError.cancelled "analysis")
          let runOptions := options.toAnalysisOptions cancel?
          let checkedProfile : ContextProfile := { profile with
            overlay := do
              let prepared ← profile.overlay
              -- Synchronously check the original cancellation sources before
              -- `DocumentSession.analyze` calls `syncOverlay`, closing the 5ms
              -- dual-token poller window if `options.cancel?` fired inside `overlay`.
              if ← isEitherCancelled coreCancel? options.cancel? then
                if let some tok := cancel? then tok.cancel
                throw <| ClientError.cancelled "analysis"
              return prepared }
          let state ← match reusable? with
            | some state => pure state
            | none =>
              if let some existing := existing? then
                checkCancelledSlow
                liftClient <| closeSlotState slot existing
              checkCancelledSlow
              startFreshState registered.registrationId profile cancel?
          slot.stateRef.set (some state)
          let runOnce (s : LiveSessionState) : EIO ClientError (Bundle × Option ActiveAnalysis) := do
            -- Invalidate the published active overlay before mutating the overlay session.
            slot.activeRef.set none
            s.session.analyze checkedProfile requests runOptions (focusKey? := some request.key)
          let ((bundle, active?), activeState) ← match ← (runOnce state).toBaseIO with
            | .ok res => pure (res, state)
            | .error err =>
              let alive ← state.session.client.isAlive
              if !alive || isRestartableError err then
                liftClient <| closeSlotState slot state (some err)
                if isRestartableError err then
                  checkCancelledSlow
                  let restarted ← startFreshState registered.registrationId profile cancel?
                  slot.stateRef.set (some restarted)
                  match ← (runOnce restarted).toBaseIO with
                  | .ok res => pure (res, restarted)
                  | .error retryErr =>
                    if !(← restarted.session.client.isAlive) then
                      liftClient <| closeSlotState slot restarted (some retryErr)
                    throw <| PostAdmissionError.ofClientError retryErr
                else
                  throw <| PostAdmissionError.ofClientError err
              else
                throw <| PostAdmissionError.ofClientError err
          checkCancelledSlow
          if let some analysis := active? then
            let generation ← allocGeneration
            let identity : ActiveOverlayIdentity := {
              registrationId := registered.registrationId
              sessionId := activeState.sessionId
              providerKey := resolvedProviderKey
              languageId := profile.languageId
              provenance
              items }
            let hoverTimeoutMs := options.requestTimeoutMs?.getD
              (min defaultLiveHoverTimeoutMs profile.client.timeoutMs)
            slot.activeRef.set (some { generation, identity, analysis, hoverTimeoutMs })
          let generatedErrors := match bundle.contexts[0]? with
            | some ctxObs => ctxObs.generatedDiagnostics.filter (·.severity? == some .error)
            | none => #[]
          let entry : CachedPrefix := {
            snapshot? := bundle.requests.find? (·.key == request.key)
            generatedErrors }
          let updated := match cacheKey? with
            | some cacheKey => cacheInsert activeState cacheKey entry
            | none => activeState
          slot.stateRef.set (some updated)
          return (entry, activeState.sessionId)
      match ← postAdmission.toBaseIO with
      | .ok (entry, sessionId) => return some (.ok entry sessionId prefixMeta)
      | .error { err := .cancelled _, .. } => return some .cancelled
      | .error { err, failedCmd? } => return some (.failed err failedCmd? (some prefixMeta))).toBaseIO
    match outcome with
    | .ok (some result) => return result
    | .ok none => continue
    | .error (.cancelled _) => return .cancelled
    | .error err => return .failed err none none
  return .failed (ClientError.protocol "unreachable live session loop") none none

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

private def mergeCoreCancelTokens (origin? current? : Option IO.CancelToken) :
    BaseIO (Option IO.CancelToken) := do
  match origin?, current? with
  | none, tk? | tk?, none => return tk?
  | some origin, some current =>
    if ← origin.isSet then return some origin
    if ← current.isSet then return some current
    let combined ← IO.CancelToken.new
    origin.onSet combined.set
    current.onSet combined.set
    return some combined

private def projectLiveRequestNow {m : Type → Type} [Monad m] [MonadEnv m] [MonadFileMap m]
    [MonadInfoTree m] [MonadLog m] [AddMessageContext m] [MonadOptions m]
    [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (request : Request) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none)
    (originCancelTk? : Option IO.CancelToken := none) : m Unit := do
  let env ← getEnv
  let some registered := (liveContextsExt.getState env)[request.context]? | return ()
  let coreCancel? ← mergeCoreCancelTokens originCancelTk? (← readThe Core.Context).cancelTk?
  let isCancelledNow : BaseIO Bool := isEitherCancelled coreCancel? registered.config.options.cancel?
  if ← isCancelledNow then return ()
  let prevState : LivePrefixState :=
    match (livePrefixExt.getState env)[request.context]? with
    | some st => if st.registrationId == registered.registrationId then st else { registrationId := registered.registrationId }
    | none => { registrationId := registered.registrationId }
  match ← (analyzeLivePrefix request.context registered prevState request coreCancel? checkProfile? : BaseIO _) with
  | .cancelled => return ()
  | .failed err failedCmd? prefixMeta? =>
    let cancelled ← isCancelledNow
    let failedStartup := failedCmd?.isSome
    if !cancelled then
      if let some prefixMeta := prefixMeta? then
        if !prefixMeta.isDuplicate || failedStartup || prefixMeta.resetGenErrors then
          let updated : LivePrefixState := {
            registrationId := registered.registrationId
            providerKey := ""
            languageId? := some prefixMeta.languageId
            provenance := prefixMeta.provenance
            requests := prefixMeta.requests
            generatedErrors := if prefixMeta.resetGenErrors then #[] else prevState.generatedErrors
            startupFailed := failedStartup }
          modifyEnv fun env =>
            livePrefixExt.setState env ((livePrefixExt.getState env).insert request.context updated)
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
        livePrefixExt.setState env ((livePrefixExt.getState env).insert request.context updated)
  | .conflict key =>
    if ← isCancelledNow then return ()
    Lean.logWarningAt fallbackRef s!"[rosetta:{request.context}] conflicting request identity: {key}"
  | .profileRejected msg =>
    if ← isCancelledNow then return ()
    Lean.logWarningAt fallbackRef s!"[rosetta:{request.context}] {msg}"
  | .ok result sessionId prefixMeta =>
    if ← isCancelledNow then return ()
    let prevGenErrorJson := if prefixMeta.resetGenErrors then #[] else prevState.generatedErrors
    let newGenErrors := result.generatedErrors.filter fun d => !prevGenErrorJson.contains (toJson d)
    let allGenErrorJson := result.generatedErrors.map toJson
    let updated : LivePrefixState := {
      registrationId := registered.registrationId
      sessionId? := some sessionId
      providerKey := prefixMeta.providerKey
      languageId? := some prefixMeta.languageId
      provenance := prefixMeta.provenance
      requests := prefixMeta.requests
      generatedErrors := allGenErrorJson
      startupFailed := false }
    modifyEnv fun env =>
      livePrefixExt.setState env ((livePrefixExt.getState env).insert request.context updated)
    if !newGenErrors.isEmpty then
      projectGeneratedErrors request.context newGenErrors fallbackRef
    if let some snapshot := result.snapshot? then
      projectSnapshotToEditor request snapshot fallbackRef sourceIndex?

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
    let some registered := (liveContextsExt.getState env)[request.context]? | return ()
    let originCancelTk? := (← readThe Core.Context).cancelTk?
    if ← isEitherCancelled originCancelTk? registered.config.options.cancel? then return ()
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
  let scopeId ← (allocGeneration : BaseIO Nat)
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
        if let some registered := (liveContextsExt.getState env)[item.request.context]? then
          if registered.registrationId == item.registrationId then
            projectLiveRequestNow item.request item.fallbackRef item.sourceIndex? item.checkProfile?
              item.originCancelTk?
    return some value
  | none =>
    return none

private def findLiveHoverTarget (env : Environment) (pos : Lsp.Position) :
    Option (String × LivePrefixState × Request × Lsp.Position) := Id.run do
  let prefixes := livePrefixExt.getState env
  if prefixes.isEmpty then return none
  for (context, state) in prefixes do
    if state.startupFailed || state.requests.isEmpty || state.sessionId?.isNone ||
        state.providerKey.isEmpty || state.languageId?.isNone then
      continue
    for req in state.requests.reverse do
      if let some reqPos := Internal.authoredToRequestPositionChecked? req pos then
        return some (context, state, req, reqPos)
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
      let some (context, prefixState, req, reqPos) := findLiveHoverTarget snap.env p.position
        | return Server.ServerTask.pure (.ok prevHover?)
      if Internal.hasCRUpTo text.source cursorByte then
        return Server.ServerTask.pure (.ok prevHover?)
      let some expectedId := prefixState.overlayIdentity?
        | return Server.ServerTask.pure (.ok prevHover?)
      let some slot ← getSlot? context
        | return Server.ServerTask.pure (.ok prevHover?)
      if ← slot.retired.get then
        return Server.ServerTask.pure (.ok prevHover?)
      let some active ← slot.activeRef.get
        | return Server.ServerTask.pure (.ok prevHover?)
      unless active.identity == expectedId do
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
