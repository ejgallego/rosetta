/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta
public import Lean

namespace VersoRosetta
open Lean Rosetta

public section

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
  /-- Wall-clock deadline in milliseconds for lazy cached-undo hover overlay
  restoration (covering profile resolution, overlay sync, and `collectDiagnostics`
  readiness). Defaults to `min 5000 client.timeoutMs`. -/
  restoreTimeoutMs? : Option Nat := none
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

end

namespace SessionPrivate

/-- Process-unique opaque identifier for an analyzed overlay prefix within a live session. -/
structure AnalysisId where
  id : Nat
deriving BEq, Hashable, Inhabited, Repr

structure RegisteredLiveContext where
  registrationId : Nat
  config : LiveContextConfig

structure PrefixItem where
  key : String
  kind : RequestKind
  text : String
deriving BEq, Hashable

structure ActiveOverlay where
  analysisId : AnalysisId
  generation : Nat
  analysis : ActiveAnalysis
  hoverTimeoutMs : Nat

structure LivePrefixState where
  registrationId : Nat
  languageId? : Option String := none
  analysisId? : Option AnalysisId := none
  requests : Array Request := #[]
  generatedErrors : Array Json := #[]
  startupFailed : Bool := false

def LivePrefixState.activeAnalysisId? (state : LivePrefixState) : Option AnalysisId := do
  guard (!state.startupFailed && !state.requests.isEmpty && state.languageId?.isSome)
  state.analysisId?

initialize nextRegistrationId : Std.Mutex Nat ← Std.Mutex.new 0

initialize nextOverlayGeneration : Std.Mutex Nat ← Std.Mutex.new 0

initialize nextAnalysisId : Std.Mutex Nat ← Std.Mutex.new 0

def allocRegistrationId : BaseIO Nat :=
  nextRegistrationId.atomically do
    let id ← get
    set (id + 1)
    return id

def allocGeneration : BaseIO Nat :=
  nextOverlayGeneration.atomically do
    let id ← get
    set (id + 1)
    return id

def allocAnalysisId : BaseIO AnalysisId :=
  nextAnalysisId.atomically do
    let id ← get
    set (id + 1)
    return ⟨id⟩

initialize liveContextsExt : EnvExtension (Std.HashMap String RegisteredLiveContext) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

initialize livePrefixExt : EnvExtension (Std.HashMap String LivePrefixState) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

structure PrefixCacheKey where
  providerKey : String
  languageId : String
  provenance : String
  focusKey : String
  items : Array PrefixItem
deriving BEq, Hashable, Inhabited

structure CachedPrefix where
  analysisId : AnalysisId
  snapshot? : Option RequestSnapshot
  generatedErrors : Array Lsp.Diagnostic
deriving Inhabited

def maxPrefixCacheEntries : Nat := 256

def defaultLiveHoverTimeoutMs : Nat := 2000

def defaultLiveRestoreTimeoutMs : Nat := 5000

/-- Grace period after cancellation before an uncooperative restore worker is
detached/retired so subsequent elaboration can proceed on a fresh session
without breaking single-writer ownership of the old slot. -/
def restoreCancelGraceMs : Nat := 150

def effectiveRestoreTimeoutMs (options : LiveAnalysisOptions) (clientTimeoutMs : Nat) : Nat :=
  options.restoreTimeoutMs?.getD (min defaultLiveRestoreTimeoutMs clientTimeoutMs)

structure LiveSessionState where
  sessionId : Nat
  registrationId : Nat
  session : DocumentSession
  cache : Std.HashMap PrefixCacheKey CachedPrefix := {}
  cacheOrder : Array PrefixCacheKey := #[]

structure PendingRestore where
  restoreId : Nat
  analysisId : AnalysisId
  registrationId : Nat
  sessionId : Nat
  cancel : Std.CancellationToken
  result : IO.Promise (Option ActiveOverlay)
  deadlineMs : Nat

structure SessionSlot where
  slotId : Nat
  inUse : Std.Mutex Bool
  released : Std.Condvar
  retired : IO.Ref Bool
  abandonedClose : IO.Ref (Option (Task CloseReport))
  stateRef : IO.Ref (Option LiveSessionState)
  activeRef : IO.Ref (Option ActiveOverlay)
  restoreLock : Std.Mutex (Option PendingRestore)

structure LiveSlotPool where
  slots : Std.HashMap String SessionSlot := {}
  detachedCloses : Array (String × Task CloseReport) := #[]
deriving Inhabited

initialize liveSessionPool : Std.Mutex LiveSlotPool ←
  Std.Mutex.new {}

def getSlot? (context : String) : BaseIO (Option SessionSlot) :=
  liveSessionPool.atomically do
    return (← get).slots[context]?

def getOrCreateSlot (context : String) : BaseIO SessionSlot :=
  liveSessionPool.atomically do
    let pool ← get
    if let some slot := pool.slots[context]? then
      return slot
    let slot : SessionSlot := {
      slotId := ← allocGeneration
      inUse := ← Std.Mutex.new false
      released := ← Std.Condvar.new
      retired := ← IO.mkRef false
      abandonedClose := ← IO.mkRef none
      stateRef := ← IO.mkRef none
      activeRef := ← IO.mkRef none
      restoreLock := ← Std.Mutex.new none }
    set { pool with slots := pool.slots.insert context slot }
    return slot

def cancelPendingRestore (slot : SessionSlot) : BaseIO Unit := do
  let pending? ← slot.restoreLock.atomically do
    let cur? ← get
    set (none : Option PendingRestore)
    return cur?
  if let some pending := pending? then
    pending.cancel.cancel

private def retireSlotFlag (slot : SessionSlot) : BaseIO Unit :=
  slot.inUse.atomically do
    slot.retired.set true
    slot.released.notifyAll

private def retireSlotAbandoned (slot : SessionSlot) (closeTask : Task CloseReport) :
    BaseIO Unit := do
  slot.inUse.atomically do
    slot.retired.set true
    if (← slot.abandonedClose.get).isNone then
      slot.abandonedClose.set (some closeTask)
    slot.released.notifyAll
  slot.activeRef.set none

/-- Atomically detach `slot` from `liveSessionPool.slots` and record its shared
`closeTask` in `detachedCloses` if (and only if) explicit teardown has not already
detached `slot`. Prevents both losing and duplicating `CloseReport`s. -/
private def detachAndRecordAbandoned (context : String) (slot : SessionSlot)
    (closeTask : Task CloseReport) : BaseIO Unit :=
  liveSessionPool.atomically do
    let pool ← get
    if pool.slots[context]?.any (·.slotId == slot.slotId) then
      set ({
        slots := pool.slots.erase context
        detachedCloses := pool.detachedCloses.push (context, closeTask) } : LiveSlotPool)

def mergeCloseReports? (reports : Array CloseReport) : Option CloseReport :=
  if reports.isEmpty then none
  else some <| (reports.extract 1 reports.size).foldl (init := reports[0]!) fun acc r =>
    { reaped := acc.reaped && r.reaped
      workers := {
        reader := acc.workers.reader && r.workers.reader
        writer := acc.workers.writer && r.workers.writer
        stderr := acc.workers.stderr && r.workers.stderr
        watchdog := acc.workers.watchdog && r.workers.watchdog }
      forced := acc.forced || r.forced
      errors := acc.errors ++ r.errors }

def isAnyCancelled (coreCancels : Array IO.CancelToken)
    (userCancel? : Option Std.CancellationToken) : BaseIO Bool := do
  for tk in coreCancels do
    if ← tk.isSet then return true
  if let some u := userCancel? then
    if ← u.isCancelled then return true
  return false

def tryAcquireSlot (slot : SessionSlot) : BaseIO Bool :=
  slot.inUse.atomically do
    if (← get) || (← slot.retired.get) then return false
    set true
    return true

def releaseSlot (slot : SessionSlot) : BaseIO Unit :=
  slot.inUse.atomically do
    set false
    slot.released.notifyAll

def acquireSlotBlocking (slot : SessionSlot) : BaseIO Unit :=
  slot.inUse.atomicallyOnce slot.released (return !(← get)) (set true)

/-- Acquire `slot.inUse` for live analysis, returning `false` without acquiring
if `slot` is retired while waiting (e.g. an uncooperative restore worker was
detached so elaboration can retry immediately on a fresh slot). -/
def acquireSlotOrRetired (slot : SessionSlot) (coreCancels : Array IO.CancelToken)
    (userCancel? : Option Std.CancellationToken) : EIO ClientError Bool := do
  if ← isAnyCancelled coreCancels userCancel? then
    throw <| ClientError.cancelled "analysis"
  if ← slot.retired.get then return false
  if ← tryAcquireSlot slot then return true
  cancelPendingRestore slot
  if ← slot.retired.get then return false
  if ← tryAcquireSlot slot then return true
  if coreCancels.isEmpty && userCancel?.isNone then
    slot.inUse.atomicallyOnce slot.released (return !(← get) || (← slot.retired.get)) do
      if ← slot.retired.get then return false
      set true
      return true
  else
    -- Check original cancellation sources directly (avoiding worker-pool-dispatched
    -- `Selectable.one` / `CancellationToken.wait`) so `-j1` cancellation always completes
    -- before slot release regardless of which token fires.
    repeat
      IO.sleep 5
      if ← isAnyCancelled coreCancels userCancel? then
        throw <| ClientError.cancelled "analysis"
      if ← slot.retired.get then return false
      cancelPendingRestore slot
      if ← tryAcquireSlot slot then return true

def withSlotLock (slot : SessionSlot) (coreCancels : Array IO.CancelToken)
    (userCancel? : Option Std.CancellationToken)
    (action : EIO ClientError (Option α)) : EIO ClientError (Option α) := do
  if !(← acquireSlotOrRetired slot coreCancels userCancel?) then
    return none
  try action
  finally releaseSlot slot

def retireAndCloseSlot (slot : SessionSlot) : BaseIO (Option CloseReport) := do
  retireSlotFlag slot
  cancelPendingRestore slot
  -- Wait until either `slot.inUse` is released OR the restore watchdog abandons
  -- `slot` with a shared `CloseReport` task, so explicit teardown never hangs on
  -- a restore worker stuck in cancellation-insensitive provider code while still
  -- preserving single-writer ownership of the old slot.
  let abandoned? ← slot.inUse.atomicallyOnce slot.released
      (do return !(← get) || (← slot.abandonedClose.get).isSome) do
    if let some closeTask ← slot.abandonedClose.get then
      return some closeTask
    set true
    return none
  match abandoned? with
  | some closeTask =>
    slot.activeRef.set none
    return some (← IO.wait closeTask)
  | none =>
    try
      slot.activeRef.set none
      if let some state ← slot.stateRef.get then
        slot.stateRef.set none
        return some (← state.session.client.close)
      return none
    finally
      releaseSlot slot

def cacheInsert (state : LiveSessionState) (key : PrefixCacheKey) (value : CachedPrefix) :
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

/-- Within the same live session (`state`, wiped on restart, close, or
`registrationId` change) and only when `providerCacheKey?` is `some providerKey`,
reuse the existing `AnalysisId` if `state.cache` already covers the exact
structural prefix `(providerKey, languageId, provenance, items)` (differing only
in `focusKey`). Preserves live hover across identical focus-only passes
(`A, B, A, B`) while never reusing an `AnalysisId` on composed text alone. -/
def findPrefixAnalysisId? (state : LiveSessionState)
    (providerKey languageId provenance : String) (items : Array PrefixItem) :
    Option AnalysisId := Id.run do
  for (key, entry) in state.cache do
    if key.providerKey == providerKey &&
        key.languageId == languageId &&
        key.provenance == provenance &&
        key.items == items then
      return some entry.analysisId
  return none

structure PostAdmissionError where
  err : ClientError
  failedCmd? : Option String := none

def PostAdmissionError.ofClientError (err : ClientError) : PostAdmissionError :=
  { err }

def closeSlotState (slot : SessionSlot) (state : LiveSessionState)
    (cause? : Option ClientError := none) : EIO ClientError Unit := do
  slot.activeRef.set none
  slot.stateRef.set none
  let report ← state.session.client.close
  unless report.complete do
    throw <| ClientError.cleanup report cause?

def startFreshState (registrationId : Nat) (profile : ContextProfile)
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

def isRestartableError : ClientError → Bool
  | .disconnected | .closed | .staleDocument .. => true
  | _ => false

def withCancelBridge {ε α : Type} (mkCancelled : String → ε)
    (coreCancels : Array IO.CancelToken)
    (userCancel? : Option Std.CancellationToken)
    (action : Option Std.CancellationToken → EIO ε α) : EIO ε α := do
  if coreCancels.isEmpty then
    return ← action userCancel?
  if ← isAnyCancelled coreCancels userCancel? then
    throw <| mkCancelled "analysis"
  let combined ← Std.CancellationToken.new
  for tk in coreCancels do
    tk.onSet combined.cancel
  match userCancel? with
  | none => action (some combined)
  | some u =>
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

structure ResolvedPrefixMeta where
  requests : Array Request
  isDuplicate : Bool
  languageId : String
  resetGenErrors : Bool

inductive LiveRunOutcome where
  | ok (entry : CachedPrefix) (prefixMeta : ResolvedPrefixMeta)
  | latched (requests : Array Request) (isDuplicate : Bool)
  | profileRejected (msg : String)
  | conflict (key : String)
  | cancelled
  | failed (err : ClientError) (failedCmd? : Option String) (prefixMeta? : Option ResolvedPrefixMeta)

def analyzeLivePrefix (context : String) (registered : RegisteredLiveContext)
    (prevState : LivePrefixState) (request : Request) (coreCancels : Array IO.CancelToken)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none) :
    BaseIO LiveRunOutcome := do
  let options := registered.config.options
  let checkCancelledNow : EIO ClientError Unit := do
    if ← isAnyCancelled coreCancels options.cancel? then
      throw <| ClientError.cancelled "analysis"
  repeat
    if ← isAnyCancelled coreCancels options.cancel? then
      return .cancelled
    let slot ← getOrCreateSlot context
    cancelPendingRestore slot
    let outcome ← (withSlotLock slot coreCancels options.cancel? do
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
      let prefixMeta : ResolvedPrefixMeta := {
        requests, isDuplicate, languageId := profile.languageId, resetGenErrors := languageChanged }
      let postAdmission : EIO PostAdmissionError CachedPrefix := do
        let checkCancelledPost : EIO PostAdmissionError Unit := do
          if ← isAnyCancelled coreCancels options.cancel? then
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
                    return hit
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
            coreCancels options.cancel? fun cancel? => do
          let checkCancelledSlow : EIO PostAdmissionError Unit := do
            if ← isAnyCancelled coreCancels options.cancel? then
              if let some tok := cancel? then tok.cancel
              throw <| PostAdmissionError.ofClientError (ClientError.cancelled "analysis")
          let runOptions := options.toAnalysisOptions cancel?
          let checkedProfile : ContextProfile := { profile with
            overlay := do
              let prepared ← profile.overlay
              -- Synchronously check the original cancellation sources before
              -- `DocumentSession.analyze` calls `syncOverlay`, closing the 5ms
              -- dual-token poller window if `options.cancel?` fired inside `overlay`.
              if ← isAnyCancelled coreCancels options.cancel? then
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
          let analysisId ← match cacheKey? with
            | some cacheKey =>
              match findPrefixAnalysisId? activeState cacheKey.providerKey cacheKey.languageId
                  cacheKey.provenance cacheKey.items with
              | some existingId => pure existingId
              | none => allocAnalysisId
            | none => allocAnalysisId
          if let some analysis := active? then
            let generation ← allocGeneration
            let hoverTimeoutMs := options.requestTimeoutMs?.getD
              (min defaultLiveHoverTimeoutMs profile.client.timeoutMs)
            slot.activeRef.set (some { analysisId, generation, analysis, hoverTimeoutMs })
          let generatedErrors := match bundle.contexts[0]? with
            | some ctxObs => ctxObs.generatedDiagnostics.filter (·.severity? == some .error)
            | none => #[]
          let entry : CachedPrefix := {
            analysisId
            snapshot? := bundle.requests.find? (·.key == request.key)
            generatedErrors }
          let updated := match cacheKey? with
            | some cacheKey => cacheInsert activeState cacheKey entry
            | none => activeState
          slot.stateRef.set (some updated)
          return entry
      match ← postAdmission.toBaseIO with
      | .ok entry => return some (.ok entry prefixMeta)
      | .error { err := .cancelled _, .. } => return some .cancelled
      | .error { err, failedCmd? } => return some (.failed err failedCmd? (some prefixMeta))).toBaseIO
    match outcome with
    | .ok (some result) => return result
    | .ok none => continue
    | .error (.cancelled _) => return .cancelled
    | .error err => return .failed err none none
  return .failed (ClientError.protocol "unreachable live session loop") none none

/-- Bounded 256-entry single-cache scan locating the cached prefix entry for
`expectedId` whose ordered items match `items`. Never trusts an ID outside the
current live session's cache. -/
private def findCacheKeyByAnalysisId? (state : LiveSessionState) (expectedId : AnalysisId)
    (items : Array PrefixItem) : Option PrefixCacheKey := Id.run do
  for (key, entry) in state.cache do
    if entry.analysisId == expectedId && key.items == items then
      return some key
  return none

private inductive RestoreReservation where
  | alreadyActive (active : ActiveOverlay)
  | joined (pending : PendingRestore)
  | started (pending : PendingRestore) (state : LiveSessionState) (cacheKey : PrefixCacheKey)
  | unavailable

/-- Run `action` synchronously when `cancelTk` is cancelled by a document edit,
ignoring promise drop (`none`) when an individual waiter exits after
`$/cancelRequest`. (Unlike `IO.CancelToken.onSet`, which fires on both set and
drop, matching `some ()` on `editCancellationPromise.result?` never cancels a
shared restore when one waiter is cancelled individually.) -/
private def onEditCancelled (cancelTk : Server.RequestCancellationToken)
    (action : BaseIO Unit) : BaseIO Unit :=
  discard <| BaseIO.chainTask cancelTk.editCancellationPromise.result? (sync := true) fun
    | some () => action
    | none => pure ()

private def awaitPendingRestore (pending : PendingRestore)
    (cancelTk : Server.RequestCancellationToken)
    (userCancel? : Option Std.CancellationToken)
    (attachEditCancel : Bool := true) : BaseIO (Option ActiveOverlay) := do
  -- Attach edit cancellation on EVERY waiter (initiator and joiners alike) so
  -- all-block deletion cancels the shared restore while any hover waiter remains.
  if attachEditCancel then
    onEditCancelled cancelTk pending.cancel.cancel
  if ← cancelTk.wasCancelledByEdit then
    pending.cancel.cancel
    return none
  if ← cancelTk.wasCancelled then
    return none
  let task := pending.result.result?
  repeat
    if ← IO.hasFinished task then
      return (task.get).join
    if ← pending.cancel.isCancelled then
      return none
    if ← cancelTk.wasCancelledByEdit then
      pending.cancel.cancel
      return none
    if ← cancelTk.wasCancelled then
      return none
    if let some u := userCancel? then
      if ← u.isCancelled then
        pending.cancel.cancel
        return none
    if (← IO.monoMsNow) ≥ pending.deadlineMs then
      pending.cancel.cancel
      return none
    IO.sleep 5

/-- Resolve and validate that the provider's current identity, canonical client
configuration, and transport health still match the cached entry being restored. -/
private def validateResolvedProfile (context : String) (registered : RegisteredLiveContext)
    (cacheKey : PrefixCacheKey) (lockedState : LiveSessionState)
    (checkCancel : EIO ClientError Unit) : EIO ClientError (Option ContextProfile) := do
  let (profile, providerCacheKey?) ← registered.config.resolve
  checkCancel
  unless profile.key == context do return none
  let some pk := providerCacheKey? | return none
  unless pk == cacheKey.providerKey &&
      profile.languageId == cacheKey.languageId &&
      profile.provenance.compress == cacheKey.provenance do
    return none
  unless ← lockedState.session.client.isAlive do return none
  unless ← lockedState.session.client.matchesConfig profile.client do return none
  checkCancel
  return some profile

/-- Lazily restore the warm overlay for a cached-undo hover miss via a single
in-flight restore task (`PendingRestore`) coalesced across concurrent hovers.
Non-blocking against elaboration (`tryAcquireSlot`), bounded by
`LiveAnalysisOptions.restoreTimeoutMs?` (defaulting to `min 5000 client.timeoutMs`)
independently of provider cancellation compliance, and strictly revalidated
before publication. -/
def restoreCachedOverlay (context : String) (snapEnv : Environment)
    (expectedId : AnalysisId) (slot : SessionSlot) (cancelTk : Server.RequestCancellationToken)
    (isFrontierStillCurrent : BaseIO Bool) : BaseIO (Option ActiveOverlay) := do
  if ← cancelTk.wasCancelled then return none
  if ← slot.retired.get then return none
  if !(← isFrontierStillCurrent) then return none
  let some registered := (liveContextsExt.getState snapEnv)[context]? | return none
  let some prefixState := (livePrefixExt.getState snapEnv)[context]? | return none
  unless prefixState.registrationId == registered.registrationId &&
      prefixState.activeAnalysisId? == some expectedId &&
      !prefixState.requests.isEmpty do
    return none
  if let some u := registered.config.options.cancel? then
    if ← u.isCancelled then return none
  let some state ← slot.stateRef.get | return none
  unless state.registrationId == registered.registrationId do return none
  unless ← state.session.client.isAlive do return none
  let items := prefixState.requests.map fun r => ⟨r.key, r.kind, r.text⟩
  let some preCacheKey := findCacheKeyByAnalysisId? state expectedId items | return none
  let _ := preCacheKey
  -- Lock order: `slot.restoreLock` -> non-blocking `tryAcquireSlot` (`slot.inUse`).
  let reservation ← slot.restoreLock.atomically do
    if let some active ← slot.activeRef.get then
      if active.analysisId == expectedId then
        return RestoreReservation.alreadyActive active
    if ← slot.retired.get then
      return .unavailable
    if let some existing ← get then
      if existing.analysisId == expectedId &&
          existing.registrationId == registered.registrationId &&
          existing.sessionId == state.sessionId &&
          !(← existing.cancel.isCancelled) &&
          !(← IO.hasFinished existing.result.result?) then
        return .joined existing
      else
        existing.cancel.cancel
        set (none : Option PendingRestore)
    if !(← tryAcquireSlot slot) then
      return .unavailable
    if ← slot.retired.get then
      releaseSlot slot
      return .unavailable
    if let some active ← slot.activeRef.get then
      if active.analysisId == expectedId then
        releaseSlot slot
        return .alreadyActive active
    let some lockedState ← slot.stateRef.get | do
      releaseSlot slot
      return .unavailable
    unless lockedState.sessionId == state.sessionId &&
        lockedState.registrationId == registered.registrationId do
      releaseSlot slot
      return .unavailable
    let some cacheKey := findCacheKeyByAnalysisId? lockedState expectedId items | do
      releaseSlot slot
      return .unavailable
    let restoreId ← allocGeneration
    let cancel ← Std.CancellationToken.new
    let result ← IO.Promise.new
    let timeoutMs := effectiveRestoreTimeoutMs registered.config.options
      lockedState.session.client.config.timeoutMs
    let deadlineMs := (← IO.monoMsNow) + timeoutMs
    let pending : PendingRestore := {
      restoreId, analysisId := expectedId
      registrationId := registered.registrationId
      sessionId := lockedState.sessionId
      cancel, result, deadlineMs }
    set (some pending)
    return .started pending lockedState cacheKey
  match reservation with
  | .alreadyActive active => return some active
  | .unavailable => return none
  | .joined existing => awaitPendingRestore existing cancelTk registered.config.options.cancel?
  | .started pending lockedState cacheKey =>
    -- Attach initiator edit cancellation before spawning the dedicated worker task.
    onEditCancelled cancelTk pending.cancel.cancel
    if ← cancelTk.wasCancelledByEdit then
      pending.cancel.cancel
    let _ ← BaseIO.asTask (prio := .dedicated) do
      let publishedRef ← IO.mkRef (none : Option ActiveOverlay)
      try
        let doneRef ← IO.mkRef false
        let watchdog ← IO.asTask (prio := .dedicated) do
          repeat
            if ← doneRef.get then break
            if ← pending.cancel.isCancelled then break
            if let some u := registered.config.options.cancel? then
              if ← u.isCancelled then
                pending.cancel.cancel
                break
            if (← IO.monoMsNow) ≥ pending.deadlineMs then
              pending.cancel.cancel
              break
            IO.sleep 10
          -- Allow a short grace period for cooperative providers to unwind and
          -- preserve the warm session. If the worker stays blocked past the grace
          -- window, retire & detach the slot (unblocking subsequent elaboration
          -- immediately while preserving single-writer ownership of the old slot)
          -- and close the hung transport on a dedicated task.
          if !(← doneRef.get) then
            let graceDeadline := (← IO.monoMsNow) + restoreCancelGraceMs
            while !(← doneRef.get) && (← IO.monoMsNow) < graceDeadline do
              IO.sleep 5
            if !(← doneRef.get) then
              let closeTask ← BaseIO.asTask (prio := .dedicated) do
                lockedState.session.client.close
              retireSlotAbandoned slot closeTask
              detachAndRecordAbandoned context slot closeTask
        try
          let runRestore : EIO ClientError (Option ActiveOverlay) := do
            let checkCancel : EIO ClientError Unit := do
              if ← pending.cancel.isCancelled then
                throw <| ClientError.cancelled "restore"
              if let some u := registered.config.options.cancel? then
                if ← u.isCancelled then
                  pending.cancel.cancel
                  throw <| ClientError.cancelled "restore"
              if (← IO.monoMsNow) ≥ pending.deadlineMs then
                pending.cancel.cancel
                throw <| ClientError.deadline "restore"
            checkCancel
            if ← slot.retired.get then return none
            if !(← isFrontierStillCurrent) then return none
            let some profile ← validateResolvedProfile context registered cacheKey lockedState checkCancel
              | return none
            -- Invalidate the published active overlay right before mutating the overlay session.
            slot.activeRef.set none
            let checkedProfile : ContextProfile := { profile with
              overlay := do
                let prepared ← profile.overlay
                checkCancel
                return prepared }
            let some analysis ← lockedState.session.restoreOverlay checkedProfile
                prefixState.requests (some pending.cancel) | return none
            -- Strict pre-publication revalidation (including fresh provider resolution,
            -- canonical client configuration, and transport health after readiness).
            checkCancel
            if ← slot.retired.get then return none
            let some curState ← slot.stateRef.get | return none
            unless curState.sessionId == lockedState.sessionId &&
                curState.registrationId == registered.registrationId do
              return none
            let some freshProfile ← validateResolvedProfile context registered cacheKey lockedState checkCancel
              | return none
            if ← slot.retired.get then return none
            if !(← isFrontierStillCurrent) then return none
            checkCancel
            let generation ← allocGeneration
            let hoverTimeoutMs := registered.config.options.requestTimeoutMs?.getD
              (min defaultLiveHoverTimeoutMs freshProfile.client.timeoutMs)
            let active : ActiveOverlay := {
              analysisId := expectedId, generation, analysis, hoverTimeoutMs }
            slot.activeRef.set (some active)
            return some active
          match ← runRestore.toBaseIO with
          | .ok res? => publishedRef.set res?
          | .error _ => publishedRef.set none
        finally
          doneRef.set true
          discard <| IO.wait watchdog
      finally
        pending.result.resolve (← publishedRef.get)
        releaseSlot slot
        slot.restoreLock.atomically do
          if let some cur ← get then
            if cur.restoreId == pending.restoreId then
              set (none : Option PendingRestore)
    awaitPendingRestore pending cancelTk registered.config.options.cancel? (attachEditCancel := false)

end SessionPrivate

public section

/-- Register a live Rosetta prover profile for `context` in the current
document environment (non-persistent; never written to `.olean` files).
Re-registering bumps the context revision, clears any latched startup failure
and active hover identity for `context`, and invalidates cached snapshots
automatically. Accumulated prefix requests are preserved if the new profile
keeps the same `languageId` and reset automatically if `languageId` changes. -/
def registerLiveContext {m : Type → Type} [Monad m] [MonadEnv m] [MonadLiftT BaseIO m]
    (context : String) (config : LiveContextConfig) : m Unit := do
  let registrationId ← (SessionPrivate.allocRegistrationId : BaseIO Nat)
  modifyEnv fun env =>
    let env := SessionPrivate.liveContextsExt.setState env <|
      (SessionPrivate.liveContextsExt.getState env).insert context { registrationId, config }
    match (SessionPrivate.livePrefixExt.getState env)[context]? with
    | some st =>
      SessionPrivate.livePrefixExt.setState env <| (SessionPrivate.livePrefixExt.getState env).insert context
        { st with registrationId, analysisId? := none, startupFailed := false }
    | none => env

/-- Convenience wrapper over `registerLiveContext` for static prover profiles:
passes `context` to `mkProfile` lazily so the context key is written only once. -/
def registerLiveProfile {m : Type → Type} [Monad m] [MonadEnv m] [MonadLiftT BaseIO m]
    (context : String) (mkProfile : String → EIO ClientError ContextProfile)
    (options : LiveAnalysisOptions := {}) : m Unit :=
  registerLiveContext context (LiveContextConfig.ofProfile (mkProfile context) options)

/-- Close and retire the persistent live Rosetta session for `context`, if open
(including any watchdog-retired hung session whose `CloseReport` has not yet been
observed), returning its combined `CloseReport` so teardown failures remain
observable. Detaches the current slot from the pool before retiring it, so a
concurrent call for `context` allocates a fresh slot rather than sharing the
retiring session. -/
def closeLiveSession (context : String) : BaseIO (Option CloseReport) := do
  let (slot?, detached) ← SessionPrivate.liveSessionPool.atomically do
    let pool ← get
    let slot? := pool.slots[context]?
    let (matching, rest) := pool.detachedCloses.partition (·.1 == context)
    set ({ slots := pool.slots.erase context, detachedCloses := rest } : SessionPrivate.LiveSlotPool)
    return (slot?, matching.map (·.2))
  let mut reports : Array CloseReport := #[]
  for closeTask in detached do
    reports := reports.push (← IO.wait closeTask)
  if let some slot := slot? then
    if let some report ← SessionPrivate.retireAndCloseSlot slot then
      reports := reports.push report
  return SessionPrivate.mergeCloseReports? reports

/-- Close and retire all persistent live Rosetta sessions currently registered in
this process (including any watchdog-retired hung sessions whose `CloseReport`s
have not yet been observed), returning each closed session's context name and
`CloseReport`. Detaches existing slots before retiring them. -/
def closeLiveSessions : BaseIO (Array (String × CloseReport)) := do
  let (entries, detached) ← SessionPrivate.liveSessionPool.atomically do
    let pool ← get
    set ({} : SessionPrivate.LiveSlotPool)
    return (pool.slots.toArray, pool.detachedCloses)
  let mut reports : Array (String × CloseReport) := #[]
  for (context, closeTask) in detached do
    reports := reports.push (context, ← IO.wait closeTask)
  for (context, slot) in entries do
    if let some report ← SessionPrivate.retireAndCloseSlot slot then
      reports := reports.push (context, report)
  return reports

namespace Internal

/-- Read-only test probe returning the active `AnalysisId` tag for `context` in `env`, if any. -/
def livePrefixAnalysisId? (env : Environment) (context : String) : Option Nat :=
  ((SessionPrivate.livePrefixExt.getState env)[context]? >>=
    SessionPrivate.LivePrefixState.activeAnalysisId?).map (·.id)

/-- Read-only test probe returning the current prefix cache entry count for `context`. -/
def liveSessionCacheSize (context : String) : BaseIO Nat := do
  let some slot ← SessionPrivate.getSlot? context | return 0
  let some state ← slot.stateRef.get | return 0
  return state.cache.size

/-- Read-only test probe returning `(analysisId, generation)` of the published `ActiveOverlay`, if any. -/
def liveActiveOverlayIds? (context : String) : BaseIO (Option (Nat × Nat)) := do
  let some slot ← SessionPrivate.getSlot? context | return none
  let some active ← slot.activeRef.get | return none
  return some (active.analysisId.id, active.generation)

end Internal

end

end VersoRosetta
