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
deriving BEq, Inhabited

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

structure ChainPartition where
  providerKey : String
  languageId : String
  provenance : String
deriving BEq, Inhabited

structure CachedPrefix where
  analysisId : AnalysisId
  snapshot? : Option RequestSnapshot
  generatedErrors : Array Lsp.Diagnostic
deriving Inhabited

structure ChainEntry where
  item : PrefixItem
  analysisId? : Option AnalysisId := none
  /-- Cached snapshots for the prefix ending at this entry, keyed by `focusKey`. -/
  focuses : Std.HashMap String CachedPrefix := {}
deriving Inhabited

/-- Active-document prefix chain for one live session (`O(N)` retained
`PrefixItem`s, with per-`focusKey` snapshots and generated diagnostics stored
per distinct focus at each prefix). Preserves `0`-RPC prose edits over unchanged
prefixes (with no 256-entry FIFO cliff) and focus-only passes (`A, B, A, B`),
while evicting diverging historical branches before overlay mutation so ordinary
code edits and `Ctrl+Z` undos flow through normal `didChange` to the warm LSP
server. -/
structure LiveChain where
  partition : ChainPartition
  entries : Array ChainEntry := #[]
deriving Inhabited

def defaultLiveHoverTimeoutMs : Nat := 2000

structure LiveSessionState where
  sessionId : Nat
  registrationId : Nat
  session : DocumentSession
  chain? : Option LiveChain := none

structure SessionSlot where
  inUse : Std.Mutex Bool
  released : Std.Condvar
  retired : IO.Ref Bool
  stateRef : IO.Ref (Option LiveSessionState)
  activeRef : IO.Ref (Option ActiveOverlay)

initialize liveSessionSlots : Std.Mutex (Std.HashMap String SessionSlot) ←
  Std.Mutex.new {}

def getSlot? (context : String) : BaseIO (Option SessionSlot) :=
  liveSessionSlots.atomically do
    return (← get)[context]?

def getOrCreateSlot (context : String) : BaseIO SessionSlot :=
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

def isAnyCancelled (coreCancels : Array IO.CancelToken)
    (userCancel? : Option Std.CancellationToken) : BaseIO Bool := do
  for tk in coreCancels do
    if ← tk.isSet then return true
  if let some u := userCancel? then
    if ← u.isCancelled then return true
  return false

def tryAcquireSlot (slot : SessionSlot) : BaseIO Bool :=
  slot.inUse.atomically do
    if ← get then return false
    set true
    return true

def releaseSlot (slot : SessionSlot) : BaseIO Unit :=
  slot.inUse.atomically do
    set false
    slot.released.notifyAll

def acquireSlotBlocking (slot : SessionSlot) : BaseIO Unit :=
  slot.inUse.atomicallyOnce slot.released (return !(← get)) (set true)

def acquireSlot (slot : SessionSlot) (coreCancels : Array IO.CancelToken)
    (userCancel? : Option Std.CancellationToken) : EIO ClientError Unit := do
  if ← isAnyCancelled coreCancels userCancel? then
    throw <| ClientError.cancelled "analysis"
  if ← tryAcquireSlot slot then return ()
  if coreCancels.isEmpty && userCancel?.isNone then
    acquireSlotBlocking slot
  else
    -- Check original cancellation sources directly (avoiding worker-pool-dispatched
    -- `Selectable.one` / `CancellationToken.wait`) so `-j1` cancellation always completes
    -- before slot release regardless of which token fires.
    repeat
      IO.sleep 5
      if ← isAnyCancelled coreCancels userCancel? then
        throw <| ClientError.cancelled "analysis"
      if ← tryAcquireSlot slot then return ()

def withSlotLock (slot : SessionSlot) (coreCancels : Array IO.CancelToken)
    (userCancel? : Option Std.CancellationToken)
    (action : EIO ClientError α) : EIO ClientError α := do
  acquireSlot slot coreCancels userCancel?
  try action
  finally releaseSlot slot

def retireAndCloseSlot (slot : SessionSlot) : BaseIO (Option CloseReport) := do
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

private def LiveChain.prefixMatches (chain : LiveChain) (partition : ChainPartition)
    (items : Array PrefixItem) : Bool :=
  if items.isEmpty || chain.partition != partition || items.size > chain.entries.size then
    false
  else Id.run do
    for i in [:items.size] do
      if chain.entries[i]!.item != items[i]! then
        return false
    return true

def LiveChain.lookup? (chain : LiveChain) (partition : ChainPartition)
    (items : Array PrefixItem) (focusKey : String) : Option CachedPrefix :=
  if chain.prefixMatches partition items then
    chain.entries[items.size - 1]!.focuses[focusKey]?
  else none

/-- Within the same live session (`chain`, wiped on restart, close,
`registrationId` change, or uncached analysis) and only when `providerCacheKey?`
is `some providerKey`, reuse the existing `AnalysisId` if the active chain
already covers the exact structural prefix `(providerKey, languageId, provenance,
items)` (differing only in `focusKey`). Preserves live hover across identical
focus-only passes (`A, B, A, B`) while never reusing an `AnalysisId` on composed
text alone. -/
def LiveChain.findPrefixAnalysisId? (chain : LiveChain) (partition : ChainPartition)
    (items : Array PrefixItem) : Option AnalysisId :=
  if chain.prefixMatches partition items then
    chain.entries[items.size - 1]!.analysisId?
  else none

def LiveChain.cachedSnapshotCount (chain : LiveChain) : Nat :=
  chain.entries.foldl (init := 0) fun acc e => acc + e.focuses.size

/-- Trim `chain?` to its longest common prefix with `items` under `partition?`,
returning `none` when `partition?` is `none` (uncached analysis), the partition
changed, or no common prefix remains. Called before mutating the overlay so
recoverable failures or cancellations after `syncOverlay` never leave stale
branches cached. -/
def LiveChain.trimForMutation (chain? : Option LiveChain) (partition? : Option ChainPartition)
    (items : Array PrefixItem) : Option LiveChain :=
  match partition?, chain? with
  | some partition, some chain =>
    if chain.partition == partition then
      let limit := min chain.entries.size items.size
      let commonLen := Id.run do
        let mut i := 0
        while i < limit && chain.entries[i]!.item == items[i]! do
          i := i + 1
        return i
      if commonLen == 0 then none
      else some { chain with entries := chain.entries.extract 0 commonLen }
    else none
  | _, _ => none

def LiveChain.record (chain? : Option LiveChain) (partition : ChainPartition)
    (items : Array PrefixItem) (focusKey : String) (entry : CachedPrefix) :
    Option LiveChain :=
  if items.isEmpty then none
  else
    let k := items.size
    let baseEntries : Array ChainEntry :=
      match LiveChain.trimForMutation chain? (some partition) items with
      | some trimmed => trimmed.entries
      | none => #[]
    let entries := Id.run do
      let mut out := baseEntries
      for i in [baseEntries.size : k] do
        out := out.push { item := items[i]! }
      let lastIdx := k - 1
      let prev := out[lastIdx]!
      let updatedLast : ChainEntry := {
        prev with
        analysisId? := some entry.analysisId
        focuses := prev.focuses.insert focusKey entry }
      return out.set! lastIdx updatedLast
    some { partition, entries }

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
        let partition? : Option ChainPartition := providerCacheKey?.map fun providerKey => {
          providerKey
          languageId := profile.languageId
          provenance }
        let existing? ← slot.stateRef.get
        let reusable? ← match existing? with
          | some existing =>
            if (← existing.session.client.isAlive) && (← liftClient <| existing.session.client.matchesConfig profile.client) then
              if existing.registrationId == registered.registrationId then
                checkCancelledPost
                if let (some partition, some chain) := (partition?, existing.chain?) then
                  if let some hit := chain.lookup? partition items request.key then
                    -- Never establish active overlay identity from a cache hit alone:
                    -- `slot.activeRef` retains the last actually analyzed overlay.
                    return hit
                pure (some existing)
              else
                pure (some { existing with
                  registrationId := registered.registrationId
                  chain? := none })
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
          let runOnce (s : LiveSessionState) : EIO ClientError ((Bundle × Option ActiveAnalysis) × LiveSessionState) := do
            -- Invalidate the published active overlay and trim any diverging/uncached
            -- chain suffix before mutating the overlay session, so a recoverable
            -- failure or cancellation after `syncOverlay` never leaves stale history cached.
            slot.activeRef.set none
            let trimmed : LiveSessionState := {
              s with chain? := LiveChain.trimForMutation s.chain? partition? items }
            slot.stateRef.set (some trimmed)
            let res ← trimmed.session.analyze checkedProfile requests runOptions (focusKey? := some request.key)
            return (res, trimmed)
          let ((bundle, active?), activeState) ← match ← (runOnce state).toBaseIO with
            | .ok res => pure res
            | .error err =>
              let alive ← state.session.client.isAlive
              if !alive || isRestartableError err then
                liftClient <| closeSlotState slot state (some err)
                if isRestartableError err then
                  checkCancelledSlow
                  let restarted ← startFreshState registered.registrationId profile cancel?
                  slot.stateRef.set (some restarted)
                  match ← (runOnce restarted).toBaseIO with
                  | .ok res => pure res
                  | .error retryErr =>
                    if !(← restarted.session.client.isAlive) then
                      liftClient <| closeSlotState slot restarted (some retryErr)
                    throw <| PostAdmissionError.ofClientError retryErr
                else
                  throw <| PostAdmissionError.ofClientError err
              else
                throw <| PostAdmissionError.ofClientError err
          checkCancelledSlow
          let analysisId ← match partition?, activeState.chain? with
            | some partition, some chain =>
              match chain.findPrefixAnalysisId? partition items with
              | some existingId => pure existingId
              | none => allocAnalysisId
            | _, _ => allocAnalysisId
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
          let updated : LiveSessionState := match partition? with
            | some partition =>
              { activeState with
                chain? := LiveChain.record activeState.chain? partition items request.key entry }
            | none =>
              -- Uncached analysis mutated the overlay; clear any prior cached chain.
              { activeState with chain? := none }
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

/-- Close and retire the persistent live Rosetta session for `context`, if open,
returning its `CloseReport` so teardown failures remain observable. Detaches the
current slot from the pool before retiring it, so a concurrent call for `context`
allocates a fresh slot rather than sharing the retiring session. -/
def closeLiveSession (context : String) : BaseIO (Option CloseReport) := do
  let slot? ← SessionPrivate.liveSessionSlots.atomically do
    let map ← get
    let slot? := map[context]?
    set (map.erase context)
    return slot?
  match slot? with
  | some slot => SessionPrivate.retireAndCloseSlot slot
  | none => return none

/-- Close and retire all persistent live Rosetta sessions currently registered in
this process, returning each closed session's context name and `CloseReport`.
Detaches existing slots before retiring them. -/
def closeLiveSessions : BaseIO (Array (String × CloseReport)) := do
  let entries ← SessionPrivate.liveSessionSlots.atomically do
    let map ← get
    set ({} : Std.HashMap String SessionPrivate.SessionSlot)
    return map.toArray
  let mut reports := #[]
  for (context, slot) in entries do
    if let some report ← SessionPrivate.retireAndCloseSlot slot then
      reports := reports.push (context, report)
  return reports

namespace Internal

/-- Read-only test probe returning the active `AnalysisId` tag for `context` in `env`, if any. -/
def livePrefixAnalysisId? (env : Environment) (context : String) : Option Nat :=
  ((SessionPrivate.livePrefixExt.getState env)[context]? >>=
    SessionPrivate.LivePrefixState.activeAnalysisId?).map (·.id)

/-- Read-only test probe returning the current cached snapshot count for `context`. -/
def liveSessionCacheSize (context : String) : BaseIO Nat := do
  let some slot ← SessionPrivate.getSlot? context | return 0
  let some state ← slot.stateRef.get | return 0
  return state.chain?.map SessionPrivate.LiveChain.cachedSnapshotCount |>.getD 0

/-- Read-only test probe returning `(analysisId, generation)` of the published `ActiveOverlay`, if any. -/
def liveActiveOverlayIds? (context : String) : BaseIO (Option (Nat × Nat)) := do
  let some slot ← SessionPrivate.getSlot? context | return none
  let some active ← slot.activeRef.get | return none
  return some (active.analysisId.id, active.generation)

end Internal

end

end VersoRosetta
