/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Rosetta
import Rosetta.FileUri
public import Lean

namespace VersoRosetta
open Lean Rosetta

public section

/-- Controls for a live Rosetta editor session (`rosetta.live = true`).
Field defaults always disable speculative per-token code-block queries (served
on demand by `textDocument/hover` instead) and omit batch-only definition
capture, so partial overrides such as `{ requestTimeoutMs? := some 2000 }`
never re-enable eager code-block hover bursts. Explicit `{lspRef}` references
remain eagerly queried. Cancellation is driven automatically by Lean's
`Core.Context.cancelTk?`. -/
structure LiveAnalysisOptions where
  /-- Deadline for each feature request in milliseconds (defaults to
  `ClientConfig.timeoutMs` during elaboration and `min 2000 client.timeoutMs`
  for on-demand live hover). -/
  requestTimeoutMs? : Option Nat := none

/-- Convert live options into core `AnalysisOptions` with speculative
code-block queries and definitions disabled. -/
def LiveAnalysisOptions.toAnalysisOptions (options : LiveAnalysisOptions)
    (cancel? : Option Std.CancellationToken := none) : AnalysisOptions :=
  { maxQueriesPerCodeBlock := 0
    includeDefinitions := false
    requestTimeoutMs? := options.requestTimeoutMs?
    cancel? }

/-- Live analysis provider for one Rosetta context key while editing in the
Lean server (`rosetta.live = true` and `Elab.inServer = true`).
Registration is the explicit cache-invalidation boundary: re-registering a
context via `registerLiveContext` or `registerLiveProfile` invalidates cached
snapshots and clears any latched startup failure while reusing a healthy
matching `Client`. Because `profile` is effectful, providers that vary
cache-relevant inputs not captured by `ClientConfig`, `languageId`, or
`provenance` (such as preambles or imports) must re-register to invalidate
cached snapshots. -/
structure LiveContextConfig where
  profile : EIO ClientError ContextProfile
  options : LiveAnalysisOptions := {}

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

initialize nextLiveId : Std.Mutex Nat ← Std.Mutex.new 0

def allocId : BaseIO Nat :=
  nextLiveId.atomically do
    let id ← get
    set (id + 1)
    return id

def allocAnalysisId : BaseIO AnalysisId :=
  return ⟨← allocId⟩

initialize liveContextsExt : EnvExtension (Std.HashMap String RegisteredLiveContext) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

initialize livePrefixExt : EnvExtension (Std.HashMap String LivePrefixState) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

initialize liveSourceExcerptsExt : EnvExtension (Std.HashMap String SourceExcerptSnapshot) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

structure ChainPartition where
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
  /-- Cached snapshot for the prefix ending at this entry (when focused on `item.key`). -/
  cached? : Option CachedPrefix := none
deriving Inhabited

/-- Active-document prefix chain for one live session (`O(N)` retained
`PrefixItem`s, storing at most one snapshot per prefix step). Preserves `0`-RPC
prose edits over unchanged tail-focused prefixes (with no 256-entry FIFO cliff),
while evicting diverging historical branches before overlay mutation so ordinary
code edits and `Ctrl+Z` undos flow through normal `didChange` to the warm LSP
server. -/
structure LiveChain where
  partition : ChainPartition
  entries : Array ChainEntry := #[]
deriving Inhabited

def defaultLiveHoverTimeoutMs : Nat := 2000

def maxCachedExcerpts : Nat := 256

structure FileFingerprint where
  path : System.FilePath
  sec : Int
  nsec : UInt32
  byteSize : UInt64
deriving BEq

structure CachedExcerpt where
  partition : ChainPartition
  target : SourceTarget
  snapshot : SourceSnapshot
  fingerprint : FileFingerprint

def resolveWorkspaceFile? (root : System.FilePath) (relPath : String) :
    BaseIO (Option System.FilePath) := do
  match ← (IO.FS.realPath (root / relPath)).toBaseIO with
  | .ok canonical =>
    if !isWithinDirectory root canonical then return none
    match ← canonical.metadata.toBaseIO with
    | .ok m => if m.type == .file then return some canonical else return none
    | .error _ => return none
  | .error _ => return none

def fileFingerprintOfPath? (path : System.FilePath) : BaseIO (Option FileFingerprint) := do
  match ← path.metadata.toBaseIO with
  | .ok m =>
    if m.type == .file then
      return some { path, sec := m.modified.sec, nsec := m.modified.nsec, byteSize := m.byteSize }
    else return none
  | .error _ => return none

def cachedExcerptFresh (root : System.FilePath) (target : SourceTarget)
    (cached : CachedExcerpt) : BaseIO Bool := do
  match target with
  | .file relPath _ | .fileLines relPath _ _ =>
    let some currentPath ← resolveWorkspaceFile? root relPath | return false
    unless currentPath == cached.fingerprint.path do return false
    match ← fileFingerprintOfPath? cached.fingerprint.path with
    | some current => return current == cached.fingerprint
    | none => return false
  | .symbol .. | .definition .. => return false

/-- Compute a verified `FileFingerprint` for workspace-relative `.file` /
`.fileLines` snapshots, refusing to cache server-resolved `.symbol` /
`.definition` targets (which depend on workspace indexing), non-local URIs,
retargeted/escaping symlinks, in-flight edits, or snapshots whose on-disk slice
no longer matches `snapshot.text`. -/
def verifiedExcerptFingerprint? (root : System.FilePath) (target : SourceTarget)
    (beforeFp? : Option FileFingerprint) (snapshot : SourceSnapshot) :
    BaseIO (Option FileFingerprint) := do
  let relPath ← match target with
    | .file relPath _ | .fileLines relPath _ _ => pure relPath
    | .symbol .. | .definition .. => return none
  let some beforeFp := beforeFp? | return none
  let some rawPath := localFileUriPath? snapshot.uri | return none
  let canonical ← match ← (IO.FS.realPath rawPath).toBaseIO with
    | .ok p => pure p
    | .error _ => return none
  let some currentPath ← resolveWorkspaceFile? root relPath | return none
  unless currentPath == canonical && beforeFp.path == canonical do return none
  let some fp1 ← fileFingerprintOfPath? canonical | return none
  unless beforeFp == fp1 do return none
  let diskText ← match ← (IO.FS.readFile canonical).toBaseIO with
    | .ok t => pure t
    | .error _ => return none
  let diskIndex := SourceIndex.ofString diskText
  let some (startByte, stopByte) := diskIndex.byteRange? snapshot.range | return none
  unless String.Pos.Raw.extract diskText ⟨startByte⟩ ⟨stopByte⟩ == snapshot.text do
    return none
  let some fp2 ← fileFingerprintOfPath? canonical | return none
  unless fp2 == fp1 do return none
  return some fp1

structure LiveSessionState where
  registrationId : Nat
  session : DocumentSession
  chain? : Option LiveChain := none
  excerpts : Std.HashMap String CachedExcerpt := {}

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

def isAnyCancelled (coreCancels : Array IO.CancelToken) : BaseIO Bool := do
  for tk in coreCancels do
    if ← tk.isSet then return true
  return false

def checkCancelled {ε : Type} (mkCancelled : String → ε)
    (coreCancels : Array IO.CancelToken) : EIO ε Unit := do
  if ← isAnyCancelled coreCancels then
    throw <| mkCancelled "analysis"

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

/-- Acquire `slot`, waking immediately via `IO.CancelToken.onSet` (`sync := true`)
if any token in `coreCancels` fires — zero polling, and a blocked waiter can
cancel under `-j1`. Sets a waiter-local `cancelled` ref under `slot.inUse`
before notifying because `IO.CancelToken.set` runs `onSet` callbacks before
flipping `isSet`. -/
def acquireSlot (slot : SessionSlot) (coreCancels : Array IO.CancelToken) :
    EIO ClientError Unit := do
  checkCancelled ClientError.cancelled coreCancels
  if ← tryAcquireSlot slot then return ()
  if coreCancels.isEmpty then
    acquireSlotBlocking slot
    return ()
  let done ← IO.mkRef false
  let cancelled ← IO.mkRef false
  for tk in coreCancels do
    tk.onSet do
      unless ← done.get do
        slot.inUse.atomically do
          cancelled.set true
          slot.released.notifyAll
  let acquired ← try
      slot.inUse.atomicallyOnce slot.released
        (do return !(← get) || (← cancelled.get) || (← isAnyCancelled coreCancels))
        (do
          if (← cancelled.get) || (← isAnyCancelled coreCancels) then
            return false
          set true
          return true)
    finally
      done.set true
  unless acquired do
    throw <| ClientError.cancelled "analysis"

def withSlotLock (slot : SessionSlot) (coreCancels : Array IO.CancelToken)
    (action : EIO ClientError α) : EIO ClientError α := do
  acquireSlot slot coreCancels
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
  if items.back?.any (·.key == focusKey) && chain.prefixMatches partition items then
    chain.entries[items.size - 1]!.cached?
  else none

def LiveChain.cachedSnapshotCount (chain : LiveChain) : Nat :=
  chain.entries.foldl (init := 0) fun acc e => if e.cached?.isSome then acc + 1 else acc

/-- Trim `chain?` to its longest strict common prefix with `items` (at most
`items.size - 1` entries) under `partition`, returning `none` when the
partition changed or no common prefix remains. Called before mutating the
overlay so recoverable failures, non-tail focus passes, or cancellations after
`syncOverlay` never leave stale branches cached. -/
def LiveChain.trimForMutation (chain? : Option LiveChain) (partition : ChainPartition)
    (items : Array PrefixItem) : Option LiveChain :=
  match chain? with
  | some chain =>
    if chain.partition == partition && !items.isEmpty then
      let limit := min chain.entries.size (items.size - 1)
      let commonLen := Id.run do
        let mut i := 0
        while i < limit && chain.entries[i]!.item == items[i]! do
          i := i + 1
        return i
      if commonLen == 0 then none
      else some { chain with entries := chain.entries.extract 0 commonLen }
    else none
  | none => none

/-- Append `entry` onto a chain already trimmed to a strict common prefix of
`items` under `partition` by `LiveChain.trimForMutation` (avoiding a second
prefix scan on publication). Non-tail focus passes keep the trimmed prefix. -/
def LiveChain.appendTrimmed (trimmed? : Option LiveChain) (partition : ChainPartition)
    (items : Array PrefixItem) (focusKey : String) (entry : CachedPrefix) :
    Option LiveChain :=
  if items.isEmpty then none
  else if !items.back?.any (·.key == focusKey) then
    trimmed?
  else
    let k := items.size
    let baseEntries : Array ChainEntry :=
      match trimmed? with
      | some trimmed =>
        if trimmed.partition == partition && trimmed.entries.size < k then
          trimmed.entries
        else #[]
      | none => #[]
    let entries := Id.run do
      let mut out := baseEntries
      for i in [baseEntries.size : k - 1] do
        out := out.push { item := items[i]! }
      return out.push { item := items[k - 1]!, cached? := some entry }
    some { partition, entries }

structure PostAdmissionError where
  err : ClientError
  failedCmd? : Option String := none

def PostAdmissionError.ofClientError (err : ClientError) : PostAdmissionError :=
  { err }

private def liftClient (act : EIO ClientError α) : EIO PostAdmissionError α :=
  act.adapt PostAdmissionError.ofClientError

private def checkCancelledPost (coreCancels : Array IO.CancelToken) :
    EIO PostAdmissionError Unit :=
  checkCancelled (fun op => PostAdmissionError.ofClientError (ClientError.cancelled op)) coreCancels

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
    let session ← DocumentSession.new client
    return { registrationId, session }
  | .error err =>
    let failedCmd? := if err matches .cancelled _ then none else some profile.client.command
    throw { err, failedCmd? }

def isTransportRestartError : ClientError → Bool
  | .disconnected | .closed => true
  | _ => false

/-- Bridge `Core.Context` `IO.CancelToken`s into a single `Std.CancellationToken`
using push-based `IO.CancelToken.onSet` (`sync := true`, zero polling threads). -/
def bridgeCoreCancels (coreCancels : Array IO.CancelToken) :
    BaseIO (Option Std.CancellationToken) := do
  if coreCancels.isEmpty then return none
  let combined ← Std.CancellationToken.new
  for tk in coreCancels do
    tk.onSet combined.cancel
    if ← tk.isSet then combined.cancel
  return some combined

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

structure AdmittedPrefix where
  profile : ContextProfile
  prefixMeta : ResolvedPrefixMeta
  items : Array PrefixItem
  partition : ChainPartition

inductive AdmissionResult where
  | early (outcome : LiveRunOutcome)
  | admitted (info : AdmittedPrefix)

/-- Resolve `registered.config.profile` once, validate context key and optional
`checkProfile?`, compute language-isolated prefix admission, and apply startup
failure latching. -/
def admitPrefix (context : String) (registered : RegisteredLiveContext)
    (prevState : LivePrefixState) (request : Request) (coreCancels : Array IO.CancelToken)
    (checkProfile? : Option (ContextProfile → Except String Unit)) :
    EIO ClientError AdmissionResult := do
  checkCancelled ClientError.cancelled coreCancels
  let profile ← registered.config.profile
  checkCancelled ClientError.cancelled coreCancels
  unless profile.key == context do
    throw <| ClientError.invalidInput
      s!"live profile key '{profile.key}' does not match registered context '{context}'"
  if let some checkProfile := checkProfile? then
    match checkProfile profile with
    | .ok () => checkCancelled ClientError.cancelled coreCancels
    | .error msg =>
      checkCancelled ClientError.cancelled coreCancels
      return .early (.profileRejected msg)
  checkCancelled ClientError.cancelled coreCancels
  let languageChanged := prevState.languageId?.any (· != profile.languageId)
  let basePrefix := if languageChanged then #[] else prevState.requests
  let (requests, isDuplicate) ← match basePrefix.find? (·.key == request.key) with
    | some prev =>
      if prev == request then
        pure (basePrefix, true)
      else
        return .early (.conflict request.key)
    | none =>
      pure (basePrefix.push request, false)
  -- Keep startup failures latched while the resolved language is unchanged
  -- (avoiding repeated spawns of a missing binary), but unlatch and reuse
  -- this exact resolved profile whenever `profile.languageId` changes.
  if prevState.startupFailed && !languageChanged then
    return .early (.latched requests isDuplicate)
  let prefixMeta : ResolvedPrefixMeta := {
    requests, isDuplicate, languageId := profile.languageId, resetGenErrors := languageChanged }
  let items := requests.map fun r => ⟨r.key, r.kind, r.text⟩
  let partition : ChainPartition := {
    languageId := profile.languageId
    provenance := profile.provenance.compress }
  return .admitted { profile, prefixMeta, items, partition }

inductive SessionSelection (α : Type) where
  | cacheHit (value : α)
  | ready (state : LiveSessionState) (cancel? : Option Std.CancellationToken)

/-- Shared session acquisition policy: reuse a healthy, config-matching session
(invoking `lookupCache?` when `registrationId` matches), reset caches on
re-registration, or retire any incompatible session and start fresh. -/
def ensureLiveSession (slot : SessionSlot) (registrationId : Nat) (profile : ContextProfile)
    (coreCancels : Array IO.CancelToken)
    (lookupCache? : LiveSessionState → BaseIO (Option α)) :
    EIO PostAdmissionError (SessionSelection α) := do
  let existing? ← slot.stateRef.get
  let reusable? ← match existing? with
    | some existing =>
      if (← existing.session.client.isAlive) &&
          (← liftClient <| existing.session.client.matchesConfig profile.client) then
        if existing.registrationId == registrationId then
          checkCancelledPost coreCancels
          if let some hit ← lookupCache? existing then
            return .cacheHit hit
          pure (some existing)
        else
          pure (some { existing with registrationId, chain? := none, excerpts := {} })
      else
        pure none
    | none => pure none
  checkCancelledPost coreCancels
  let cancel? ← bridgeCoreCancels coreCancels
  let state ← match reusable? with
    | some state => pure state
    | none =>
      if let some existing := existing? then
        checkCancelledPost coreCancels
        liftClient <| closeSlotState slot existing
      checkCancelledPost coreCancels
      startFreshState registrationId profile cancel?
  slot.stateRef.set (some state)
  return .ready state cancel?

/-- Recover an exhausted scoped `.documentCleanup` failure by retrying
`retryDocumentClose` once on an alive client or retiring the wedged session,
while always preserving the cleanup failure for the caller so subsequent
operations never remain stuck on `.awaitingClose`. -/
private def recoverDocumentCleanup (slot : SessionSlot) (state : LiveSessionState)
    (err : ClientError) : EIO PostAdmissionError Unit := do
  match err with
  | .documentCleanup uri version _ _ =>
    if ← state.session.client.isAlive then
      match ← (state.session.client.retryDocumentClose uri version).toBaseIO with
      | .ok () => throw <| PostAdmissionError.ofClientError err
      | .error _ =>
        liftClient <| closeSlotState slot state (some err)
        throw <| PostAdmissionError.ofClientError err
    else
      liftClient <| closeSlotState slot state (some err)
      throw <| PostAdmissionError.ofClientError err
  | _ => pure ()

private def recoverSessionTransportFailure (slot : SessionSlot) (registrationId : Nat)
    (profile : ContextProfile) (state : LiveSessionState)
    (coreCancels : Array IO.CancelToken) (cancel? : Option Std.CancellationToken)
    (err : ClientError) (runOnce : LiveSessionState → EIO ClientError (α × LiveSessionState)) :
    EIO PostAdmissionError (α × LiveSessionState) := do
  liftClient <| closeSlotState slot state (some err)
  -- Callers invoke `recoverSessionTransportFailure` only when the transport is already dead
  -- or returned `.disconnected`/`.closed`, so `.staleDocument` reaching here means
  -- transport death coincided with stale-document reporting and warrants one restart.
  unless isTransportRestartError err || (err matches .staleDocument ..) do
    throw <| PostAdmissionError.ofClientError err
  checkCancelledPost coreCancels
  let restarted ← startFreshState registrationId profile cancel?
  slot.stateRef.set (some restarted)
  match ← (runOnce restarted).toBaseIO with
  | .ok res => return res
  | .error retryErr =>
    recoverDocumentCleanup slot restarted retryErr
    if !(← restarted.session.client.isAlive) then
      liftClient <| closeSlotState slot restarted (some retryErr)
    throw <| PostAdmissionError.ofClientError retryErr

/-- Run an operation on `state` with shared recovery policy:
1. `.documentCleanup` retries `retryDocumentClose` or retires the wedged session
   while preserving the cleanup error (never leaving `.awaitingClose` behind).
2. `.staleDocument` on an alive client resets the `DocumentSession` locally and
   retries once without cold-restarting the LSP server.
3. Terminal transport death (`!alive` or `.disconnected`/`.closed`) restarts
   the server once. -/
def runOnSessionWithRecovery (slot : SessionSlot) (registrationId : Nat)
    (profile : ContextProfile) (state : LiveSessionState)
    (coreCancels : Array IO.CancelToken) (cancel? : Option Std.CancellationToken)
    (runOnce : LiveSessionState → EIO ClientError (α × LiveSessionState)) :
    EIO PostAdmissionError (α × LiveSessionState) := do
  match ← (runOnce state).toBaseIO with
  | .ok res => return res
  | .error err =>
    recoverDocumentCleanup slot state err
    let alive ← state.session.client.isAlive
    if alive && (err matches .staleDocument ..) then
      let clearedState : LiveSessionState := { state with chain? := none, excerpts := {} }
      slot.activeRef.set none
      slot.stateRef.set (some clearedState)
      match ← clearedState.session.release.toBaseIO with
      | .ok () | .error (.staleDocument ..) => pure ()
      | .error relErr =>
        if !(← clearedState.session.client.isAlive) || isTransportRestartError relErr then
          return ← recoverSessionTransportFailure slot registrationId profile clearedState
            coreCancels cancel? relErr runOnce
        throw <| PostAdmissionError.ofClientError relErr
      checkCancelledPost coreCancels
      match ← (runOnce clearedState).toBaseIO with
      | .ok res => return res
      | .error retryErr =>
        recoverDocumentCleanup slot clearedState retryErr
        if !(← clearedState.session.client.isAlive) || isTransportRestartError retryErr then
          return ← recoverSessionTransportFailure slot registrationId profile clearedState
            coreCancels cancel? retryErr runOnce
        throw <| PostAdmissionError.ofClientError retryErr
    else if !alive || isTransportRestartError err then
      recoverSessionTransportFailure slot registrationId profile state
        coreCancels cancel? err runOnce
    else
      throw <| PostAdmissionError.ofClientError err

def runOnceOnState (slot : SessionSlot) (state : LiveSessionState) (admitted : AdmittedPrefix)
    (requestKey : String) (runOptions : AnalysisOptions) :
    EIO ClientError ((Bundle × Option ActiveAnalysis) × LiveSessionState) := do
  -- Invalidate the published active overlay and trim any diverging chain suffix
  -- before mutating the overlay session, so a recoverable failure or cancellation
  -- after `syncOverlay` never leaves stale history cached.
  slot.activeRef.set none
  let trimmed : LiveSessionState := {
    state with chain? := LiveChain.trimForMutation state.chain? admitted.partition admitted.items }
  slot.stateRef.set (some trimmed)
  let res ← trimmed.session.analyze admitted.profile admitted.prefixMeta.requests runOptions
    (focusKey? := some requestKey)
  return (res, trimmed)

def publishAnalysisResult (slot : SessionSlot) (activeState : LiveSessionState)
    (admitted : AdmittedPrefix) (requestKey : String) (options : LiveAnalysisOptions)
    (bundle : Bundle) (active? : Option ActiveAnalysis) : BaseIO CachedPrefix := do
  let analysisId ← allocAnalysisId
  if let some analysis := active? then
    let hoverTimeoutMs := options.requestTimeoutMs?.getD
      (min defaultLiveHoverTimeoutMs admitted.profile.client.timeoutMs)
    slot.activeRef.set (some { analysisId, analysis, hoverTimeoutMs })
  let generatedErrors := match bundle.contexts[0]? with
    | some ctxObs => ctxObs.generatedDiagnostics.filter (·.severity? == some .error)
    | none => #[]
  let entry : CachedPrefix := {
    analysisId
    snapshot? := bundle.requests.find? (·.key == requestKey)
    generatedErrors }
  let updated : LiveSessionState := {
    activeState with
    chain? := LiveChain.appendTrimmed activeState.chain? admitted.partition admitted.items requestKey entry }
  slot.stateRef.set (some updated)
  return entry

def analyzeLivePrefix (context : String) (registered : RegisteredLiveContext)
    (prevState : LivePrefixState) (request : Request) (coreCancels : Array IO.CancelToken)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none) :
    BaseIO LiveRunOutcome := do
  let options := registered.config.options
  repeat
    if ← isAnyCancelled coreCancels then
      return .cancelled
    let slot ← getOrCreateSlot context
    let outcome ← (withSlotLock slot coreCancels do
      if ← slot.retired.get then
        return none
      match ← admitPrefix context registered prevState request coreCancels checkProfile? with
      | .early res => return some res
      | .admitted admitted =>
        let postAdmission : EIO PostAdmissionError CachedPrefix := do
          let lookupCache? (existing : LiveSessionState) : BaseIO (Option CachedPrefix) :=
            -- Never establish active overlay identity from a cache hit alone:
            -- `slot.activeRef` retains the last actually analyzed overlay.
            pure <| existing.chain?.bind (·.lookup? admitted.partition admitted.items request.key)
          match ← ensureLiveSession slot registered.registrationId admitted.profile coreCancels lookupCache? with
          | .cacheHit entry => return entry
          | .ready state cancel? =>
            let runOptions := options.toAnalysisOptions cancel?
            let ((bundle, active?), activeState) ←
              runOnSessionWithRecovery slot registered.registrationId admitted.profile state
                coreCancels cancel? (fun st => runOnceOnState slot st admitted request.key runOptions)
            checkCancelledPost coreCancels
            publishAnalysisResult slot activeState admitted request.key options bundle active?
        match ← postAdmission.toBaseIO with
        | .ok entry => return some (.ok entry admitted.prefixMeta)
        | .error { err := .cancelled _, .. } => return some .cancelled
        | .error { err, failedCmd? } => return some (.failed err failedCmd? (some admitted.prefixMeta))).toBaseIO
    match outcome with
    | .ok (some result) => return result
    | .ok none => continue
    | .error (.cancelled _) => return .cancelled
    | .error err => return .failed err none none
  return .failed (ClientError.protocol "unreachable live session loop") none none

inductive LiveExcerptOutcome where
  | ok (excerpt : SourceExcerptSnapshot) (languageId : String) (overlayReleased : Bool)
  | latched
  | profileRejected (msg : String)
  | cancelled
  | failed (err : ClientError) (failedCmd? : Option String) (languageId? : Option String)
      (overlayReleased : Bool)

private def captureExcerptOnState (slot : SessionSlot) (state : LiveSessionState)
    (profile : ContextProfile) (excerpt : SourceExcerptRequest) (runOptions : AnalysisOptions) :
    EIO ClientError ((SourceExcerptSnapshot × Option FileFingerprint) × LiveSessionState) := do
  let root := state.session.client.config.root
  let beforeFp? ← match excerpt.target with
    | .file relPath _ | .fileLines relPath _ _ =>
      match ← resolveWorkspaceFile? root relPath with
      | some p => fileFingerprintOfPath? p
      | none => pure none
    | .symbol .. | .definition .. => pure none
  let hadOverlay := (← state.session.overlayUri?).isSome
  match ← (state.session.captureExcerpt profile excerpt runOptions).toBaseIO with
  | .ok captured =>
    let released := hadOverlay && (← state.session.overlayUri?).isNone
    if released then
      slot.activeRef.set none
      let updated := { state with chain? := none }
      slot.stateRef.set (some updated)
      return ((captured, beforeFp?), updated)
    return ((captured, beforeFp?), state)
  | .error err =>
    let released := hadOverlay && (← state.session.overlayUri?).isNone
    if released then
      slot.activeRef.set none
      slot.stateRef.set (some { state with chain? := none })
    throw err

def analyzeLiveExcerpt (context : String) (registered : RegisteredLiveContext)
    (prevState : LivePrefixState) (excerpt : SourceExcerptRequest)
    (coreCancels : Array IO.CancelToken)
    (checkProfile? : Option (ContextProfile → Except String Unit) := none) :
    BaseIO LiveExcerptOutcome := do
  let options := registered.config.options
  repeat
    if ← isAnyCancelled coreCancels then
      return .cancelled
    let slot ← getOrCreateSlot context
    let outcome ← (withSlotLock slot coreCancels do
      if ← slot.retired.get then
        return none
      checkCancelled ClientError.cancelled coreCancels
      EIO.ofExcept <| excerpt.target.validate.mapError ClientError.invalidInput
      let profile ← registered.config.profile
      checkCancelled ClientError.cancelled coreCancels
      unless profile.key == context do
        throw <| ClientError.invalidInput
          s!"live profile key '{profile.key}' does not match registered context '{context}'"
      if let some checkProfile := checkProfile? then
        match checkProfile profile with
        | .ok () => checkCancelled ClientError.cancelled coreCancels
        | .error msg =>
          checkCancelled ClientError.cancelled coreCancels
          return some (.profileRejected msg)
      checkCancelled ClientError.cancelled coreCancels
      let languageChanged := prevState.languageId?.any (· != profile.languageId)
      if prevState.startupFailed && !languageChanged then
        return some .latched
      let partition : ChainPartition := {
        languageId := profile.languageId
        provenance := profile.provenance.compress }
      let cacheKey := (toJson excerpt.target).compress
      let activeIdBefore := (← slot.activeRef.get).map (·.analysisId)
      let hadOverlayBefore ← match ← slot.stateRef.get with
        | some st => pure (← st.session.overlayUri?).isSome
        | none => pure false
      let didReleaseOverlay : BaseIO Bool := do
        let activeChanged := activeIdBefore.isSome && ((← slot.activeRef.get).map (·.analysisId) != activeIdBefore)
        let overlayGone ← match ← slot.stateRef.get with
          | some st => pure (hadOverlayBefore && (← st.session.overlayUri?).isNone)
          | none => pure hadOverlayBefore
        return activeChanged || overlayGone
      let postAdmission : EIO PostAdmissionError SourceExcerptSnapshot := do
        let lookupCache? (existing : LiveSessionState) : BaseIO (Option SourceExcerptSnapshot) := do
          let some cached := existing.excerpts[cacheKey]? | return none
          unless cached.partition == partition && cached.target == excerpt.target do return none
          unless ← cachedExcerptFresh existing.session.client.config.root excerpt.target cached do
            return none
          return some {
            key := excerpt.key, context := excerpt.context
            target := excerpt.target, snapshot := cached.snapshot }
        match ← ensureLiveSession slot registered.registrationId profile coreCancels lookupCache? with
        | .cacheHit hit => return hit
        | .ready state cancel? =>
          let runOptions := options.toAnalysisOptions cancel?
          let ((captured, beforeFp?), activeState) ←
            runOnSessionWithRecovery slot registered.registrationId profile state
              coreCancels cancel? (fun st => captureExcerptOnState slot st profile excerpt runOptions)
          checkCancelledPost coreCancels
          if let some fp ← verifiedExcerptFingerprint? activeState.session.client.config.root
              excerpt.target beforeFp? captured.snapshot then
            let baseExcerpts :=
              if activeState.excerpts.size ≥ maxCachedExcerpts && !activeState.excerpts.contains cacheKey then
                {}
              else activeState.excerpts
            let entry : CachedExcerpt := {
              partition, target := excerpt.target, snapshot := captured.snapshot, fingerprint := fp }
            slot.stateRef.set (some { activeState with excerpts := baseExcerpts.insert cacheKey entry })
          return captured
      match ← postAdmission.toBaseIO with
      | .ok captured =>
        return some (.ok captured profile.languageId (← didReleaseOverlay))
      | .error { err := .cancelled _, .. } => return some .cancelled
      | .error { err, failedCmd? } =>
        return some (.failed err failedCmd? (some profile.languageId) (← didReleaseOverlay))).toBaseIO
    match outcome with
    | .ok (some result) => return result
    | .ok none => continue
    | .error (.cancelled _) => return .cancelled
    | .error err => return .failed err none none false
  return .failed (ClientError.protocol "unreachable live excerpt loop") none none false

end SessionPrivate

public section

/-- Register a live Rosetta prover profile for `context` in the current
document environment (non-persistent; never written to `.olean` files).
Re-registering bumps the context revision, clears any latched startup failure
and active hover identity for `context`, and invalidates cached snapshots
automatically. Accumulated prefix requests are preserved if the new profile
keeps the same `languageId` and reset automatically if `languageId` changes. -/
@[nospecialize]
def registerLiveContext {m : Type → Type} [Monad m] [MonadEnv m] [MonadLiftT BaseIO m]
    (context : String) (config : LiveContextConfig) : m Unit := do
  let registrationId ← (SessionPrivate.allocId : BaseIO Nat)
  modifyEnv fun env =>
    let env := SessionPrivate.liveContextsExt.setState env <|
      (SessionPrivate.liveContextsExt.getState env).insert context { registrationId, config }
    let excerpts := SessionPrivate.liveSourceExcerptsExt.getState env
    let env :=
      if excerpts.isEmpty then env
      else SessionPrivate.liveSourceExcerptsExt.setState env <|
        excerpts.filter fun _ entry => entry.context != context
    match (SessionPrivate.livePrefixExt.getState env)[context]? with
    | some st =>
      SessionPrivate.livePrefixExt.setState env <| (SessionPrivate.livePrefixExt.getState env).insert context
        { st with registrationId, analysisId? := none, startupFailed := false }
    | none => env

/-- Look up the most recent live `SourceExcerptSnapshot` captured for `key` in
`env` during editor elaboration (non-persistent; never written to `.olean`
files). Intended for read-only editor and Infoview consumers (such as widget
previews) that degrade safely when live mode is off or no snapshot is
available yet. -/
def liveSourceExcerpt? (env : Environment) (key : String) : Option SourceExcerptSnapshot :=
  (SessionPrivate.liveSourceExcerptsExt.getState env)[key]?

/-- Look up the most recent live `SourceSnapshot` captured for `key` in `env`
during editor elaboration (non-persistent; never written to `.olean` files). -/
def liveSourceSnapshot? (env : Environment) (key : String) : Option SourceSnapshot :=
  (liveSourceExcerpt? env key).map (·.snapshot)

/-- Convenience wrapper over `registerLiveContext` for prover profiles:
passes `context` to `mkProfile` lazily so the context key is written only once. -/
@[nospecialize]
def registerLiveProfile {m : Type → Type} [Monad m] [MonadEnv m] [MonadLiftT BaseIO m]
    (context : String) (mkProfile : String → EIO ClientError ContextProfile)
    (options : LiveAnalysisOptions := {}) : m Unit :=
  registerLiveContext context { profile := mkProfile context, options }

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

/-- Read-only test probe returning the current cached source-excerpt count for `context`. -/
def liveSessionExcerptCacheSize (context : String) : BaseIO Nat := do
  let some slot ← SessionPrivate.getSlot? context | return 0
  let some state ← slot.stateRef.get | return 0
  return state.excerpts.size

/-- Read-only test probe returning the `AnalysisId` of the published `ActiveOverlay`, if any. -/
def liveActiveAnalysisId? (context : String) : BaseIO (Option Nat) := do
  let some slot ← SessionPrivate.getSlot? context | return none
  let some active ← slot.activeRef.get | return none
  return some active.analysisId.id

end Internal

end

end VersoRosetta
