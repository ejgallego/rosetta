/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
import Rosetta
import Rosetta.FileUri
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

private initialize livePrefixExt : EnvExtension (Std.HashMap String (Array Request × Array Json)) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

/-- Register a live Rosetta prover profile for `context` in the current
document environment (non-persistent; never written to `.olean` files).
Re-registering bumps the context revision so edited preambles, overlays, or
options invalidate cached snapshots automatically. -/
def registerLiveContext {m : Type → Type} [Monad m] [MonadEnv m] [MonadLiftT BaseIO m]
    (context : String) (config : LiveContextConfig) : m Unit := do
  let registrationId ← (nextRegistrationId.atomically do
    let id ← get
    set (id + 1)
    return id : BaseIO Nat)
  modifyEnv fun env =>
    liveContextsExt.setState env <|
      (liveContextsExt.getState env).insert context { registrationId, config }

private structure PrefixItem where
  key : String
  kind : RequestKind
  text : String
deriving BEq

private instance : Hashable RequestKind where
  hash
    | .code => 1
    | .reference => 2

private instance : Hashable PrefixItem where
  hash item := mixHash (hash item.key) (mixHash (hash item.kind) (hash item.text))

private structure PrefixCacheKey where
  providerKey : String
  languageId : String
  provenance : String
  maxQueriesPerCodeBlock : Nat
  queryTokenTypes : Array String
  items : Array PrefixItem
deriving BEq, Inhabited

private instance : Hashable PrefixCacheKey where
  hash k :=
    mixHash (hash k.providerKey) <|
    mixHash (hash k.languageId) <|
    mixHash (hash k.provenance) <|
    mixHash (hash k.maxQueriesPerCodeBlock) <|
    mixHash (hash k.queryTokenTypes) (hash k.items)

private structure CachedPrefix where
  snapshots : Array RequestSnapshot
  generatedErrors : Array Lsp.Diagnostic
deriving Inhabited

private def maxPrefixCacheEntries : Nat := 64

private structure LiveSessionState where
  registrationId : Nat
  client : Client
  ownedRef : IO.Ref (Option OwnedDocument)
  cache : Std.HashMap PrefixCacheKey CachedPrefix := {}
  cacheOrder : Array PrefixCacheKey := #[]

private structure SessionSlot where
  inUse : Std.Mutex Bool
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
      retired := ← IO.mkRef false
      stateRef := ← IO.mkRef none }
    set (map.insert context slot)
    return slot

private def checkCancelled (cancel? : Option Std.CancellationToken) : EIO ClientError Unit := do
  if let some token := cancel? then
    if ← token.isCancelled then
      throw <| ClientError.cancelled "analysis"

private partial def acquireSlot (slot : SessionSlot) (cancel? : Option Std.CancellationToken) :
    EIO ClientError Unit := do
  checkCancelled cancel?
  let acquired ← slot.inUse.atomically do
    if ← get then return false
    set true
    return true
  if acquired then return ()
  IO.sleep 5
  acquireSlot slot cancel?

private partial def acquireSlotBlocking (slot : SessionSlot) : BaseIO Unit := do
  let acquired ← slot.inUse.atomically do
    if ← get then return false
    set true
    return true
  if acquired then return ()
  IO.sleep 5
  acquireSlotBlocking slot

private def withSlotLock (slot : SessionSlot) (cancel? : Option Std.CancellationToken)
    (action : EIO ClientError α) : EIO ClientError α := do
  acquireSlot slot cancel?
  try action
  finally slot.inUse.atomically (set false)

private def retireAndCloseSlot (slot : SessionSlot) : BaseIO (Option CloseReport) := do
  acquireSlotBlocking slot
  try
    slot.retired.set true
    if let some state ← slot.stateRef.get then
      slot.stateRef.set none
      return some (← state.client.close)
    return none
  finally
    slot.inUse.atomically (set false)

/-- Close and retire the persistent live Rosetta session for `context`, if open,
returning its `CloseReport` so teardown failures remain observable. -/
def closeLiveSession (context : String) : BaseIO (Option CloseReport) := do
  let slot? ← liveSessionSlots.atomically do
    let map ← get
    let slot? := map[context]?
    set (map.erase context)
    return slot?
  match slot? with
  | some slot => retireAndCloseSlot slot
  | none => return none

/-- Close and retire all persistent live Rosetta sessions owned by this process,
returning each closed session's context name and `CloseReport`. -/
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

private def sameCanonicalClientConfig (expected actual : ClientConfig) : EIO ClientError Bool := do
  unless expected == { actual with root := expected.root } do return false
  match ← (IO.FS.realPath actual.root).toBaseIO with
  | .ok actualRoot => return expected.root == actualRoot
  | .error (.noFileOrDirectory ..) | .error (.inappropriateType ..) => return false
  | .error err => throw <| ClientError.io err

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

private def startFreshState (registrationId : Nat) (profile : ContextProfile)
    (cancel? : Option Std.CancellationToken) : EIO ClientError LiveSessionState := do
  let client ← Client.start profile.client cancel?
  let ownedRef ← IO.mkRef none
  return { registrationId, client, ownedRef }

private def isRestartableError : ClientError → Bool
  | .disconnected | .closed | .staleDocument .. => true
  | _ => false

private def withCancelBridge (coreCancel? : Option IO.CancelToken)
    (userCancel? : Option Std.CancellationToken)
    (action : Option Std.CancellationToken → EIO ClientError α) : EIO ClientError α := do
  match coreCancel? with
  | none => action userCancel?
  | some coreTk =>
    if ← coreTk.isSet then
      throw <| ClientError.cancelled "analysis"
    let combined ← Std.CancellationToken.new
    let done ← IO.mkRef false
    let watcher ← BaseIO.asTask (prio := .dedicated) do
      repeat
        if ← done.get then break
        if ← coreTk.isSet then
          combined.cancel
          break
        if let some u := userCancel? then
          if ← u.isCancelled then
            combined.cancel
            break
        IO.sleep 10
    try
      action (some combined)
    finally
      done.set true
      discard <| IO.wait watcher

private def analyzeLivePrefix (context : String) (registered : RegisteredLiveContext)
    (requests : Array Request) (coreCancel? : Option IO.CancelToken) :
    EIO ClientError CachedPrefix := do
  let options := registered.config.options
  withCancelBridge coreCancel? options.cancel? fun cancel? => do
    let runOptions := { options with cancel? }
    repeat
      checkCancelled cancel?
      let slot ← getOrCreateSlot context
      let outcome ← withSlotLock slot cancel? do
        if ← slot.retired.get then
          return none
        checkCancelled cancel?
        let (profile, providerCacheKey?) ← registered.config.resolve
        unless profile.key == context do
          throw <| ClientError.invalidInput
            s!"live profile key '{profile.key}' does not match registered context '{context}'"
        let cacheKey? : Option PrefixCacheKey := providerCacheKey?.map fun providerKey => {
          providerKey
          languageId := profile.languageId
          provenance := profile.provenance.compress
          maxQueriesPerCodeBlock := options.maxQueriesPerCodeBlock
          queryTokenTypes := options.queryTokenTypes
          items := requests.map fun r => ⟨r.key, r.kind, r.text⟩ }
        let state ← match ← slot.stateRef.get with
          | some existing =>
            if (← existing.client.isAlive) &&
                (← sameCanonicalClientConfig existing.client.config profile.client) then
              if existing.registrationId == registered.registrationId then
                checkCancelled cancel?
                if let some cacheKey := cacheKey? then
                  if let some hit := existing.cache[cacheKey]? then
                    return some hit
                pure existing
              else
                pure { existing with
                  registrationId := registered.registrationId
                  cache := {}
                  cacheOrder := #[] }
            else
              slot.stateRef.set none
              let report ← existing.client.close
              unless report.complete do
                throw <| ClientError.cleanup report none
              startFreshState registered.registrationId profile cancel?
          | none =>
            startFreshState registered.registrationId profile cancel?
        slot.stateRef.set (some state)
        let runOnce (s : LiveSessionState) : EIO ClientError Bundle :=
          analyzeWithDocument s.client profile requests s.ownedRef runOptions
        let (bundle, activeState) ← match ← (runOnce state).toBaseIO with
          | .ok b => pure (b, state)
          | .error err =>
            let alive ← state.client.isAlive
            if !alive || isRestartableError err then
              slot.stateRef.set none
              let report ← state.client.close
              unless report.complete do
                throw <| ClientError.cleanup report (some err)
              if isRestartableError err then
                let restarted ← startFreshState registered.registrationId profile cancel?
                slot.stateRef.set (some restarted)
                match ← (runOnce restarted).toBaseIO with
                | .ok b => pure (b, restarted)
                | .error retryErr =>
                  if !(← restarted.client.isAlive) then
                    slot.stateRef.set none
                    let retryReport ← restarted.client.close
                    unless retryReport.complete do
                      throw <| ClientError.cleanup retryReport (some retryErr)
                  throw retryErr
              else
                throw err
            else
              throw err
        let generatedErrors := match bundle.contexts[0]? with
          | some ctxObs => ctxObs.generatedDiagnostics.filter (·.severity? == some .error)
          | none => #[]
        let entry : CachedPrefix := { snapshots := bundle.requests, generatedErrors }
        let updated := match cacheKey? with
          | some cacheKey => cacheInsert activeState cacheKey entry
          | none => activeState
        slot.stateRef.set (some updated)
        return some entry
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
diagnostics and hovers onto Lean's `MessageLog` and Verso's `CustomHover`
`InfoTree`. Never fails document elaboration: cancellations return silently and
other server errors emit a warning at `fallbackRef`. -/
def projectLiveRequest {m : Type → Type} [Monad m] [MonadEnv m] [MonadFileMap m]
    [MonadInfoTree m] [MonadLog m] [AddMessageContext m] [MonadOptions m]
    [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (request : Request) (fallbackRef : Syntax)
    (sourceIndex? : Option EditorSourceIndex := none) : m Unit := do
  let opts ← getOptions
  unless rosetta.live.get opts && Elab.inServer.get opts do return ()
  let env ← getEnv
  let some registered := (liveContextsExt.getState env)[request.context]? | return ()
  let coreCancel? := (← readThe Core.Context).cancelTk?
  let isCancelledNow : BaseIO Bool := do
    if let some tk := coreCancel? then
      if ← tk.isSet then return true
    if let some u := registered.config.options.cancel? then
      if ← u.isCancelled then return true
    return false
  if ← isCancelledNow then return ()
  let (existingPrefix, prevGenErrorJson) := (livePrefixExt.getState env)[request.context]?.getD (#[], #[])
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
  match ← (analyzeLivePrefix request.context registered nextPrefix coreCancel?).toBaseIO with
  | .error (.cancelled _) => return ()
  | .error err =>
    let cancelled ← isCancelledNow
    if !cancelled && !isDuplicate then
      modifyEnv fun env =>
        livePrefixExt.setState env ((livePrefixExt.getState env).insert request.context (nextPrefix, prevGenErrorJson))
    if !cancelled || err matches .cleanup .. then
      Lean.logWarningAt fallbackRef s!"[rosetta:{request.context}] live analysis failed: {err}"
  | .ok result =>
    if ← isCancelledNow then return ()
    let newGenErrors := result.generatedErrors.filter fun d => !prevGenErrorJson.contains (toJson d)
    let allGenErrorJson := result.generatedErrors.map toJson
    modifyEnv fun env =>
      livePrefixExt.setState env ((livePrefixExt.getState env).insert request.context (nextPrefix, allGenErrorJson))
    if !newGenErrors.isEmpty then
      projectGeneratedErrors request.context newGenErrors fallbackRef
    if let some snapshot := result.snapshots.find? (·.key == request.key) then
      projectSnapshotToEditor request snapshot fallbackRef sourceIndex?

end VersoRosetta
