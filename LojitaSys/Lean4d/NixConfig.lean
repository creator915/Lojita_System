import LojitaSys.Closure.Sha256
import LojitaSys.Cache.Spec
import LojitaSys.Resource.ElementSpec

namespace LojitaSys.Lean4d.NixConfig
open LojitaSys.Closure.Sha256 LojitaSys.Cache.Spec LojitaSys.Resource.ElementSpec

/-
# Nix-Style Declarative Configuration & Certified Pluggable Eviction Strategies (`LojitaSys.Lean4d.NixConfig`)

Pure, zero-`IO`, zero-`Lean.*` module shared identically between:
- formal proofs / meta-layer tooling (`lojita-lean4d-ctl`, outer Admin), and
- the live `lojita-lean4d` daemon (`LojitaDaemonNext/{NixCacheBridge,DriverNext,WorkerPoolNext}`).

Provides:
1. Three formally closure-preserving pluggable `EvictStrategy`s backed by `EvictCandidate`
   (`dead_draft_first_lfu_lru`, `strict_lru_leaf`, `heavy_leaf_first`), executed strictly via
   `LojitaSys.Resource.ElementSpec.applyEvictStrategy`;
2. Declarative Nix-style generation configuration (`Lean4dNixConfig`) with canonical rendering,
   content-addressed SHA-256 generation hashing, strict `BudgetVec.admitAllocList` conservation
   validation, and automatic 3-tier memory monotonicity normalization
   (`high_water_mib < soft_max_mem_mib < worker_cgroup_mem_mib`).
-/

/- ## 1. Certified Pluggable `EvictStrategy` Library (All Return `EvictCandidate s`) -/

inductive EvictPolicyKind where
  | deadDraftFirstLfuLru
  | strictLruLeaf
  | heavyLeafFirst
  | custom (name : String)
  deriving Repr, DecidableEq, Inhabited

def EvictPolicyKind.toString : EvictPolicyKind → String
  | .deadDraftFirstLfuLru => "dead_draft_first_lfu_lru"
  | .strictLruLeaf        => "strict_lru_leaf"
  | .heavyLeafFirst       => "heavy_leaf_first"
  | .custom name          => "custom:" ++ name

private def validCustomName (s : String) : Bool :=
  !s.isEmpty && s.length <= 64 &&
  s.toList.all fun c => c.isAlphanum || c == '_' || c == '-'

def EvictPolicyKind.ofString? (s : String) : Option EvictPolicyKind :=
  let t := s.trimAscii.toString
  if t.startsWith "custom:" then
    let nm := (t.drop 7).toString.trimAscii.toString
    if validCustomName nm then some (.custom nm) else none
  else
    match t with
    | "dead_draft_first_lfu_lru" | "default" | "lfu_lru" => some .deadDraftFirstLfuLru
    | "strict_lru_leaf" | "lru"                          => some .strictLruLeaf
    | "heavy_leaf_first" | "heavy" | "size"              => some .heavyLeafFirst
    | _                                                  => none

def EvictPolicyKind.customName? : EvictPolicyKind → Option String
  | .custom name => some name
  | _            => none

private def mkEvictCandidate? {α : Type} (s : CaStore α) (k : ContentKey) :
    Option (EvictCandidate s) :=
  if hRef : s.hasReferrer k = false then
    match hGet : s.get? k with
    | none => none
    | some e =>
      if hPin : e.pinned = false then
        some ⟨k, hRef, by simp [hGet, hPin]⟩
      else
        none
  else
    none

private def pickByScorerAux {α : Type} (s : CaStore α)
    (accept : CaStore α → CaEntry α → Bool)
    (better : CaStore α → CaEntry α → CaEntry α → Bool) :
    List (ContentKey × CaEntry α) → Option (CaEntry α) → Option (CaEntry α)
  | [], best => best
  | (ek, e) :: rest, best =>
    if ek == e.key && accept s e then
      let best' := match best with
        | none   => some e
        | some b => if better s e b then some e else some b
      pickByScorerAux s accept better rest best'
    else
      pickByScorerAux s accept better rest best

def mkCertifiedStrategy {α : Type}
    (accept : CaStore α → CaEntry α → Bool)
    (better : CaStore α → CaEntry α → CaEntry α → Bool) : EvictStrategy α :=
  fun s =>
    match pickByScorerAux s accept better s.entries none with
    | none   => none
    | some v => mkEvictCandidate? s v.key

/-- Strategy 1 (default): superseded dead drafts oldest-first, then live-head leaves by
    lowest reuse `hits` (tie-break oldest `lastTouch`). -/
def evictDeadDraftFirstLfuLru {α : Type} : EvictStrategy α :=
  mkCertifiedStrategy CaStore.isEvictableLeaf CaStore.betterVictim

/-- Strategy 2: strictly oldest `lastTouch` among evictable leaves (pure leaf LRU). -/
def evictStrictLruLeaf {α : Type} : EvictStrategy α :=
  mkCertifiedStrategy CaStore.isEvictableLeaf fun _ a b => a.lastTouch < b.lastTouch

/-- Strategy 3: evict dead drafts first (heaviest `sizeWeight` first), then heaviest live-head
    leaves (tie-break oldest `lastTouch`). Optimal for suppressing RAM spikes from large modules. -/
def evictHeavyLeafFirst {α : Type} : EvictStrategy α :=
  mkCertifiedStrategy CaStore.isEvictableLeaf fun s a b =>
    let aHead := s.isLiveHead a
    let bHead := s.isLiveHead b
    if !aHead && bHead then true
    else if aHead && !bHead then false
    else if a.sizeWeight != b.sizeWeight then a.sizeWeight > b.sizeWeight
    else a.lastTouch < b.lastTouch

/-- Targeted strategy reclaiming only superseded dead drafts of a single module `slot`. -/
def deadDraftForSlotStrategy {α : Type} (slot : String) : EvictStrategy α :=
  mkCertifiedStrategy
    (fun s e => e.slotName == slot && s.isDeadDraft e)
    (fun _ a b => a.lastTouch < b.lastTouch)

def EvictPolicyKind.toStrategy {α : Type} : EvictPolicyKind → EvictStrategy α
  | .deadDraftFirstLfuLru => evictDeadDraftFirstLfuLru
  | .strictLruLeaf        => evictStrictLruLeaf
  | .heavyLeafFirst       => evictHeavyLeafFirst
  | .custom _             => evictDeadDraftFirstLfuLru

/-- Strictly resolve an `EvictPolicyKind` against an optional generation-linked custom
    `EvictStrategy`. Fails fast if `custom:<name>` is requested but not linked into this binary. -/
def resolveEvictStrategy {α : Type} (custom? : Option (String × EvictStrategy α)) :
    EvictPolicyKind → Except String (EvictStrategy α)
  | .deadDraftFirstLfuLru => .ok evictDeadDraftFirstLfuLru
  | .strictLruLeaf        => .ok evictStrictLruLeaf
  | .heavyLeafFirst       => .ok evictHeavyLeafFirst
  | .custom want =>
    match custom? with
    | some (regName, strat) =>
      if regName == want then .ok strat
      else .error s!"CUSTOM_EVICT_MISMATCH: config requires custom:{want}, but binary links custom:{regName}"
    | none =>
      .error s!"CUSTOM_EVICT_NOT_LINKED: config requires custom:{want}, but this generation binary has no custom EvictStrategy linked"

private def gcWithStrategyAux {α : Type} (strat : EvictStrategy α) :
    Nat → CaStore α → Nat → List ContentKey → CaStore α × List ContentKey
  | 0, s, _, acc => (s, acc.reverse)
  | fuel + 1, s, target, acc =>
    if s.entries.length <= target then
      (s, acc.reverse)
    else
      match applyEvictStrategy strat s with
      | none => (s, acc.reverse)
      | some (vk, s') => gcWithStrategyAux strat fuel s' target (vk :: acc)

/-- Repeatedly peel certified `EvictCandidate`s using `strat` until `size ≤ target` or fixed point. -/
def gcToTargetWithStrategy {α : Type} (strat : EvictStrategy α) (s : CaStore α) (target : Nat) :
    CaStore α × List ContentKey :=
  gcWithStrategyAux strat s.entries.length s target []

private def reclaimDraftsStrategyAux {α : Type} (slot : String) (keepMax : Nat) :
    Nat → CaStore α → List ContentKey → CaStore α × List ContentKey
  | 0, s, acc => (s, acc.reverse)
  | fuel + 1, s, acc =>
    if countDeadDraftsForSlot s slot <= keepMax then
      (s, acc.reverse)
    else
      match applyEvictStrategy (deadDraftForSlotStrategy slot) s with
      | none => (s, acc.reverse)
      | some (vk, s') => reclaimDraftsStrategyAux slot keepMax fuel s' (vk :: acc)

/-- Insert into `CaStore` with transitive `touchClosure`, dead-draft reclamation, and
    capacity enforcement driven strictly by the pluggable `EvictStrategy`. -/
def putWithStrategy {α : Type} (strat : EvictStrategy α) (s : CaStore α) (entry : CaEntry α)
    (maxEntries : Nat) (maxDeadDraftsPerSlot : Nat := 0) :
    CaStore α × List ContentKey :=
  let entry' := { entry with lastTouch := s.tick + 1 }
  let s1 : CaStore α := {
    tick      := s.tick + 1
    entries   := setKey entry'.key entry' s.entries
    liveHeads := setSlot entry'.slotName entry'.key s.liveHeads
  }
  let s2 := s1.touchClosure entry'.key
  let (s3, evDrafts) := reclaimDraftsStrategyAux entry'.slotName maxDeadDraftsPerSlot s2.entries.length s2 []
  let (s4, evCap) :=
    if s3.entries.length > max 1 maxEntries then
      gcToTargetWithStrategy strat s3 (max 1 maxEntries)
    else
      (s3, [])
  (s4, evDrafts ++ evCap)

/- ## 2. Declarative Per-Lane & Pool Nix Generation Configuration -/

inductive WorkerLane where
  | slim
  | heavy
  deriving Repr, DecidableEq, Inhabited

def WorkerLane.toString : WorkerLane → String
  | .slim  => "slim"
  | .heavy => "heavy"

structure LaneProfile where
  lane               : WorkerLane
  count              : Nat
  budget             : BudgetVec
  swapMaxBytes       : Nat := 0
  softMaxMemMiB      : Nat
  reqDeltaMemMiB     : Nat
  highWaterMiB       : Nat
  maxEntries         : Nat
  maxMappedRegions   : Nat
  preloadAmbients    : List String := []
  maxHeartbeats      : Nat := 200000
  maxRecDepth        : Nat := 512
  cbvMaxSteps        : Nat := 100000
  synthMaxHeartbeats : Nat := 20000
  simpMaxSteps       : Nat := 100000
  checkTimeoutMs     : Nat
  evalTimeoutMs      : Nat
  buildTimeoutMs     : Nat
  deriving Repr, DecidableEq, Inhabited

structure Lean4dNixConfig where
  version              : String := "LOJITA_LEAN4D_NIX_V1"
  cgroupRoot           : String := "/sys/fs/cgroup/lojita-sandbox/lean4d-workers"
  requireCgroup        : Bool := true
  poolCap              : BudgetVec := {
    memBytes      := 171798691840  -- 160 GiB
    cpuUsPer100ms := 3200000       -- 32 vCPU
    pids          := 2048
    diskBytes     := 8589934592    -- 8 GiB shared L2 disk budget
  }
  hostMinAvailMiB      : Nat := 0  -- 0 = disabled (host governance belongs to outer Admin)
  slim                 : LaneProfile := {
    lane               := .slim
    count              := 7
    budget             := {
      memBytes      := 4294967296  -- 4 GiB
      cpuUsPer100ms := 300000      -- 3 vCPU (7 * 3 = 21 vCPU)
      pids          := 128         -- 7 * 128 = 896 pids
      diskBytes     := 0
    }
    swapMaxBytes       := 0
    softMaxMemMiB      := 3072
    reqDeltaMemMiB     := 2048
    highWaterMiB       := 2048
    maxEntries         := 256
    maxMappedRegions   := 512
    preloadAmbients    := []
    maxHeartbeats      := 200000
    maxRecDepth        := 512
    cbvMaxSteps        := 100000
    synthMaxHeartbeats := 20000
    simpMaxSteps       := 100000
    checkTimeoutMs     := 30000
    evalTimeoutMs      := 15000
    buildTimeoutMs     := 120000
  }
  heavy                : LaneProfile := {
    lane               := .heavy
    count              := 1
    budget             := {
      memBytes      := 141733920768  -- 132 GiB (7*4 + 132 = 160 GiB exact!)
      cpuUsPer100ms := 1100000       -- 11 vCPU (21 + 11 = 32 vCPU exact!)
      pids          := 512           -- 896 + 512 = 1408 <= 2048 pids!
      diskBytes     := 0
    }
    swapMaxBytes       := 0
    softMaxMemMiB      := 114688     -- 112 GiB
    reqDeltaMemMiB     := 16384      -- 16 GiB
    highWaterMiB       := 98304      -- 96 GiB
    maxEntries         := 1024
    maxMappedRegions   := 2048
    preloadAmbients    := ["Mathlib", "Lean"]
    maxHeartbeats      := 200000
    maxRecDepth        := 512
    cbvMaxSteps        := 100000
    synthMaxHeartbeats := 20000
    simpMaxSteps       := 100000
    checkTimeoutMs     := 120000
    evalTimeoutMs      := 30000
    buildTimeoutMs     := 240000
  }
  evictPolicy          : EvictPolicyKind := .deadDraftFirstLfuLru
  routingMode          : RoutingMode := .slotSticky
  evictTargetPct       : Nat := 75
  maxDeadDraftsPerSlot : Nat := 0
  enableDiskL2         : Bool := true
  diskStoreDir         : String := ""
  diskMaxEntries       : Nat := 4096
  heavyImportRoots     : List String := ["Mathlib", "Lean", "Batteries", "Aesop", "Qq", "Lake"]
  deriving Repr, DecidableEq, Inhabited

def defaultLean4dConfig : Lean4dNixConfig := {}

/- ## 3. Strict 3-Tier Memory Monotonicity & `BudgetVec` Conservation Checks -/

/-- Normalize `(softMaxMiB, reqDeltaMiB, highWaterMiB)` so strict 3-tier monotonicity
    `highWaterMiB < softMaxMiB < cgroupMemMiB` ALWAYS holds, preventing silent C++ `abort()`
    from un-triggered L1 GC. -/
def normalizeMemoryTiers (cgroupMemBytes softMaxMiB reqDeltaMiB highWaterMiB : Nat) :
    Nat × Nat × Nat :=
  let cgMiB := max 512 (cgroupMemBytes / (1024 * 1024))
  let maxAllowedSoft := max 384 (cgMiB - max 128 (cgMiB / 8))
  let effSoft := min (max 384 softMaxMiB) maxAllowedSoft
  let maxAllowedHigh := max 256 (effSoft - max 128 (effSoft / 8))
  let effHigh := min (max 256 highWaterMiB) maxAllowedHigh
  let effDelta := min (max 256 reqDeltaMiB) effSoft
  (effSoft, effDelta, effHigh)

def LaneProfile.normalized (lp : LaneProfile) : LaneProfile :=
  let (s, d, h) := normalizeMemoryTiers lp.budget.memBytes lp.softMaxMemMiB lp.reqDeltaMemMiB lp.highWaterMiB
  { lp with
    softMaxMemMiB    := s
    reqDeltaMemMiB   := d
    highWaterMiB     := h
    maxEntries       := max 1 lp.maxEntries
    maxMappedRegions := max 16 lp.maxMappedRegions
    maxHeartbeats    := max 1000 lp.maxHeartbeats
    maxRecDepth      := max 256 lp.maxRecDepth
    cbvMaxSteps      := max 1000 lp.cbvMaxSteps }

def Lean4dNixConfig.normalized (cfg : Lean4dNixConfig) : Lean4dNixConfig :=
  { cfg with
    slim           := cfg.slim.normalized
    heavy          := cfg.heavy.normalized
    evictTargetPct := min 95 (max 10 cfg.evictTargetPct)
    diskMaxEntries := max 16 cfg.diskMaxEntries }

def Lean4dNixConfig.workerBudgets (cfg : Lean4dNixConfig) : List BudgetVec :=
  List.replicate cfg.slim.count cfg.slim.budget ++
  List.replicate cfg.heavy.count cfg.heavy.budget

def Lean4dNixConfig.totalWorkers (cfg : Lean4dNixConfig) : Nat :=
  cfg.slim.count + cfg.heavy.count

/-- Verify linear resource conservation directly via frozen `BudgetVec.admitAllocList`. -/
def Lean4dNixConfig.validateBudgetConservation (cfg : Lean4dNixConfig) : Except String Unit :=
  if cfg.totalWorkers == 0 then
    .error "INVALID_CONFIG: slim_workers + heavy_workers must be >= 1"
  else
    match cfg.poolCap.admitAllocList cfg.workerBudgets with
    | some _ => .ok ()
    | none =>
      let tot := BudgetVec.sum cfg.workerBudgets
      .error s!"BUDGET_CONSERVATION_VIOLATED: requested(mem={tot.memBytes}, cpu={tot.cpuUsPer100ms}, pids={tot.pids}) exceeds poolCap(mem={cfg.poolCap.memBytes}, cpu={cfg.poolCap.cpuUsPer100ms}, pids={cfg.poolCap.pids})"

def LaneProfile.tiersMonotonicB (lp : LaneProfile) : Bool :=
  let cgMiB := lp.budget.memBytes / (1024 * 1024)
  decide (lp.highWaterMiB < lp.softMaxMemMiB) &&
  decide (lp.softMaxMemMiB < cgMiB)

def Lean4dNixConfig.validate (cfg : Lean4dNixConfig) : Except String Unit := do
  cfg.validateBudgetConservation
  if cfg.slim.count > 0 && !cfg.slim.tiersMonotonicB then
    throw s!"SLIM_MEMORY_TIERS_NOT_MONOTONIC: high={cfg.slim.highWaterMiB} soft={cfg.slim.softMaxMemMiB} cgroup={cfg.slim.budget.memBytes / (1024 * 1024)}"
  if cfg.heavy.count > 0 && !cfg.heavy.tiersMonotonicB then
    throw s!"HEAVY_MEMORY_TIERS_NOT_MONOTONIC: high={cfg.heavy.highWaterMiB} soft={cfg.heavy.softMaxMemMiB} cgroup={cfg.heavy.budget.memBytes / (1024 * 1024)}"
  return ()

/-- Default 7 Slim (4 GiB, 3 vCPU, 128 pids) + 1 Heavy (132 GiB, 11 vCPU, 512 pids) = 160 GiB / 32 vCPU
    is formally proven to satisfy `BudgetVec.admitAllocList` conservation and strict 3-tier monotonicity! -/
theorem defaultLean4dConfig_valid :
    defaultLean4dConfig.validate = .ok () := rfl

/- ## 4. Declarative `key=value` Codec & Nix Generation Content Hash -/

private def parseBoolVal (s : String) (d : Bool) : Bool :=
  match s.trimAscii.toString with
  | "1" | "true" | "yes" | "on"  => true
  | "0" | "false" | "no" | "off" => false
  | _                            => d

private def parseCsvList (s : String) : List String :=
  let t := s.trimAscii.toString
  if t.isEmpty || t == "none" then []
  else (t.splitOn ",").filterMap fun tok =>
    let x := tok.trimAscii.toString
    if x.isEmpty then none else some x

private def splitKvEq (line : String) : Option (String × String) :=
  match line.splitOn "=" with
  | k :: rest =>
    if rest.isEmpty then none
    else some (k.trimAscii.toString, (String.intercalate "=" rest).trimAscii.toString)
  | [] => none

private def mibToBytes (mib : Nat) : Nat := mib * 1024 * 1024

private def applyNixKv (cfg : Lean4dNixConfig) (k v : String) : Lean4dNixConfig :=
  match k with
  | "cgroup_root"              => { cfg with cgroupRoot := v }
  | "require_cgroup"           => { cfg with requireCgroup := parseBoolVal v cfg.requireCgroup }
  | "pool_mem_bytes"           => { cfg with poolCap := { cfg.poolCap with memBytes := v.toNat?.getD cfg.poolCap.memBytes } }
  | "pool_mem_mib"             => { cfg with poolCap := { cfg.poolCap with memBytes := mibToBytes (v.toNat?.getD (cfg.poolCap.memBytes / (1024 * 1024))) } }
  | "pool_cpu_us"              => { cfg with poolCap := { cfg.poolCap with cpuUsPer100ms := v.toNat?.getD cfg.poolCap.cpuUsPer100ms } }
  | "pool_pids_max"            => { cfg with poolCap := { cfg.poolCap with pids := v.toNat?.getD cfg.poolCap.pids } }
  | "disk_l2_max_mib"          => { cfg with poolCap := { cfg.poolCap with diskBytes := mibToBytes (v.toNat?.getD (cfg.poolCap.diskBytes / (1024 * 1024))) } }
  | "host_min_avail_mib"       => { cfg with hostMinAvailMiB := v.toNat?.getD cfg.hostMinAvailMiB }
  -- Slim lane
  | "slim_workers"             => { cfg with slim := { cfg.slim with count := v.toNat?.getD cfg.slim.count } }
  | "slim_mem_bytes"           => { cfg with slim := { cfg.slim with budget := { cfg.slim.budget with memBytes := v.toNat?.getD cfg.slim.budget.memBytes } } }
  | "slim_mem_mib"             => { cfg with slim := { cfg.slim with budget := { cfg.slim.budget with memBytes := mibToBytes (v.toNat?.getD (cfg.slim.budget.memBytes / (1024 * 1024))) } } }
  | "slim_cpu_us"              => { cfg with slim := { cfg.slim with budget := { cfg.slim.budget with cpuUsPer100ms := v.toNat?.getD cfg.slim.budget.cpuUsPer100ms } } }
  | "slim_pids_max"            => { cfg with slim := { cfg.slim with budget := { cfg.slim.budget with pids := v.toNat?.getD cfg.slim.budget.pids } } }
  | "slim_soft_max_mem_mib"    => { cfg with slim := { cfg.slim with softMaxMemMiB := v.toNat?.getD cfg.slim.softMaxMemMiB } }
  | "slim_req_delta_mem_mib"   => { cfg with slim := { cfg.slim with reqDeltaMemMiB := v.toNat?.getD cfg.slim.reqDeltaMemMiB } }
  | "slim_high_water_mib"      => { cfg with slim := { cfg.slim with highWaterMiB := v.toNat?.getD cfg.slim.highWaterMiB } }
  | "slim_max_entries"         => { cfg with slim := { cfg.slim with maxEntries := max 1 (v.toNat?.getD cfg.slim.maxEntries) } }
  | "slim_max_mapped_regions"  => { cfg with slim := { cfg.slim with maxMappedRegions := max 16 (v.toNat?.getD cfg.slim.maxMappedRegions) } }
  | "slim_preload_ambients"    => { cfg with slim := { cfg.slim with preloadAmbients := parseCsvList v } }
  | "slim_max_heartbeats"      => { cfg with slim := { cfg.slim with maxHeartbeats := max 1000 (v.toNat?.getD cfg.slim.maxHeartbeats) } }
  | "slim_max_rec_depth"       => { cfg with slim := { cfg.slim with maxRecDepth := max 256 (v.toNat?.getD cfg.slim.maxRecDepth) } }
  | "slim_cbv_max_steps"       => { cfg with slim := { cfg.slim with cbvMaxSteps := max 1000 (v.toNat?.getD cfg.slim.cbvMaxSteps) } }
  | "slim_synth_max_heartbeats"=> { cfg with slim := { cfg.slim with synthMaxHeartbeats := max 1000 (v.toNat?.getD cfg.slim.synthMaxHeartbeats) } }
  | "slim_simp_max_steps"      => { cfg with slim := { cfg.slim with simpMaxSteps := max 1000 (v.toNat?.getD cfg.slim.simpMaxSteps) } }
  | "slim_check_timeout_ms"    => { cfg with slim := { cfg.slim with checkTimeoutMs := v.toNat?.getD cfg.slim.checkTimeoutMs } }
  | "slim_eval_timeout_ms"     => { cfg with slim := { cfg.slim with evalTimeoutMs := v.toNat?.getD cfg.slim.evalTimeoutMs } }
  | "slim_build_timeout_ms"    => { cfg with slim := { cfg.slim with buildTimeoutMs := v.toNat?.getD cfg.slim.buildTimeoutMs } }
  -- Heavy lane
  | "heavy_workers"            => { cfg with heavy := { cfg.heavy with count := v.toNat?.getD cfg.heavy.count } }
  | "heavy_mem_bytes"          => { cfg with heavy := { cfg.heavy with budget := { cfg.heavy.budget with memBytes := v.toNat?.getD cfg.heavy.budget.memBytes } } }
  | "heavy_mem_mib"            => { cfg with heavy := { cfg.heavy with budget := { cfg.heavy.budget with memBytes := mibToBytes (v.toNat?.getD (cfg.heavy.budget.memBytes / (1024 * 1024))) } } }
  | "heavy_cpu_us"             => { cfg with heavy := { cfg.heavy with budget := { cfg.heavy.budget with cpuUsPer100ms := v.toNat?.getD cfg.heavy.budget.cpuUsPer100ms } } }
  | "heavy_pids_max"           => { cfg with heavy := { cfg.heavy with budget := { cfg.heavy.budget with pids := v.toNat?.getD cfg.heavy.budget.pids } } }
  | "heavy_soft_max_mem_mib"   => { cfg with heavy := { cfg.heavy with softMaxMemMiB := v.toNat?.getD cfg.heavy.softMaxMemMiB } }
  | "heavy_req_delta_mem_mib"  => { cfg with heavy := { cfg.heavy with reqDeltaMemMiB := v.toNat?.getD cfg.heavy.reqDeltaMemMiB } }
  | "heavy_high_water_mib"     => { cfg with heavy := { cfg.heavy with highWaterMiB := v.toNat?.getD cfg.heavy.highWaterMiB } }
  | "heavy_max_entries"        => { cfg with heavy := { cfg.heavy with maxEntries := max 1 (v.toNat?.getD cfg.heavy.maxEntries) } }
  | "heavy_max_mapped_regions" => { cfg with heavy := { cfg.heavy with maxMappedRegions := max 16 (v.toNat?.getD cfg.heavy.maxMappedRegions) } }
  | "heavy_preload_ambients"   => { cfg with heavy := { cfg.heavy with preloadAmbients := parseCsvList v } }
  | "heavy_max_heartbeats"     => { cfg with heavy := { cfg.heavy with maxHeartbeats := max 1000 (v.toNat?.getD cfg.heavy.maxHeartbeats) } }
  | "heavy_max_rec_depth"      => { cfg with heavy := { cfg.heavy with maxRecDepth := max 256 (v.toNat?.getD cfg.heavy.maxRecDepth) } }
  | "heavy_cbv_max_steps"      => { cfg with heavy := { cfg.heavy with cbvMaxSteps := max 1000 (v.toNat?.getD cfg.heavy.cbvMaxSteps) } }
  | "heavy_synth_max_heartbeats"=> { cfg with heavy := { cfg.heavy with synthMaxHeartbeats := max 1000 (v.toNat?.getD cfg.heavy.synthMaxHeartbeats) } }
  | "heavy_simp_max_steps"     => { cfg with heavy := { cfg.heavy with simpMaxSteps := max 1000 (v.toNat?.getD cfg.heavy.simpMaxSteps) } }
  | "heavy_check_timeout_ms"   => { cfg with heavy := { cfg.heavy with checkTimeoutMs := v.toNat?.getD cfg.heavy.checkTimeoutMs } }
  | "heavy_eval_timeout_ms"    => { cfg with heavy := { cfg.heavy with evalTimeoutMs := v.toNat?.getD cfg.heavy.evalTimeoutMs } }
  | "heavy_build_timeout_ms"   => { cfg with heavy := { cfg.heavy with buildTimeoutMs := v.toNat?.getD cfg.heavy.buildTimeoutMs } }
  -- Shared cache / eviction / routing (backwards-compatible with legacy `cache.conf` keys!)
  | "evict_strategy"           =>
    match EvictPolicyKind.ofString? v with
    | some p => { cfg with evictPolicy := p }
    | none   => cfg
  | "routing_mode"             =>
    match RoutingMode.ofString? v with
    | some rm => { cfg with routingMode := rm }
    | none    => cfg
  | "evict_target_pct"         => { cfg with evictTargetPct := min 95 (max 10 (v.toNat?.getD cfg.evictTargetPct)) }
  | "max_dead_drafts_per_slot" => { cfg with maxDeadDraftsPerSlot := v.toNat?.getD cfg.maxDeadDraftsPerSlot }
  | "enable_disk_l2"           => { cfg with enableDiskL2 := parseBoolVal v cfg.enableDiskL2 }
  | "disk_store_dir"           => { cfg with diskStoreDir := v }
  | "disk_max_entries"         => { cfg with diskMaxEntries := max 16 (v.toNat?.getD cfg.diskMaxEntries) }
  | "heavy_import_roots"       => { cfg with heavyImportRoots := parseCsvList v }
  -- Legacy `cache.conf` single-tier compatibility aliases (apply to slim lane)
  | "max_entries"              => { cfg with slim := { cfg.slim with maxEntries := max 1 (v.toNat?.getD cfg.slim.maxEntries) } }
  | "high_water_mib"           => { cfg with slim := { cfg.slim with highWaterMiB := max 256 (v.toNat?.getD cfg.slim.highWaterMiB) } }
  | "max_mapped_regions"       => { cfg with slim := { cfg.slim with maxMappedRegions := max 16 (v.toNat?.getD cfg.slim.maxMappedRegions) } }
  | _                          => cfg

def parseLean4dNixConfig (text : String) (base : Lean4dNixConfig := {}) : Lean4dNixConfig :=
  let parsed := (text.splitOn "\n").foldl (init := base) fun acc rawLine =>
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then acc
    else
      match splitKvEq line with
      | some (k, v) => applyNixKv acc k v
      | none        => acc
  parsed.normalized

def renderLean4dNixConfig (cfg0 : Lean4dNixConfig) : String :=
  let cfg := cfg0.normalized
  let csv (xs : List String) : String :=
    if xs.isEmpty then "none" else String.intercalate "," xs
  String.intercalate "\n" [
    "# lojita-lean4d Declarative Nix Generation Configuration",
    s!"version={cfg.version}",
    s!"cgroup_root={cfg.cgroupRoot}",
    s!"require_cgroup={if cfg.requireCgroup then 1 else 0}",
    s!"pool_mem_bytes={cfg.poolCap.memBytes}",
    s!"pool_cpu_us={cfg.poolCap.cpuUsPer100ms}",
    s!"pool_pids_max={cfg.poolCap.pids}",
    s!"disk_l2_max_mib={cfg.poolCap.diskBytes / (1024 * 1024)}",
    s!"host_min_avail_mib={cfg.hostMinAvailMiB}",
    "",
    "# Slim Worker Lane (Lean 4 defaults + LojitaCtx only)",
    s!"slim_workers={cfg.slim.count}",
    s!"slim_mem_bytes={cfg.slim.budget.memBytes}",
    s!"slim_cpu_us={cfg.slim.budget.cpuUsPer100ms}",
    s!"slim_pids_max={cfg.slim.budget.pids}",
    s!"slim_soft_max_mem_mib={cfg.slim.softMaxMemMiB}",
    s!"slim_req_delta_mem_mib={cfg.slim.reqDeltaMemMiB}",
    s!"slim_high_water_mib={cfg.slim.highWaterMiB}",
    s!"slim_max_entries={cfg.slim.maxEntries}",
    s!"slim_max_mapped_regions={cfg.slim.maxMappedRegions}",
    s!"slim_preload_ambients={csv cfg.slim.preloadAmbients}",
    s!"slim_max_heartbeats={cfg.slim.maxHeartbeats}",
    s!"slim_max_rec_depth={cfg.slim.maxRecDepth}",
    s!"slim_cbv_max_steps={cfg.slim.cbvMaxSteps}",
    s!"slim_synth_max_heartbeats={cfg.slim.synthMaxHeartbeats}",
    s!"slim_simp_max_steps={cfg.slim.simpMaxSteps}",
    s!"slim_check_timeout_ms={cfg.slim.checkTimeoutMs}",
    s!"slim_eval_timeout_ms={cfg.slim.evalTimeoutMs}",
    s!"slim_build_timeout_ms={cfg.slim.buildTimeoutMs}",
    "",
    "# Heavy Ambient Lane (boot-preloads Mathlib + Lean)",
    s!"heavy_workers={cfg.heavy.count}",
    s!"heavy_mem_bytes={cfg.heavy.budget.memBytes}",
    s!"heavy_cpu_us={cfg.heavy.budget.cpuUsPer100ms}",
    s!"heavy_pids_max={cfg.heavy.budget.pids}",
    s!"heavy_soft_max_mem_mib={cfg.heavy.softMaxMemMiB}",
    s!"heavy_req_delta_mem_mib={cfg.heavy.reqDeltaMemMiB}",
    s!"heavy_high_water_mib={cfg.heavy.highWaterMiB}",
    s!"heavy_max_entries={cfg.heavy.maxEntries}",
    s!"heavy_max_mapped_regions={cfg.heavy.maxMappedRegions}",
    s!"heavy_preload_ambients={csv cfg.heavy.preloadAmbients}",
    s!"heavy_max_heartbeats={cfg.heavy.maxHeartbeats}",
    s!"heavy_max_rec_depth={cfg.heavy.maxRecDepth}",
    s!"heavy_cbv_max_steps={cfg.heavy.cbvMaxSteps}",
    s!"heavy_synth_max_heartbeats={cfg.heavy.synthMaxHeartbeats}",
    s!"heavy_simp_max_steps={cfg.heavy.simpMaxSteps}",
    s!"heavy_check_timeout_ms={cfg.heavy.checkTimeoutMs}",
    s!"heavy_eval_timeout_ms={cfg.heavy.evalTimeoutMs}",
    s!"heavy_build_timeout_ms={cfg.heavy.buildTimeoutMs}",
    "",
    "# Shared Nix RecipeCache & Routing Policy",
    s!"evict_strategy={cfg.evictPolicy.toString}",
    s!"routing_mode={cfg.routingMode.toString}",
    s!"evict_target_pct={cfg.evictTargetPct}",
    s!"max_dead_drafts_per_slot={cfg.maxDeadDraftsPerSlot}",
    s!"enable_disk_l2={if cfg.enableDiskL2 then 1 else 0}",
    s!"disk_store_dir={cfg.diskStoreDir}",
    s!"disk_max_entries={cfg.diskMaxEntries}",
    s!"heavy_import_roots={csv cfg.heavyImportRoots}",
    ""
  ]

/-- Content-addressed NixOS generation hash of a normalized `Lean4dNixConfig`. -/
def generationHash (cfg : Lean4dNixConfig) : ContentKey :=
  sha256Hex (renderLean4dNixConfig cfg).toUTF8.data.toList

def defaultRoundtripOk : Bool :=
  parseLean4dNixConfig (renderLean4dNixConfig defaultLean4dConfig) == defaultLean4dConfig

theorem defaultLean4dConfig_normalized :
    defaultLean4dConfig.normalized = defaultLean4dConfig := rfl

end LojitaSys.Lean4d.NixConfig
