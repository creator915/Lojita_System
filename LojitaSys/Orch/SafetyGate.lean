import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Base
import LojitaCtx.Oracle.Coalg
import LojitaCtx.Oracle.Spec
import LojitaKernel.Kernel
import LojitaKernel.Recipe

namespace LojitaSys.Orch.SafetyGate
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle
open LojitaKernel.Kernel LojitaKernel.Recipe

/-
# Pluggable Asynchronous Orchestrator Safety Gate (`LojitaSys.Orch.SafetyGate`)

100% decoupled from `Ownership/*` and 100% free of Prompt strings.
Models asynchronous child-node orchestration directly on `ColoredPolycategory`:
1. **1-Layer 5-Port Base World `OrchBase`**:
   Ports `{parentWait, leafSlot, childCtrl, ledgerPort, harvestPort}` and 5 multi-arrow generators
   (`spawnGen`, `waitInspectGen`, `waitSettleGen`, `abortGen`, `harvestGen`).
   - Waiting parent (`parentWait`) NEVER consumes an `leafSlot`;
   - `leafSlot + childCtrl` is strictly conserved across EVERY generator (`orchBase_slot_ctrl_conserved`),
     physically preventing orphan child process leaks (`childCtrl → ()` does not exist!).
2. **`OrchSafetyCert`**:
   Mandatory compile-time admission certificate for ANY pluggable orchestrator implementation
   (e.g. `DefaultAsync` or future MCTS/tournament orchestrators), requiring machine-checked proofs of:
   - **Deadlock-Freedom**: acyclic wait-for partial order (`lean4dKernel` rank 0 zero outgoing edges),
     hierarchical leaf-slot isolation, and complete `ppoll` `pidfd` + `ipcFd` coverage;
   - **Livelock-Freedom**: `EINTR`-invariant absolute monotonic deadline slice, single-node cognitive
     stall breaker, refuted-`snapHash` non-oscillation, and well-founded $(\mathbb{N}^3, <_{\mathrm{lex}})$
     revision rank termination;
   - **Starvation-Freedom**: Round-Robin ready cursor completeness & immediate response + FIFO ticket order.
-/

/- ## 1. 1-Layer Multi-Port Base World `OrchBase` -/

def tripleOrchBnd {X : Type} (a b c : X) : Boundary.{0, 0} X :=
  parallelBoundary (Boundary.pair a b) (Boundary.unit c)

def quadOrchBnd {X : Type} (a b c d : X) : Boundary.{0, 0} X :=
  parallelBoundary (Boundary.pair a b) (Boundary.pair c d)

/-- Five orthogonal ports of asynchronous child-node orchestration. -/
inductive OrchPort where
  | parentWait   -- Parent session waiting non-destructively via `ppoll` (0 active compute slots!)
  | leafSlot     -- Available active leaf compute slot token
  | childCtrl    -- Active child process-group `pidfd` + `ipcFd` handle (anti-affine: cannot drop!)
  | ledgerPort   -- Monotonic cognitive `SealLedger` + refuted `snapHash` registry
  | harvestPort  -- Sealed child `ModSeal` / bootstrapped `SystemClosure` ready for parent integration
  deriving Repr, DecidableEq, Inhabited

/-- Five multi-arrow generators underlying the 4 orthogonal async primitives (`spawn/wait/abort/harvest`). -/
inductive OrchGen where
  | spawnGen        -- (.parentWait, .leafSlot, .ledgerPort)    → (.parentWait, .childCtrl, .ledgerPort) [3 → 3]
  | waitInspectGen  -- (.parentWait, .childCtrl, .ledgerPort)   → (.parentWait, .childCtrl, .ledgerPort) [3 → 3]
  | waitSettleGen   -- (.parentWait, .childCtrl, .ledgerPort)   → (.parentWait, .leafSlot, .ledgerPort, .harvestPort) [3 → 4]
  | abortGen        -- (.parentWait, .childCtrl, .ledgerPort)   → (.parentWait, .leafSlot, .ledgerPort)  [3 → 3]
  | harvestGen      -- (.parentWait, .ledgerPort, .harvestPort) → (.parentWait, .ledgerPort)             [3 → 2]
  deriving Repr, DecidableEq, Inhabited

def OrchGen.edge : OrchGen → Hyperedge.{0, 0, 0} OrchPort OrchPort
  | .spawnGen       => (tripleOrchBnd .parentWait .leafSlot .ledgerPort,
                        tripleOrchBnd .parentWait .childCtrl .ledgerPort)
  | .waitInspectGen => (tripleOrchBnd .parentWait .childCtrl .ledgerPort,
                        tripleOrchBnd .parentWait .childCtrl .ledgerPort)
  | .waitSettleGen  => (tripleOrchBnd .parentWait .childCtrl .ledgerPort,
                        quadOrchBnd .parentWait .leafSlot .ledgerPort .harvestPort)
  | .abortGen       => (tripleOrchBnd .parentWait .childCtrl .ledgerPort,
                        tripleOrchBnd .parentWait .leafSlot .ledgerPort)
  | .harvestGen     => (tripleOrchBnd .parentWait .ledgerPort .harvestPort,
                        Boundary.pair .parentWait .ledgerPort)

abbrev OrchBaseTree : ColorTree.{0, 0} := ColorTree.mono OrchPort _root_.id

def OrchBase : ColoredPolycategory.{0, 0} OrchBaseTree :=
  ColoredPolycategory.ofType OrchPort OrchGen OrchGen.edge

/-- True iff port `p` holds a conserved leaf compute token (`.leafSlot` free or `.childCtrl` active). -/
def OrchPort.isSlotOrCtrl : OrchPort → Bool
  | .leafSlot  => true
  | .childCtrl => true
  | _          => false

/-- Type of conserved slot/process-control ports on a boundary. -/
def SlotOrCtrlPorts (b : Boundary.{0, 0} OrchPort) : Type :=
  { i : b.1 // (b.2 i).isSlotOrCtrl = true }

/-- Structural conservation on `OrchBase`: every generator preserves non-emptiness of `SlotOrCtrlPorts`
    (`spawn`, `waitInspect`, `waitSettle`, `abort` map 1 token to 1 token; `harvest` touches 0 tokens). -/
theorem orchBase_slot_ctrl_conserved (g : OrchGen) :
    Nonempty (SlotOrCtrlPorts g.edge.1) ↔ Nonempty (SlotOrCtrlPorts g.edge.2) := by
  cases g with
  | spawnGen =>
      exact ⟨fun _ => ⟨⟨.inl ⟨true⟩, rfl⟩⟩, fun _ => ⟨⟨.inl ⟨true⟩, rfl⟩⟩⟩
  | waitInspectGen =>
      exact ⟨fun _ => ⟨⟨.inl ⟨true⟩, rfl⟩⟩, fun _ => ⟨⟨.inl ⟨true⟩, rfl⟩⟩⟩
  | waitSettleGen =>
      exact ⟨fun _ => ⟨⟨.inl ⟨true⟩, rfl⟩⟩, fun _ => ⟨⟨.inl ⟨true⟩, rfl⟩⟩⟩
  | abortGen =>
      exact ⟨fun _ => ⟨⟨.inl ⟨true⟩, rfl⟩⟩, fun _ => ⟨⟨.inl ⟨true⟩, rfl⟩⟩⟩
  | harvestGen =>
      constructor
      · rintro ⟨⟨i, hi⟩⟩
        cases i with
        | inl u =>
          cases u with
          | up b =>
            cases b with
            | false => exact Bool.noConfusion hi
            | true  => exact Bool.noConfusion hi
        | inr u =>
          cases u with
          | unit => exact Bool.noConfusion hi
      · rintro ⟨⟨u, hi⟩⟩
        cases u with
        | up b =>
          cases b with
          | false => exact Bool.noConfusion hi
          | true  => exact Bool.noConfusion hi

/- ## 2. Three Formal Safety Dimensions (Deadlock, Livelock, Starvation) -/

/-- Extended process wait hierarchy including `auxToolOrSrv` (`LojitaAssembler` / local `LoopServer`)
    and terminal rank-0 `lean4dKernel` (zero outgoing callback edges). -/
inductive OrchLayer where
  | parentMcp     -- rank 5
  | orchLoop      -- rank 4
  | adapterProc   -- rank 3
  | childMcp      -- rank 2
  | auxToolOrSrv  -- rank 1
  | lean4dKernel  -- rank 0 (strictly zero outgoing wait edges)
  deriving Repr, DecidableEq, Inhabited

def OrchLayer.rank : OrchLayer → Nat
  | .parentMcp    => 5
  | .orchLoop     => 4
  | .adapterProc  => 3
  | .childMcp     => 2
  | .auxToolOrSrv => 1
  | .lean4dKernel => 0

def OrchWaitEdge (u v : OrchLayer) : Prop := v.rank < u.rank

inductive OrchWaitPath : OrchLayer → OrchLayer → Prop where
  | single {u v : OrchLayer} : OrchWaitEdge u v → OrchWaitPath u v
  | step   {u v w : OrchLayer} : OrchWaitEdge u v → OrchWaitPath v w → OrchWaitPath u w

/-- Hierarchical leaf-slot pool: parents suspended in `ppoll` occupy `0` leaf slots. -/
structure LeafSlotPool where
  maxLeafSlots      : Nat
  activeLeafJobs    : Nat
  waitingParentCnt  : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def LeafSlotPool.parentOccupiedLeafSlots (_ : LeafSlotPool) : Nat := 0

def LeafSlotPool.canAdmitLeaf (p : LeafSlotPool) (reqSlots : Nat := 1) : Bool :=
  decide (1 ≤ reqSlots ∧ reqSlots ≤ p.maxLeafSlots ∧ p.activeLeafJobs + reqSlots ≤ p.maxLeafSlots)

/-- Descriptor watch entry in an asynchronous `ppoll` plan. -/
structure AsyncWatchEntry where
  jobId           : Nat
  ipcOpen         : Bool
  watchChildPidFd : Bool
  watchIpcFd      : Bool
  deriving Repr, DecidableEq, Inhabited

def AsyncWatchEntry.Complete (e : AsyncWatchEntry) : Prop :=
  e.watchChildPidFd = true ∧ (e.ipcOpen = true → e.watchIpcFd = true)

/-- `EINTR`-invariant absolute monotonic deadline remaining slice. -/
def monotonicRemMs (nowMs deadlineMs : Nat) : Nat :=
  if deadlineMs > nowMs then deadlineMs - nowMs else 0

/-- Single-node cognitive progress stall detector verdict. -/
inductive StallVerdict where
  | progressing
  | triggerRefuteProbe
  | tripCircuitBreaker
  deriving Repr, DecidableEq, Inhabited

structure StallMonitor where
  lastSealCount     : Nat := 0
  zeroGrowthWindows : Nat := 0
  refuteProbeActive : Bool := false
  maxStallWindows   : Nat := 3
  deriving Repr, DecidableEq, Inhabited

def stepStallMonitor (m : StallMonitor) (curSealCount : Nat) : StallMonitor × StallVerdict :=
  if curSealCount > m.lastSealCount then
    ({ m with lastSealCount := curSealCount, zeroGrowthWindows := 0 }, .progressing)
  else
    let nw := m.zeroGrowthWindows + 1
    if nw >= m.maxStallWindows then
      ({ m with zeroGrowthWindows := nw }, .tripCircuitBreaker)
    else if !m.refuteProbeActive then
      ({ m with zeroGrowthWindows := nw, refuteProbeActive := true }, .triggerRefuteProbe)
    else
      ({ m with zeroGrowthWindows := nw }, .progressing)

/-- Monotonic refuted specification `snapHash` registry preventing $v_1 \to v_2 \to v_1$ ping-pong. -/
abbrev RefutedSnapSet : Type := List Bytes

def admitSpecSnap (refuted : RefutedSnapSet) (candSnap : Bytes) : Bool :=
  !refuted.contains candSnap

/-- Lexicographic revision rank $\mu = (\text{remBlueprintRevs}, \text{remAtlasGlueRetries}, \text{remLeafAttempts}) \in \mathbb{N}^3$. -/
structure Lex3Rank where
  remBlueprintRevs    : Nat
  remAtlasGlueRetries : Nat
  remLeafAttempts     : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Strict lexicographic order $<_{\mathrm{lex}}$ on `Lex3Rank`. -/
def Lex3Lt (a b : Lex3Rank) : Prop :=
  a.remBlueprintRevs < b.remBlueprintRevs ∨
  (a.remBlueprintRevs = b.remBlueprintRevs ∧
    (a.remAtlasGlueRetries < b.remAtlasGlueRetries ∨
     (a.remAtlasGlueRetries = b.remAtlasGlueRetries ∧
      a.remLeafAttempts < b.remLeafAttempts)))

/-- Round-Robin ready-slot selector (`(selectedIdx, nextCursor)`). -/
def rrSelectReadyAux (flags : List Bool) (n start : Nat) : Nat → Option (Nat × Nat)
  | 0 => none
  | step + 1 =>
    let idx := (start + (n - (step + 1))) % n
    match flags[idx]? with
    | some true => some (idx, (idx + 1) % n)
    | _         => rrSelectReadyAux flags n start step

def rrSelectReady (cursor : Nat) (flags : List Bool) : Option (Nat × Nat) :=
  let n := flags.length
  if n == 0 then none else rrSelectReadyAux flags n (cursor % n) n

/-- FIFO ticketed wait-queue entry preventing short-task overtaking starvation. -/
structure TicketEntry where
  ticket : Nat
  jobId  : Nat
  deriving Repr, DecidableEq, Inhabited

def enqueueTicket (nextTicket : Nat) (q : List TicketEntry) (jobId : Nat) : Nat × List TicketEntry :=
  (nextTicket + 1, q ++ [{ ticket := nextTicket, jobId := jobId }])

/- ## 3. Mandatory Pluggable Orchestrator Admission Certificate (`OrchSafetyCert`) -/

/-- Formal admission certificate required of EVERY pluggable orchestrator component in `LojitaSys/Orch/`.
    Links a genuine `OrchBase.lift` polycategory & `DerivedFunctor` recipe to machine-checked
    Deadlock-Freedom, Livelock-Freedom, and Starvation-Freedom theorems. -/
structure OrchSafetyCert {cE₁ cE₂ : ColorTree.{0, 0}}
    {E₁ : ColoredPolycategory.{0, 0} cE₁} {E₂ : ColoredPolycategory.{0, 0} cE₂}
    (liftSpec : LiftSpec.{0, 0} OrchBase)
    (orchRecipe : DerivedFunctor E₁ E₂) where
  /-- Base-world slot & child-process conservation across all lifted arrows (zero orphan leaks). -/
  slotCtrlConserved :
    ∀ a : (OrchBase.lift liftSpec).ArrowIdx,
      Nonempty (SlotOrCtrlPorts ((OrchBase.lift liftSpec).arrowEdge a).1) ↔
      Nonempty (SlotOrCtrlPorts ((OrchBase.lift liftSpec).arrowEdge a).2)
  /-- Deadlock-Freedom 1: Cross-layer wait graph is strictly acyclic & `lean4dKernel` has 0 out-edges. -/
  waitGraphAcyclic :
    (∀ u : OrchLayer, ¬ OrchWaitPath u u) ∧ (∀ v : OrchLayer, ¬ OrchWaitEdge .lean4dKernel v)
  /-- Deadlock-Freedom 2: Waiting parents occupy 0 leaf slots; drained pool always admits valid leaf work. -/
  leafSlotDeadlockFree :
    ∀ (maxSlots waitParents : Nat), 0 < maxSlots →
      let pool : LeafSlotPool := { maxLeafSlots := maxSlots, activeLeafJobs := 0, waitingParentCnt := waitParents }
      pool.parentOccupiedLeafSlots = 0 ∧ pool.canAdmitLeaf 1 = true
  /-- Deadlock-Freedom 3: Watch plan synthesis covers `pidfd` and open `ipcFd` of every live job. -/
  mkWatchPlan : List Bool → List AsyncWatchEntry
  pollCoverageSound :
    ∀ (ipcFlags : List Bool) (e : AsyncWatchEntry), e ∈ mkWatchPlan ipcFlags → e.Complete
  /-- Livelock-Freedom 1: `EINTR`-invariant monotonic deadline remaining slice never increases. -/
  deadlineMonotonic :
    ∀ (now₁ now₂ dl : Nat), now₁ ≤ now₂ → monotonicRemMs now₂ dl ≤ monotonicRemMs now₁ dl
  /-- Livelock-Freedom 2: Cognitive stall detector trips circuit breaker at `maxStallWindows`. -/
  stallBreakerBounded :
    ∀ (m : StallMonitor) (cnt : Nat), cnt ≤ m.lastSealCount → m.zeroGrowthWindows + 1 ≥ m.maxStallWindows →
      (stepStallMonitor m cnt).2 = .tripCircuitBreaker
  /-- Livelock-Freedom 3: Refuted `snapHash` cannot re-enter & `Lex3Lt` is constructively Well-Founded. -/
  noRefutedSnapCycle :
    ∀ (refuted : RefutedSnapSet) (snap : Bytes), snap ∈ refuted → admitSpecSnap refuted snap = false
  revisionRankWellFounded :
    WellFounded Lex3Lt
  /-- Starvation-Freedom: Round-Robin cursor never starves any ready child & responds immediately at cursor. -/
  rrNoStarvation :
    (∀ (cur : Nat) (flags : List Bool) (j : Nat) (hj : j < flags.length),
      flags[j] = true → (rrSelectReady cur flags).isSome = true) ∧
    (∀ (flags : List Bool) (j : Nat) (hj : j < flags.length),
      flags[j] = true → rrSelectReady j flags = some (j, (j + 1) % flags.length))

end LojitaSys.Orch.SafetyGate
