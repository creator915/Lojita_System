import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Coalg
import Ownership.Spec
import LojitaSys.Chassis.ProtocolSpec

namespace LojitaSys.Chassis.ProtocolProofs
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle Ownership.Spec
open LojitaSys.Chassis.ProtocolSpec

/- ## 1. Categorical `T0` Abstract Interpretation (`VirtualCell`) & `lift` Inheritance -/

def AllCovered (b : Boundary.{0, 0} ProtoColor) : Prop :=
  ∀ i : b.1, (b.2 i).isCovered = true

theorem protoOp_edge_allCovered : (op : ProtoOp) → AllCovered op.edge.1 ∧ AllCovered op.edge.2
  | .wakeSrv =>
      ⟨fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl,
       fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl⟩
  | .reapSrvExit =>
      ⟨fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl,
       fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl⟩
  | .breakSrv =>
      ⟨fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl,
       fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl⟩
  | .reapWorker =>
      ⟨fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl, fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl⟩
  | .duplexBounded =>
      ⟨fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl, fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl⟩
  | .abortAll =>
      ⟨fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl, fun _ => rfl⟩

/-- Any `OrchProtoBase.lift spec` automatically inherits `AllCovered` on all ports in one line. -/
theorem orchProto_lift_inherits_covered (spec : LiftSpec.{0, 0} OrchProtoBase)
    (a : (OrchProtoBase.lift spec).ArrowIdx) :
    AllCovered ((OrchProtoBase.lift spec).arrowEdge a).1 ∧
    AllCovered ((OrchProtoBase.lift spec).arrowEdge a).2 :=
  protoOp_edge_allCovered a.1

private def opPortShapes : ProtoOp → PortShape × PortShape
  | .wakeSrv       => (.ofLen 3, .ofLen 3)
  | .reapSrvExit   => (.ofLen 3, .ofLen 3)
  | .breakSrv      => (.ofLen 3, .ofLen 3)
  | .reapWorker    => (.pair, .pair)
  | .duplexBounded => (.pair, .pair)
  | .abortAll      => (.ofLen 3, .unit)

/-- Positive abstract-interpretation `VirtualCell`: every legal `ProtoOp` projects into `safeWaitPro`. -/
def orchProto_sound :
    VirtualCell projSafe projSafe (.single orchProtoPro) safeWaitPro :=
  .mk opPortShapes fun
    | .wakeSrv =>
      .baseOfEq _ _ (Prod.ext
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl)))
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl))))
    | .reapSrvExit =>
      .baseOfEq _ _ (Prod.ext
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl)))
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl))))
    | .breakSrv =>
      .baseOfEq _ _ (Prod.ext
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl)))
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl))))
    | .reapWorker =>
      .baseOfEq _ _ (Prod.ext
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl))))
    | .duplexBounded =>
      .baseOfEq _ _ (Prod.ext
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl))))
    | .abortAll =>
      .baseOfEq _ _ (Prod.ext
        (Sigma.ext rfl (heq_of_eq (funext fun | ⟨⟨0, _⟩⟩ => rfl | ⟨⟨1, _⟩⟩ => rfl | ⟨⟨2, _⟩⟩ => rfl)))
        rfl)

def ProAllCovered : Proarrow.{0, 0} OrchProtoTree OrchProtoTree → Prop
  | .mk K het => ∀ k : K, AllCovered (het k).edge.1 ∧ AllCovered (het k).edge.2

private theorem composeArrow_edge_eq (a₁ a₂ : PolyArrow OrchProtoTree.subColor OrchProtoTree.subColor)
    (h : Composable a₁ a₂) : (composeArrow a₁ a₂ h).edge = (a₁.edge.1, a₂.edge.2) := by
  cases a₁ <;> cases a₂
  · rfl
  · exact Bool.noConfusion h.down.down.1
  · exact Bool.noConfusion h.down.down.1
  · rfl

private theorem vcompProf_allCovered {P Q : Proarrow.{0, 0} OrchProtoTree OrchProtoTree}
    (hP : ProAllCovered P) (hQ : ProAllCovered Q) :
    ProAllCovered (vcompProf P Q) := by
  cases P with
  | mk K₁ het₁ =>
    cases Q with
    | mk K₂ het₂ =>
      dsimp only [vcompProf, ProAllCovered]
      intro ⟨k₁, k₂, hComp⟩
      rw [composeArrow_edge_eq]
      exact ⟨(hP k₁).1, (hQ k₂).2⟩

/-- Every valid chain of `orchProtoPro` steps preserves `AllCovered` across `evalChain` cut-elimination. -/
inductive ProtoValidChain : ProChain.{0, 0} OrchProtoTree OrchProtoTree → Prop where
  | single : ProtoValidChain (.single orchProtoPro)
  | cons   {rest : ProChain.{0, 0} OrchProtoTree OrchProtoTree} :
      ProtoValidChain rest → ProtoValidChain (.cons orchProtoPro rest)

theorem protoValidChain_allCovered {ch : ProChain.{0, 0} OrchProtoTree OrchProtoTree}
    (hV : ProtoValidChain ch) :
    ProAllCovered (evalChain ch) := by
  induction hV with
  | single =>
    intro op
    exact protoOp_edge_allCovered op
  | @cons rest hRest ih =>
    cases hRest with
    | single =>
      exact vcompProf_allCovered protoOp_edge_allCovered ih
    | cons _ =>
      exact vcompProf_allCovered protoOp_edge_allCovered ih

/- ## 2. Dialectica `: False` Anti-Vacuity Refutations (Audited Bugs B1–B5 + `ad2f114`) -/

private def HasFalse (b : Boundary.{0, 0} Bool) : Prop :=
  ∃ i : b.1, b.2 i = false

private theorem refute_uncovered_out (e : Hyperedge.{0, 0, 0} ProtoColor ProtoColor)
    (hBadOut : ∃ j : e.2.1, (e.2.2 j).isCovered = false) :
    VirtualCell projSafe projSafe (.single (.mk PUnit (fun _ => .base e))) safeWaitPro → False := by
  intro ⟨mapK, hetM⟩
  have hOutEq := congrArg Prod.snd (PolyArrowMap.edge_eq (hetM .unit))
  rcases hBadOut with ⟨j, hj⟩
  have hHasSrc : HasFalse (Boundary.map ProtoColor.isCovered e.2) := ⟨j, hj⟩
  have hHasTgt : HasFalse ((match mapK .unit with
      | (a, b) => PolyArrow.base (inC := SafeBoolTree.subColor) (outC := SafeBoolTree.subColor)
          (⟨a.Idx, fun _ => true⟩, ⟨b.Idx, fun _ => true⟩)).edge).2 := hOutEq ▸ hHasSrc
  rcases mapK .unit with ⟨a, b⟩
  rcases hHasTgt with ⟨_, hEq⟩
  exact Bool.noConfusion hEq

/-- Anti-vacuity refutation 1 (`ad2f114` bug): awake lazy server without `ckptChildFd` in pollSet. -/
def bugPro_oldAwakeNoPidfd : Proarrow.{0, 0} OrchProtoTree OrchProtoTree :=
  .mk PUnit (fun _ => .base (Boundary.ofList [.hostReady, .srvAwake, .workerLive], Boundary.unit .uncovered))

theorem refute_old_awake_no_pidfd :
    VirtualCell projSafe projSafe (.single bugPro_oldAwakeNoPidfd) safeWaitPro → False :=
  refute_uncovered_out _ ⟨PUnit.unit, rfl⟩

/-- Anti-vacuity refutation 2 (B1a): blocking `accept` / unbounded `recvWireFrame` inside `CheckpointServer`. -/
def bugPro_blockingAccept : Proarrow.{0, 0} OrchProtoTree OrchProtoTree :=
  .mk PUnit (fun _ => .base (Boundary.unit .srvAwake, Boundary.unit .uncovered))

theorem refute_blocking_accept :
    VirtualCell projSafe projSafe (.single bugPro_blockingAccept) safeWaitPro → False :=
  refute_uncovered_out _ ⟨PUnit.unit, rfl⟩

/-- Anti-vacuity refutation 3 (B1b): `wakeServerFree` failure spinning on open `listenFd` without backoff/breaker. -/
def bugPro_wakeFailSpin : Proarrow.{0, 0} OrchProtoTree OrchProtoTree :=
  .mk PUnit (fun _ => .base (Boundary.pair .hostReady .srvDormant, Boundary.unit .uncovered))

theorem refute_wake_fail_spin :
    VirtualCell projSafe projSafe (.single bugPro_wakeFailSpin) safeWaitPro → False :=
  refute_uncovered_out _ ⟨PUnit.unit, rfl⟩

/-- Anti-vacuity refutation 4 (B2): sequential blocking `writeAll` before `readAll` on finite pipe buffer. -/
def bugPro_seqPipeWriteBeforeRead : Proarrow.{0, 0} OrchProtoTree OrchProtoTree :=
  .mk PUnit (fun _ => .base (Boundary.pair .hostReady .pipeDuplex, Boundary.unit .uncovered))

theorem refute_seq_pipe_write_before_read :
    VirtualCell projSafe projSafe (.single bugPro_seqPipeWriteBeforeRead) safeWaitPro → False :=
  refute_uncovered_out _ ⟨PUnit.unit, rfl⟩

/-- Anti-vacuity refutation 5 (B3): blocking `childReap(false)` after `gotEof` bypassing `timeoutMs`. -/
def bugPro_blockingReapAfterEof : Proarrow.{0, 0} OrchProtoTree OrchProtoTree :=
  .mk PUnit (fun _ => .base (Boundary.pair .hostReady .workerLive, Boundary.unit .uncovered))

theorem refute_blocking_reap_after_eof :
    VirtualCell projSafe projSafe (.single bugPro_blockingReapAfterEof) safeWaitPro → False :=
  refute_uncovered_out _ ⟨PUnit.unit, rfl⟩

/-- Anti-vacuity refutation 6 (B4): `alwaysOn` server crash with open parent `listenFd` and unmonitored `ckptChildFd`. -/
def bugPro_unmonitoredAlwaysOn : Proarrow.{0, 0} OrchProtoTree OrchProtoTree :=
  .mk PUnit (fun _ => .base (Boundary.pair .srvAwake .workerLive, Boundary.unit .uncovered))

theorem refute_unmonitored_alwaysOn :
    VirtualCell projSafe projSafe (.single bugPro_unmonitoredAlwaysOn) safeWaitPro → False :=
  refute_uncovered_out _ ⟨PUnit.unit, rfl⟩

/-- Anti-vacuity refutation 7 (B5): oversized task (`slots > maxSlots`) admitted into `DriverMain` `staged` queue. -/
def bugPro_oversizedSlot : Proarrow.{0, 0} OrchProtoTree OrchProtoTree :=
  .mk PUnit (fun _ => .base (Boundary.unit .hostReady, Boundary.unit .uncovered))

theorem refute_oversized_slot :
    VirtualCell projSafe projSafe (.single bugPro_oversizedSlot) safeWaitPro → False :=
  refute_uncovered_out _ ⟨PUnit.unit, rfl⟩

/- ## 3. Global Wait-For DAG Acyclicity Theorem -/

inductive WaitPath : ProcLayer → ProcLayer → Prop where
  | single {u v : ProcLayer} : WaitEdge u v → WaitPath u v
  | step   {u v w : ProcLayer} : WaitEdge u v → WaitPath v w → WaitPath u w

theorem waitPath_rank_lt {u v : ProcLayer} (h : WaitPath u v) : v.rank < u.rank := by
  induction h with
  | single he => exact he
  | step he _ ih => exact Nat.lt_trans ih he

/-- Master Theorem (Wait-For DAG Acyclicity): no cross-layer wait cycle of any length can exist. -/
theorem waitHierarchy_acyclic (u : ProcLayer) : ¬ WaitPath u u := by
  intro h
  exact Nat.lt_irrefl u.rank (waitPath_rank_lt h)

/- ## 4. Event-Coverage Theorems for Shared `buildOrchPollPlan` -/

theorem buildOrchPollPlan_covers_dormant (sup : SrvSupervisor) (ws : List Bool)
    (nowMs : Nat) (dl? : Option Nat) (hPhase : sup.phase = .dormant) :
    .ckptListen ∈ (buildOrchPollPlan (some sup) ws nowMs dl?).targets := by
  simp [buildOrchPollPlan, hPhase]

theorem buildOrchPollPlan_covers_awake (sup : SrvSupervisor) (ws : List Bool)
    (nowMs t0 : Nat) (dl? : Option Nat) (hPhase : sup.phase = .awake t0) :
    .ckptChild ∈ (buildOrchPollPlan (some sup) ws nowMs dl?).targets := by
  simp [buildOrchPollPlan, hPhase]

theorem buildOrchPollPlan_backoff_bounded (sup : SrvSupervisor) (ws : List Bool)
    (nowMs untilMs : Nat) (dl? : Option Nat) (hPhase : sup.phase = .backoff untilMs) :
    ∃ dt, (buildOrchPollPlan (some sup) ws nowMs dl?).timeoutMs? = some dt ∧
          dt ≤ (if untilMs > nowMs then max 1 (untilMs - nowMs) else 0) := by
  cases dl? with
  | none =>
    refine ⟨_, ?_, Nat.le_refl _⟩
    simp [buildOrchPollPlan, hPhase, minOptNat]
  | some dl =>
    refine ⟨min (if dl > nowMs then dl - nowMs else 0) (if untilMs > nowMs then max 1 (untilMs - nowMs) else 0), ?_, Nat.min_le_right _ _⟩
    simp [buildOrchPollPlan, hPhase, minOptNat]

private theorem workerPollTargetsAux_mem_child :
    ∀ (ws : List Bool) (base i : Nat), i < ws.length →
      .workerChild (base + i) ∈ workerPollTargetsAux base ws
  | [], _, _, h => by cases h
  | b :: rest, base, 0, _ => by
    cases b <;> simp [workerPollTargetsAux]
  | b :: rest, base, i + 1, h => by
    have hlt : i < rest.length := Nat.lt_of_succ_lt_succ h
    have ih := workerPollTargetsAux_mem_child rest (base + 1) i hlt
    have heq : base + 1 + i = base + (i + 1) := by omega
    rw [heq] at ih
    cases b <;> simp [workerPollTargetsAux, ih]

private theorem workerPollTargetsAux_mem_ipc :
    ∀ (ws : List Bool) (base i : Nat) (h : i < ws.length), ws[i] = true →
      .workerIpc (base + i) ∈ workerPollTargetsAux base ws
  | [], _, _, h, _ => by cases h
  | b :: rest, base, 0, _, hb => by
    simp only [List.getElem_cons_zero] at hb
    subst hb
    simp [workerPollTargetsAux]
  | b :: rest, base, i + 1, h, hb => by
    have hlt : i < rest.length := Nat.lt_of_succ_lt_succ h
    simp only [List.getElem_cons_succ] at hb
    have ih := workerPollTargetsAux_mem_ipc rest (base + 1) i hlt hb
    have heq : base + 1 + i = base + (i + 1) := by omega
    rw [heq] at ih
    cases b <;> simp [workerPollTargetsAux, ih]

/-- Every active worker's `childFd` is ALWAYS in the poll set (prevents grandchild-held fd hangs). -/
theorem buildOrchPollPlan_covers_workerChild (sup? : Option SrvSupervisor) (ws : List Bool)
    (nowMs : Nat) (dl? : Option Nat) (i : Nat) (hi : i < ws.length) :
    .workerChild i ∈ (buildOrchPollPlan sup? ws nowMs dl?).targets := by
  have h := workerPollTargetsAux_mem_child ws 0 i hi
  simp only [Nat.zero_add] at h
  simp [buildOrchPollPlan, h]

/-- Every worker with an open `ipcFd` has `.workerIpc i` in the poll set. -/
theorem buildOrchPollPlan_covers_workerIpc (sup? : Option SrvSupervisor) (ws : List Bool)
    (nowMs : Nat) (dl? : Option Nat) (i : Nat) (hi : i < ws.length) (hOpen : ws[i] = true) :
    .workerIpc i ∈ (buildOrchPollPlan sup? ws nowMs dl?).targets := by
  have h := workerPollTargetsAux_mem_ipc ws 0 i hi hOpen
  simp only [Nat.zero_add] at h
  simp [buildOrchPollPlan, h]

/- ## 5. Round-Robin Fairness & Starvation-Freedom for `selectReadyFair` -/

private theorem selectReadyFairAux_valid (masks : List Nat) (n start : Nat) (hn : n = masks.length)
    (hPos : 0 < n) :
    ∀ steps idx nextCur, selectReadyFairAux masks n start steps = some (idx, nextCur) →
      idx < masks.length ∧ nextCur = (idx + 1) % masks.length ∧
      ∃ m, masks[idx]? = some m ∧ m != 0
  | 0, _, _, h => by simp [selectReadyFairAux] at h
  | step + 1, idx, nextCur, h => by
    simp only [selectReadyFairAux] at h
    cases hm : masks[(start + (n - (step + 1))) % n]? with
    | none =>
      rw [hm] at h
      exact selectReadyFairAux_valid masks n start hn hPos step idx nextCur h
    | some m =>
      rw [hm] at h
      dsimp only at h
      by_cases hnz : (m != 0) = true
      · simp only [hnz, ↓reduceIte] at h
        injection h with hPair
        injection hPair with hIdx hNext
        subst hIdx; subst hNext
        refine ⟨?_, ?_, m, hm, hnz⟩
        · rw [← hn]; exact Nat.mod_lt _ hPos
        · rw [← hn]
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte] at h
        exact selectReadyFairAux_valid masks n start hn hPos step idx nextCur h

theorem selectReadyFair_valid (cursor : Nat) (masks : List Nat) (idx nextCur : Nat)
    (h : selectReadyFair cursor masks = some (idx, nextCur)) :
    idx < masks.length ∧ nextCur = (idx + 1) % masks.length ∧
    ∃ m, masks[idx]? = some m ∧ m != 0 := by
  simp only [selectReadyFair] at h
  by_cases h0 : masks.length == 0
  · simp [h0] at h
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    have hPos : 0 < masks.length := Nat.pos_of_ne_zero (by simpa using h0)
    exact selectReadyFairAux_valid masks masks.length (cursor % masks.length) rfl hPos masks.length idx nextCur h

private theorem selectReadyFairAux_hits_offset (masks : List Nat) (n start : Nat) (hn : n = masks.length) :
    ∀ steps k, k < steps → steps ≤ n →
      (∃ m, masks[(start + (n - steps + k)) % n]? = some m ∧ m != 0) →
      (selectReadyFairAux masks n start steps).isSome = true
  | 0, _, hk, _, _ => by cases hk
  | step + 1, 0, _, hle, ⟨m, hm, hnz⟩ => by
    have hOff : n - (step + 1) + 0 = n - (step + 1) := by omega
    rw [hOff] at hm
    simp [selectReadyFairAux, hm, hnz]
  | step + 1, k + 1, hk, hle, ⟨m, hm, hnz⟩ => by
    simp only [selectReadyFairAux]
    cases hm0 : masks[(start + (n - (step + 1))) % n]? with
    | none =>
      have hOff : n - (step + 1) + (k + 1) = n - step + k := by omega
      rw [hOff] at hm
      exact selectReadyFairAux_hits_offset masks n start hn step k (Nat.lt_of_succ_lt_succ hk) (by omega) ⟨m, hm, hnz⟩
    | some m0 =>
      by_cases hnz0 : (m0 != 0) = true
      · simp [hnz0]
      · simp only [hnz0, Bool.false_eq_true, ↓reduceIte]
        have hOff : n - (step + 1) + (k + 1) = n - step + k := by omega
        rw [hOff] at hm
        exact selectReadyFairAux_hits_offset masks n start hn step k (Nat.lt_of_succ_lt_succ hk) (by omega) ⟨m, hm, hnz⟩

/-- Completeness: if ANY slot `j < masks.length` is non-zero, `selectReadyFair` returns `some _`. -/
theorem selectReadyFair_complete (cursor : Nat) (masks : List Nat) (j : Nat)
    (hj : j < masks.length) (hReady : masks[j] != 0) :
    (selectReadyFair cursor masks).isSome = true := by
  have hPos : 0 < masks.length := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have hNe0 : (masks.length == 0) = false := by
    simp [Nat.ne_of_gt hPos]
  simp only [selectReadyFair, hNe0, Bool.false_eq_true, ↓reduceIte]
  let n := masks.length
  let s := cursor % n
  let k := (j + n - s) % n
  have hsLt : s < n := Nat.mod_lt _ hPos
  have hkLt : k < n := Nat.mod_lt _ hPos
  have hMod : (s + (n - n + k)) % n = j := by
    have h1 : n - n + k = k := by omega
    rw [h1]
    have h2 : (s + k) % n = (s + (j + n - s)) % n := by
      rw [Nat.add_mod s k n]
      simp only [k, Nat.mod_mod]
      rw [← Nat.add_mod s (j + n - s) n]
    rw [h2]
    have h3 : s + (j + n - s) = j + n := by omega
    rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  apply selectReadyFairAux_hits_offset masks n s rfl n k hkLt (Nat.le_refl n)
  refine ⟨masks[j], ?_, hReady⟩
  rw [hMod]
  exact List.getElem?_eq_getElem hj

/-- Anti-starvation: when cursor sits at slot `j` and `masks[j] != 0`, `selectReadyFair` picks `j` immediately. -/
theorem selectReadyFair_immediate_at_cursor (masks : List Nat) (j : Nat)
    (hj : j < masks.length) (hReady : masks[j] != 0) :
    selectReadyFair j masks = some (j, (j + 1) % masks.length) := by
  have hPos : 0 < masks.length := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have hNe0 : (masks.length == 0) = false := by simp [Nat.ne_of_gt hPos]
  cases hLen : masks.length with
  | zero => omega
  | succ m =>
    have hMod : j % (m + 1) = j := Nat.mod_eq_of_lt (hLen ▸ hj)
    have hSub : m + 1 - (m + 1) = 0 := Nat.sub_self _
    have hIdx : (j % (m + 1) + (m + 1 - (m + 1))) % (m + 1) = j := by
      rw [hSub, Nat.add_zero, hMod, hMod]
    have hGet : masks[j]? = some masks[j] := List.getElem?_eq_getElem hj
    simp only [selectReadyFair, hLen, selectReadyFairAux,
      hIdx, hGet, hReady, ↓reduceIte]
    rfl

/- ## 6. Circuit-Breaker Livelock-Freedom Theorems -/

theorem stepSrvWake_fail_breaks_at_limit (sup : SrvSupervisor) (nowMs : Nat)
    (hLim : sup.consecWakeFails + 1 >= sup.maxFailures) :
    stepSrvWake sup nowMs false = ({ sup with phase := .broken, consecWakeFails := sup.consecWakeFails + 1 }, true) := by
  simp [stepSrvWake, hLim]

theorem stepSrvWake_fail_backoff_before_limit (sup : SrvSupervisor) (nowMs : Nat)
    (hLt : sup.consecWakeFails + 1 < sup.maxFailures) :
    let nf := sup.consecWakeFails + 1
    stepSrvWake sup nowMs false = ({ sup with phase := .backoff (nowMs + sup.backoffStepMs * nf), consecWakeFails := nf }, false) := by
  have hNot : ¬ (sup.consecWakeFails + 1 >= sup.maxFailures) := by omega
  simp [stepSrvWake, hNot]

theorem stepSrvExit_rapid_crash_breaks_at_limit (sup : SrvSupervisor) (t0 nowMs : Nat)
    (hPhase : sup.phase = .awake t0) (hRapid : nowMs < t0 + sup.rapidWindowMs)
    (hLim : sup.rapidCrashes + 1 >= sup.maxFailures) :
    stepSrvExit sup nowMs = ({ sup with phase := .broken, rapidCrashes := sup.rapidCrashes + 1 }, true) := by
  simp [stepSrvExit, hPhase, hRapid, hLim]

theorem stepSrvExit_normal_idle_resets (sup : SrvSupervisor) (t0 nowMs : Nat)
    (hPhase : sup.phase = .awake t0) (hIdle : nowMs >= t0 + sup.rapidWindowMs) :
    stepSrvExit sup nowMs = ({ sup with phase := .dormant, consecWakeFails := 0, rapidCrashes := 0 }, false) := by
  have hNotRapid : ¬ (nowMs < t0 + sup.rapidWindowMs) := by omega
  simp [stepSrvExit, hPhase, hNotRapid]

theorem stepSrvBackoffTick_resumes (sup : SrvSupervisor) (untilMs nowMs : Nat)
    (hPhase : sup.phase = .backoff untilMs) (hDue : nowMs >= untilMs) :
    (stepSrvBackoffTick sup nowMs).phase = .dormant := by
  simp [stepSrvBackoffTick, hPhase, hDue]

/- ## 7. Duplex Pipe Deadlock-Freedom & Unbypassable Timeout Theorems -/

theorem stepDuplexPlan_timeout_unbypassable (st : DuplexState) (nowMs maxSlice : Nat)
    (hHasDl : st.deadlineMs > 0) (hExp : nowMs >= st.deadlineMs) :
    stepDuplexPlan st nowMs maxSlice = .killTimeout := by
  simp [stepDuplexPlan, hHasDl, hExp]

theorem stepDuplexPlan_simultaneous_rw (st : DuplexState) (nowMs maxSlice : Nat)
    (hNotExp : st.deadlineMs = 0 ∨ nowMs < st.deadlineMs)
    (hInOpen : st.stdinOpen = true) (hInRem : st.stdinRem > 0)
    (hOutOpen : st.stdoutOpen = true) :
    ∃ slice, stepDuplexPlan st nowMs maxSlice = .pollNow true true (!st.childExited) slice := by
  have hCond : (st.deadlineMs > 0 && nowMs >= st.deadlineMs) = false := by
    rcases hNotExp with h0 | hlt
    · simp [h0]
    · simp [Nat.not_le_of_lt hlt]
  refine ⟨if st.deadlineMs == 0 then maxSlice else max 1 (min maxSlice (st.deadlineMs - nowMs)), ?_⟩
  simp [stepDuplexPlan, hCond, hInOpen, hInRem, hOutOpen]

theorem stepDuplexPlan_finishes_when_done (st : DuplexState) (nowMs maxSlice : Nat)
    (hNotExp : st.deadlineMs = 0 ∨ nowMs < st.deadlineMs)
    (hExited : st.childExited = true) (hOutClosed : st.stdoutOpen = false) :
    stepDuplexPlan st nowMs maxSlice = .finishReaped := by
  have hCond : (st.deadlineMs > 0 && nowMs >= st.deadlineMs) = false := by
    rcases hNotExp with h0 | hlt
    · simp [h0]
    · simp [Nat.not_le_of_lt hlt]
  simp [stepDuplexPlan, hCond, hExited, hOutClosed]

/- ## 8. Driver Pipeline Admission & Bounded Low-Memory Theorems -/

theorem admitItemSlot_iff (maxSlots itemSlots : Nat) :
    admitItemSlot maxSlots itemSlots = true ↔ 1 ≤ itemSlots ∧ itemSlots ≤ maxSlots := by
  simp [admitItemSlot]

/-- If every staged item passes `admitItemSlot maxSlots`, an empty solve pool ALWAYS finds a fitting item. -/
theorem admissible_nonempty_fits (maxSlots : Nat) (staged : List Nat)
    (hNe : staged ≠ []) (hAdm : ∀ s ∈ staged, admitItemSlot maxSlots s = true) :
    ∃ s ∈ staged, s ≤ maxSlots := by
  cases staged with
  | nil => exact absurd rfl hNe
  | cons s rest =>
    have hs := (admitItemSlot_iff maxSlots s).mp (hAdm s (List.mem_cons_self ..))
    exact ⟨s, List.mem_cons_self .., hs.2⟩

theorem classifyDriverLoop_lowMem_bounded (allIdle noMoreWork : Bool) (ticks maxTicks : Nat)
    (hNotDone : !(allIdle && noMoreWork) = true) (hLim : ticks >= maxTicks) :
    classifyDriverLoop allIdle noMoreWork false true ticks maxTicks = .lowMemAbort := by
  cases allIdle <;> cases noMoreWork <;> simp [classifyDriverLoop, hLim] at hNotDone ⊢

/- ## 9. Concurrent Lazy vs Always-On Bisimulation (`VirtualCell` connecting `Ownership.Spec`) -/

def ConcurrentEagerRel {s : ResSt} (slot : ConcurrentSlot s) (st : ResModel s) : Prop :=
  slot.diskView = st

theorem concurrentEagerRel_bisim {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool) :
    IsBisimulation (toConcurrentCoalg c sleepAfter) c.toServerCoalg (ConcurrentEagerRel (s := s)) := by
  intro slot st hRel q
  subst hRel
  cases sleepAfter <;> exact ⟨rfl, rfl⟩

/-- Virtual Equipment bisimulation 2-cell linking `ConcurrentSlot` to eager `LoopServerCoalg`. -/
def concurrentLazyBisimCell {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool) (q : sig.req.Denote) :
    VirtualCell
      (stepStateMap (toConcurrentCoalg c sleepAfter) q)
      (stepStateMap c.toServerCoalg q)
      (.single (relPro (ConcurrentEagerRel (s := s))))
      (relPro (ConcurrentEagerRel (s := s))) :=
  bisimToVirtualCell (concurrentEagerRel_bisim c sleepAfter) q

theorem concurrent_lazy_alwaysOn_equiv {s : ResSt} {sig : WireSig}
    (c : LoopServerCoalg s sig) (sleepAfter : Bool) (slot : ConcurrentSlot s) :
    (toConcurrentCoalg c sleepAfter).unfold slot = c.toServerCoalg.unfold slot.diskView :=
  bisim_unfold_eq (concurrentEagerRel_bisim c sleepAfter) rfl

/- ## 10. Cleanroom Isolation, Bounded PTY, and Decoupled Eval/Publish Theorems -/

theorem buildCleanroomDockerArgs_hardened (role : ProbeRole) (spec : CleanroomDockerSpec) :
    isCleanroomHardenedArgs role (buildCleanroomDockerArgs role spec) = true := by
  cases role <;> simp [isCleanroomHardenedArgs, buildCleanroomDockerArgs]

theorem buildCleanroomDockerArgs_sealedExe_masks_workspace (spec : CleanroomDockerSpec) :
    "/workspace:ro,size=1m" ∈ buildCleanroomDockerArgs .sealedExe spec := by
  simp [buildCleanroomDockerArgs]

theorem buildCleanroomDockerArgs_network_none (role : ProbeRole) (spec : CleanroomDockerSpec) :
    "--network=none" ∈ buildCleanroomDockerArgs role spec := by
  cases role <;> simp [buildCleanroomDockerArgs]

theorem buildCleanroomDockerArgs_cap_drop_all (role : ProbeRole) (spec : CleanroomDockerSpec) :
    "--cap-drop=ALL" ∈ buildCleanroomDockerArgs role spec := by
  cases role <;> simp [buildCleanroomDockerArgs]

/-- Dialectica anti-vacuity refutation: an unmasked `sealedExe` docker invocation without `--network=none`
    can NEVER satisfy `isCleanroomHardenedArgs .sealedExe`. -/
theorem refute_unisolated_sealedExe_container :
    isCleanroomHardenedArgs .sealedExe ["run", "--rm", "img", "/opt/lojita_test/executable"] = true → False := by
  intro h
  simp [isCleanroomHardenedArgs] at h

theorem stepPtyPlan_timeout_unbypassable (st : PtyLoopState) (nowMs maxSlice : Nat)
    (hHasDl : st.deadlineMs > 0) (hExp : nowMs >= st.deadlineMs) :
    stepPtyPlan st nowMs maxSlice = .killTimeout := by
  simp [stepPtyPlan, hHasDl, hExp]

theorem stepPtyPlan_finishes_when_reaped_and_drained (st : PtyLoopState) (nowMs maxSlice : Nat)
    (hNotExp : st.deadlineMs = 0 ∨ nowMs < st.deadlineMs)
    (hExited : st.childExited = true) (hClosed : st.masterOpen = false) :
    stepPtyPlan st nowMs maxSlice = .finishReaped := by
  have hCond : (st.deadlineMs > 0 && nowMs >= st.deadlineMs) = false := by
    rcases hNotExp with h0 | hlt
    · simp [h0]
    · simp [Nat.not_le_of_lt hlt]
  simp [stepPtyPlan, hCond, hExited, hClosed]

theorem stepPtyPlan_fires_scheduled_action (st : PtyLoopState) (nowMs maxSlice actMs : Nat)
    (hNotExp : st.deadlineMs = 0 ∨ nowMs < st.deadlineMs)
    (hLive : st.childExited = false) (hAct : st.nextActionMs = some actMs) (hDue : nowMs >= actMs) :
    stepPtyPlan st nowMs maxSlice = .fireAction := by
  have hCond : (st.deadlineMs > 0 && nowMs >= st.deadlineMs) = false := by
    rcases hNotExp with h0 | hlt
    · simp [h0]
    · simp [Nat.not_le_of_lt hlt]
  simp [stepPtyPlan, hCond, hLive, hAct, hDue]

theorem canStartPublish_strictly_serial (hasQueue : Bool) :
    canStartPublish true hasQueue = false := by
  simp [canStartPublish]

theorem admitEvalSlot_bounded (maxEvalSlots runningEvals : Nat) (hasQueue : Bool)
    (hFull : runningEvals >= maxEvalSlots) :
    admitEvalSlot maxEvalSlots runningEvals hasQueue = false := by
  simp [admitEvalSlot, Nat.not_lt.mpr hFull]

theorem computeEvalTimeoutMs_bounded (branchCount branchWorkers : Nat) :
    1200000 ≤ computeEvalTimeoutMs branchCount branchWorkers ∧
    computeEvalTimeoutMs branchCount branchWorkers ≤ 3600000 := by
  unfold computeEvalTimeoutMs
  dsimp only
  constructor <;> omega

end LojitaSys.Chassis.ProtocolProofs
