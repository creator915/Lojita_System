import LojitaCtx.ColoredPolycategory
import Ownership.Base
import Ownership.Spec
import Ownership.ModelFunctor
import LojitaSys.Cache.Spec
import LojitaSys.Cache.Proofs
import LojitaSys.Resource.ElementSpec
import LojitaSys.Resource.BudgetLift
import LojitaSys.Admin.Spec

namespace LojitaSys.Admin.Proofs
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix Ownership.Base Ownership.Spec Ownership.ModelFunctor
open LojitaSys.Cache.Spec LojitaSys.Cache.Proofs
open LojitaSys.Resource.ElementSpec LojitaSys.Resource.BudgetLift LojitaSys.Admin.Spec

/- ## 1. Color-Preserving Refinement Functor `budgetOwnCat ⟶ Ownership.ModelFunctor.ownModelCat` -/

private def forgetObjCatFunctor : (c : QuadColor) →
    ColorFunctor (forgetBudgetColorMap.sub c)
      ((budgetOwnLiftSpec env).objCat c)
      ((ownModelLiftSpec env).objCat c)
  | .dat       => .color (fun x => .point x x) PEmpty.elim (fun a => PEmpty.elim a)
  | .res       => .color (fun x => .point x x.2) PEmpty.elim (fun a => PEmpty.elim a)
  | .ctrl      => .color (fun x => .point x x.2) PEmpty.elim (fun a => PEmpty.elim a)
  | .sharedSrv => .color (fun x => .point x x) PEmpty.elim (fun a => PEmpty.elim a)

private theorem pairBFib_map_eq (c₁ c₂ : QuadColor)
    (x : (budgetSubColor c₁).Obj) (y : (budgetSubColor c₂).Obj) :
    Boundary.map (mapFiberObj forgetBudgetColorMap.sub (Boundary.pair c₁ c₂))
      (⟨ULift.{0} Bool, fun | ⟨false⟩ => ⟨⟨false⟩, x⟩ | ⟨true⟩ => ⟨⟨true⟩, y⟩⟩ :
        Boundary.{0, 0} (FiberObj budgetSubColor (Boundary.pair c₁ c₂))) =
    (⟨ULift.{0} Bool, fun
      | ⟨false⟩ => ⟨⟨false⟩, forgetBudgetFiber c₁ x⟩
      | ⟨true⟩  => ⟨⟨true⟩, forgetBudgetFiber c₂ y⟩⟩ :
        Boundary.{0, 0} (FiberObj ownModelSubColor (Boundary.pair c₁ c₂))) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> cases c₁ <;> cases c₂ <;> rfl

private theorem emptyBFib_map_eq :
    Boundary.map (mapFiberObj forgetBudgetColorMap.sub Boundary.empty)
      (Boundary.empty : Boundary.{0, 0} (FiberObj budgetSubColor Boundary.empty)) =
    (Boundary.empty : Boundary.{0, 0} (FiberObj ownModelSubColor Boundary.empty)) :=
  Sigma.ext rfl (heq_of_eq (funext fun i => PEmpty.elim i))

/-- Non-vacuous color-preserving functor projecting `budgetOwnCat` onto `Ownership.ModelFunctor.ownModelCat`:
    formally certifies that budgeted resource governance refines `Ownership` without reinvention. -/
def forgetBudgetFunctor (env : ModelIslandEnv) :
    ColorFunctor forgetBudgetColorMap (budgetOwnCat env) (ownModelCat env) :=
  .color (fun c => forgetObjCatFunctor (env := env) c) _root_.id fun
    | ⟨.constDat, .unit⟩ =>
      .lifted _ _ OwnBaseOp.constDat.edge (.mk _root_.id fun _ =>
        .baseOfEq _ _ (Prod.ext emptyBFib_map_eq rfl))
    | ⟨.mapDat, .unit⟩ =>
      .lifted _ _ OwnBaseOp.mapDat.edge (.mk _root_.id fun _ => .baseOfEq _ _ rfl)
    | ⟨.zipDat, .unit⟩ =>
      .lifted _ _ OwnBaseOp.zipDat.edge (.mk _root_.id fun ⟨t₁, t₂, _, _, x, y⟩ =>
        .baseOfEq _ _ (Prod.ext (pairBFib_map_eq .dat .dat ⟨t₁, x⟩ ⟨t₂, y⟩) rfl))
    | ⟨.forkDat, .unit⟩ =>
      .lifted _ _ OwnBaseOp.forkDat.edge (.mk _root_.id fun v =>
        .baseOfEq _ _ (Prod.ext rfl (pairBFib_map_eq .dat .dat v v)))
    | ⟨.dropDat, .unit⟩ =>
      .lifted _ _ OwnBaseOp.dropDat.edge (.mk _root_.id fun _ =>
        .baseOfEq _ _ (Prod.ext rfl emptyBFib_map_eq))
    | ⟨.readRes, .unit⟩ =>
      .lifted _ _ OwnBaseOp.readRes.edge (.mk (fun ⟨_, t, v⟩ => ⟨t, v⟩) fun ⟨b, t, v⟩ =>
        .baseOfEq _ _ (Prod.ext rfl (pairBFib_map_eq .res .dat (b, ⟨.file t, v⟩) ⟨t, v⟩)))
    | ⟨.allocLeaf, .unit⟩ =>
      .lifted _ _ OwnBaseOp.allocLeaf.edge
        (.mk (fun ⟨_, Γ, n, t, dm, v⟩ => ⟨Γ, n, t, dm, v⟩) fun ⟨b, Γ, _, t, dm, v⟩ =>
          .baseOfEq _ _ (Prod.ext (pairBFib_map_eq .res .dat (b, ⟨.dir Γ, dm⟩) ⟨t, v⟩) rfl))
    | ⟨.freeLeaf, .unit⟩ =>
      .lifted _ _ OwnBaseOp.freeLeaf.edge
        (.mk (fun ⟨_, n, s, Γ, v, dm⟩ => ⟨n, s, Γ, v, dm⟩) fun _ => .baseOfEq _ _ rfl)
    | ⟨.splitRes, .unit⟩ =>
      .lifted _ _ OwnBaseOp.splitRes.edge
        (.mk (fun ⟨_, Γ, Γ₁, Γ₂, sp, dm⟩ => ⟨Γ, Γ₁, Γ₂, sp, dm⟩) fun _ =>
          .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))))
    | ⟨.joinRes, .unit⟩ =>
      .lifted _ _ OwnBaseOp.joinRes.edge
        (.mk (fun ⟨_, _, Δ₁, Δ₂, l, r⟩ => ⟨Δ₁, Δ₂, l, r⟩) fun ⟨b₁, b₂, Δ₁, Δ₂, l, r⟩ =>
          .baseOfEq _ _ (Prod.ext (pairBFib_map_eq .res .res (b₁, ⟨.dir Δ₁, l⟩) (b₂, ⟨.dir Δ₂, r⟩)) rfl))
    | ⟨.spawnWorker, .unit⟩ =>
      .lifted _ _ OwnBaseOp.spawnWorker.edge
        (.mk (fun ⟨_, id, Γ, ret, endF, dm⟩ => ⟨id, Γ, ret, endF, dm⟩) fun _ => .baseOfEq _ _ rfl)
    | ⟨.awaitWorker, .unit⟩ =>
      .lifted _ _ OwnBaseOp.awaitWorker.edge
        (.mk (fun ⟨_, ret, endF, w⟩ => ⟨ret, endF, w⟩) fun _ =>
          .baseOfEq _ _ (Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))))
    | ⟨.abortWorker, .unit⟩ =>
      .lifted _ _ OwnBaseOp.abortWorker.edge
        (.mk (fun ⟨_, ret, endF, w⟩ => ⟨ret, endF, w⟩) fun _ => .baseOfEq _ _ rfl)
    | ⟨.mountServer, .unit⟩ =>
      .lifted _ _ OwnBaseOp.mountServer.edge
        (.mk (fun ⟨_, id, s, sig, st⟩ => ⟨id, s, sig, st⟩) fun ⟨b, id, s, sig, st⟩ =>
          let srv := (env.mkLocalSrv id s sig).unfold st
          .baseOfEq _ _ (Prod.ext rfl (pairBFib_map_eq .ctrl .sharedSrv (b, .loopSrv s sig srv) (.custom sig srv.toSharedServer))))
    | ⟨.serverStep, .unit⟩ =>
      .lifted _ _ OwnBaseOp.serverStep.edge
        (.mk (fun ⟨_, s, sig, srv, q⟩ => ⟨s, sig, srv, q⟩) fun _ =>
          .baseOfEq _ _ (Prod.ext
            (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
            (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))))
    | ⟨.unmountServer, .unit⟩ =>
      .lifted _ _ OwnBaseOp.unmountServer.edge
        (.mk (fun ⟨_, s, sig, srv⟩ => ⟨s, sig, srv⟩) fun _ => .baseOfEq _ _ rfl)
    | ⟨.callShared, .unit⟩ =>
      .lifted _ _ OwnBaseOp.callShared.edge
        (.mk _root_.id fun _ =>
          .baseOfEq _ _ (Prod.ext
            (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))
            (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)))))
    | ⟨.forkShared, .unit⟩ =>
      .lifted _ _ OwnBaseOp.forkShared.edge
        (.mk _root_.id fun srv => .baseOfEq _ _ (Prod.ext rfl (pairBFib_map_eq .sharedSrv .sharedSrv srv srv)))
    | ⟨.dropShared, .unit⟩ =>
      .lifted _ _ OwnBaseOp.dropShared.edge
        (.mk _root_.id fun _ => .baseOfEq _ _ (Prod.ext rfl emptyBFib_map_eq))

/-- Direct reuse of `Ownership.Spec.lazy_alwaysOn_equiv`: any Admin `LoopServer` runs with
    identical observable behavior whether configured as `alwaysOn` or `lazySocket`. -/
theorem admin_lazy_alwaysOn_equiv (c : AdminLoopServerCoalg) (sleepAfter : Bool)
    (slot : LazySlot adminLoopResSt) :
    (c.toLazyCoalg sleepAfter).unfold slot = c.toServerCoalg.unfold slot.diskView :=
  lazy_alwaysOn_equiv c sleepAfter slot

/- ## 2. Quantitative Budget Conservation & Dialectica `: False` Refutation Gates -/

theorem BudgetVec.leB_iff (a b : BudgetVec) : a.leB b = true ↔ a.le b := by
  dsimp only [BudgetVec.leB, BudgetVec.le]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem BudgetVec.le_refl (a : BudgetVec) : a.le a :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem BudgetVec.add_le_add {a₁ a₂ b₁ b₂ : BudgetVec}
    (h₁ : a₁.le b₁) (h₂ : a₂.le b₂) : (a₁.add a₂).le (b₁.add b₂) :=
  ⟨Nat.add_le_add h₁.1 h₂.1, Nat.add_le_add h₁.2.1 h₂.2.1,
   Nat.add_le_add h₁.2.2.1 h₂.2.2.1, Nat.add_le_add h₁.2.2.2 h₂.2.2.2⟩

theorem BudgetVec.zero_le (a : BudgetVec) : BudgetVec.zero.le a :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem BudgetVec.add_assoc (a b c : BudgetVec) :
    (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c
  dsimp only [BudgetVec.add]
  congr 1 <;> exact Nat.add_assoc _ _ _

/-- Every admitted linear budget split strictly conserves total resources (`child = want ∧ child + rem = parent`). -/
theorem admitSplit_conserves {parent want child rem : BudgetVec}
    (h : parent.admitSplit want = some (child, rem)) :
    child = want ∧ child.add rem = parent ∧ child.le parent ∧ rem.le parent := by
  dsimp only [BudgetVec.admitSplit] at h
  cases hLeB : want.leB parent with
  | false => rw [hLeB] at h; cases h
  | true =>
    rw [hLeB] at h
    simp only [↓reduceIte] at h
    injection h with hPair
    have hChild : want = child := congrArg Prod.fst hPair
    have hRem : {
      memBytes      := parent.memBytes - want.memBytes
      cpuUsPer100ms := parent.cpuUsPer100ms - want.cpuUsPer100ms
      pids          := parent.pids - want.pids
      diskBytes     := parent.diskBytes - want.diskBytes : BudgetVec
    } = rem := congrArg Prod.snd hPair
    subst hChild; subst hRem
    have hLe := (BudgetVec.leB_iff want parent).mp hLeB
    refine ⟨rfl, ?_, hLe, ⟨Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _⟩⟩
    cases parent; cases want
    dsimp only [BudgetVec.add, BudgetVec.le] at hLe ⊢
    congr 1 <;> omega

/-- Refutation gate: over-allocating beyond `parent` is formally rejected (`: False`), so no
    over-budget `.splitRes` arrow can exist inside `budgetOwnCat`. -/
theorem gate_overbudget_split_impossible {parent want : BudgetVec}
    (hOver : ¬ want.le parent) {res : BudgetVec × BudgetVec}
    (hOk : parent.admitSplit want = some res) : False := by
  rcases res with ⟨c, r⟩
  have ⟨hEq, _, hLe, _⟩ := admitSplit_conserves hOk
  rw [hEq] at hLe
  exact hOver hLe

theorem admitAllocList_conserves (parent : BudgetVec) (wants : List BudgetVec)
    {allocs : List BudgetVec} {rem : BudgetVec}
    (h : parent.admitAllocList wants = some (allocs, rem)) :
    (BudgetVec.sum allocs).add rem = parent ∧ (BudgetVec.sum allocs).le parent := by
  induction wants generalizing parent allocs rem with
  | nil =>
    dsimp only [BudgetVec.admitAllocList] at h
    injection h with hPair
    have hA : [] = allocs := congrArg Prod.fst hPair
    have hR : parent = rem := congrArg Prod.snd hPair
    subst hA; subst hR
    cases parent
    exact ⟨by simp [BudgetVec.sum, BudgetVec.zero, BudgetVec.add], BudgetVec.zero_le _⟩
  | cons w ws ih =>
    dsimp only [BudgetVec.admitAllocList] at h
    cases hSp : parent.admitSplit w with
    | none => rw [hSp] at h; cases h
    | some p1 =>
      rcases p1 with ⟨a, r1⟩
      rw [hSp] at h
      dsimp only at h
      cases hRec : r1.admitAllocList ws with
      | none => rw [hRec] at h; cases h
      | some p2 =>
        rcases p2 with ⟨as, r2⟩
        rw [hRec] at h
        dsimp only at h
        injection h with hPair
        have hA : a :: as = allocs := congrArg Prod.fst hPair
        have hR : r2 = rem := congrArg Prod.snd hPair
        subst hA; subst hR
        have ⟨_, hSpEq, _, _⟩ := admitSplit_conserves hSp
        have ⟨hRecEq, _⟩ := ih r1 hRec
        have hTotal : (a.add (BudgetVec.sum as)).add r2 = parent := by
          rw [BudgetVec.add_assoc, hRecEq, hSpEq]
        refine ⟨hTotal, ?_⟩
        rw [← hTotal]
        exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/- ## 3. Pluggable `EvictStrategy`, `GenerationLedger` & Anti-Cyclic Recovery Gates -/

theorem applyEvictStrategy_preserves_closed {α : Type} (strat : EvictStrategy α)
    (s s' : CaStore α) (k : ContentKey)
    (hClosed : s.Closed)
    (hEv : applyEvictStrategy strat s = some (k, s')) :
    s'.Closed := by
  dsimp only [applyEvictStrategy] at hEv
  cases hPick : strat s with
  | none => rw [hPick] at hEv; cases hEv
  | some cand =>
    rcases cand with ⟨vk, hNoRef, _⟩
    rw [hPick] at hEv
    dsimp only at hEv
    injection hEv with hPair
    have hK : vk = k := congrArg Prod.fst hPair
    have hS : { s with entries := eraseKey vk s.entries } = s' := congrArg Prod.snd hPair
    subst hK; subst hS
    exact eraseKey_preserves_closed_of_no_referrer s vk hClosed hNoRef

theorem trySwitch_failed_is_noop (g : GenerationLedger) (candHash : Bytes) :
    g.trySwitch candHash false = g := rfl

theorem trySwitch_preserves_lastKnownGood (g : GenerationLedger) (candHash : Bytes)
    (ok : Bool) :
    (g.trySwitch candHash ok).lastKnownGood = g.lastKnownGood := by
  cases ok <;> rfl

theorem rollback_always_restores_healthy (g : GenerationLedger)
    (hGood : g.lastKnownGood.2 = true) :
    g.rollback.active.2 = true :=
  hGood

/-- Refutation gate: no two governance layers can mutually depend on each other for recovery. -/
theorem gate_no_cyclic_recovery {d₁ d₂ : Nat}
    (h₁ : RecoveryEdge d₁ d₂) (h₂ : RecoveryEdge d₂ d₁) : False :=
  Nat.lt_irrefl d₁ (Nat.lt_trans h₁ h₂)

end LojitaSys.Admin.Proofs
