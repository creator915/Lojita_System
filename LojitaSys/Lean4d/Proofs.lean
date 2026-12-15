import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Base
import LojitaCtx.Oracle.Coalg
import LojitaCtx.Oracle.Spec
import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs
import LojitaKernel.Recipe
import LojitaKernel.DaemonTransport
import LojitaSys.Cache.Spec
import LojitaSys.Cache.RecipeCache
import LojitaSys.Cache.RecipeCacheProofs
import LojitaSys.Resource.ElementSpec
import LojitaSys.Lean4d.Spec

namespace LojitaSys.Lean4d.Proofs
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle
open LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe LojitaKernel.DaemonTransport
open LojitaSys.Cache.Spec LojitaSys.Cache.RecipeCache LojitaSys.Cache.RecipeCacheProofs
open LojitaSys.Resource.ElementSpec LojitaSys.Lean4d.Spec

/-
# `lojita-lean4d` 3-Level `BlownTree` Functor Algebra, 3-Order `StackCompat` Descent & NixOS Recipe Proofs

ZERO custom `structure` or `inductive` declarations in this entire module:
1. Unified 3-level `BlownTree` functor algebra (`blownColorMap`, `blownFunctorOfHom`,
   **non-vacuous reverse extractor** `blownHomOfFunctor`) and Mechanism-1 `.lift` derivations
   for all 4 genuine equivalent `lojita-lean4d` regimes;
2. Mechanism-2 `.descent` over the 3-order heterogeneous `lean4dAtlas`:
   - `lean4dStackCompat` + canonical unflattened `globalAtlasDerived` (`unglue_glue = rfl`),
   - **3-level extractor** `overlapEqOfStackCompat` (3 nested `unliftArrowMap`s),
   - **load-bearing descent** `switchingHomOfDescent` & `descendSwitchingOfCompat` constructing
     the global switching daemon functor directly from `d.patches` + `d.compat`,
   - `globalSwitching_unfold_eq_coord` & `globalSwitching_soundKernelLedger`;
3. Three Dialectica `: False` refutation gates (`gate_bad_patch_overlap_refuted` / `refuteGluePro`,
   `gate_evalFast_cannot_forge_seal_global`, `gate_no_stop_global`);
4. Cross-layer `TransportPlan` (`.keep` + `.liftCutoff` on `multiNixAtlas` with `RecipeHash.compatKey`
   Early Cutoff invariance), source-side `AtlasMorphism` specialization (`slimSubAtlasDerived`),
   and `SeqPro` cut-elimination (`vcompProf` + `realizes_vcomp`).
-/

/- ## 1. Unified 3-Level `BlownTree` Functor Algebra & Non-Vacuous Reverse Extractor -/

/-- 3-level `ColorMap` between `BlownTree O₁ F₁` and `BlownTree O₂ F₂`. -/
def blownColorMap {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) :
    ColorMap.{0, 0} (BlownTree O₁ F₁) (BlownTree O₂ F₂) :=
  .color _root_.id fun
    | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
    | .srv  => .color mO (fun o => .color (mF o) (fun x => .point x (mF o x)))
    | .req  => ColorMap.id (ColorTree.mono Lean4dOp _root_.id)
    | .resp => ColorMap.id (ColorTree.mono (Sigma Lean4dSig.Ret) _root_.id)

theorem blownColorMap_comp {O₁ O₂ O₃ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type} {F₃ : O₃ → Type}
    (mO₂ : O₂ → O₃) (mF₂ : (o : O₂) → F₂ o → F₃ (mO₂ o))
    (mO₁ : O₁ → O₂) (mF₁ : (o : O₁) → F₁ o → F₂ (mO₁ o)) :
    (blownColorMap mO₂ mF₂).comp (blownColorMap mO₁ mF₁) =
    blownColorMap (fun o => mO₂ (mO₁ o)) (fun o x => mF₂ (mO₁ o) (mF₁ o x)) := by
  change ColorMap.color _root_.id _ = ColorMap.color _root_.id _
  refine congrArg (ColorMap.color _root_.id) (funext fun p => ?_)
  cases p with
  | ctrl => rfl
  | srv  => rfl
  | req  => exact ColorMap.id_comp _
  | resp => exact ColorMap.id_comp _

private theorem blownColorMap_comp_coord {F : SealLedger → Type} (u : SealLedger → Lean4dServer) :
    (blownColorMap (O₁ := SealLedger) (O₂ := PUnit) (F₁ := fun _ => PUnit) (F₂ := fun _ => Lean4dServer)
      (fun _ => PUnit.unit) (fun L _ => u L)).comp
    (blownColorMap (O₁ := SealLedger) (O₂ := SealLedger) (F₁ := F) (F₂ := fun _ => PUnit)
      _root_.id (fun _ _ => PUnit.unit)) =
    blownColorMap (O₁ := SealLedger) (O₂ := PUnit) (F₁ := F) (F₂ := fun _ => Lean4dServer)
      (fun _ => PUnit.unit) (fun L _ => u L) :=
  blownColorMap_comp (F₁ := F) (F₂ := fun _ => PUnit) (F₃ := fun _ => Lean4dServer)
    (fun _ => PUnit.unit) (fun L _ => u L) _root_.id (fun _ _ => PUnit.unit)

private def liftedBaseOfEq {S₁ S₂ T₁ T₂ : Type}
    {inC₁ : S₁ → ColorTree.{0, 0}} {inC₂ : S₂ → ColorTree.{0, 0}}
    {outC₁ : T₁ → ColorTree.{0, 0}} {outC₂ : T₂ → ColorTree.{0, 0}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    (cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x)))
    (cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y)))
    {bIn₁ : Boundary.{0, 0} S₁} {bOut₁ : Boundary.{0, 0} T₁}
    {bIn₂ : Boundary.{0, 0} S₂} {bOut₂ : Boundary.{0, 0} T₂}
    (hIn : Boundary.map f bIn₁ = bIn₂) (hOut : Boundary.map g bOut₁ = bOut₂)
    {e₁In : Boundary.{0, 0} (FiberObj inC₁ bIn₁)} {e₁Out : Boundary.{0, 0} (FiberObj outC₁ bOut₁)}
    {e₂In : Boundary.{0, 0} (FiberObj inC₂ bIn₂)} {e₂Out : Boundary.{0, 0} (FiberObj outC₂ bOut₂)}
    (hEIn : HEq (Boundary.map (mapFiberObj cmIn bIn₁) e₁In) e₂In)
    (hEOut : HEq (Boundary.map (mapFiberObj cmOut bOut₁) e₁Out) e₂Out) :
    PolyArrowMap cmIn cmOut
      (.lifted (bIn₁, bOut₁) (.mk PUnit fun _ => .base (e₁In, e₁Out)))
      (.lifted (bIn₂, bOut₂) (.mk PUnit fun _ => .base (e₂In, e₂Out))) := by
  cases hIn; cases hOut
  exact .lifted cmIn cmOut (bIn₁, bOut₁)
    (.mk _root_.id fun _ => .baseOfEq _ _ (Prod.ext (eq_of_heq hEIn) (eq_of_heq hEOut)))

private theorem boundary_heq {X₁ X₂ I : Type} (hX : X₁ = X₂)
    (f₁ : I → X₁) (f₂ : I → X₂) (h : ∀ i, HEq (f₁ i) (f₂ i)) :
    HEq (⟨I, f₁⟩ : Boundary.{0, 0} X₁) (⟨I, f₂⟩ : Boundary.{0, 0} X₂) := by
  cases hX
  exact heq_of_eq (Sigma.ext rfl (heq_of_eq (funext fun i => eq_of_heq (h i))))

private theorem fiberObj_mk_heq {X : Type} {c : X → ColorTree.{0, 0}} {I : Type}
    {s₁ s₂ : I → X} (hs : s₁ = s₂) (i : I)
    {v₁ : (c (s₁ i)).Obj} {v₂ : (c (s₂ i)).Obj} (hv : HEq v₁ v₂) :
    HEq (⟨i, v₁⟩ : FiberObj c ⟨I, s₁⟩) (⟨i, v₂⟩ : FiberObj c ⟨I, s₂⟩) := by
  cases hs; cases eq_of_heq hv; exact HEq.rfl

private theorem blownStepIn2_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) (q : Lean4dOp) :
    Boundary.map (mapFiberObj (blownColorMap mO mF).sub (Boundary.pair .srv .req)) (blownStepIn2 o q) =
    blownStepIn2 (mO o) q := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

private theorem blownStepOut2_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (r : Sigma Lean4dSig.Ret) (o' : O₁) :
    Boundary.map (mapFiberObj (blownColorMap mO mF).sub (Boundary.pair .resp .srv)) (blownStepOut2 r o') =
    blownStepOut2 r (mO o') := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

private theorem blownForkIn2_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) :
    Boundary.map (mapFiberObj (blownColorMap mO mF).sub (Boundary.unit .srv)) (blownForkIn2 o) =
    blownForkIn2 (mO o) :=
  Sigma.ext rfl (heq_of_eq (funext fun _ => rfl))

private theorem blownForkOut2_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) :
    Boundary.map (mapFiberObj (blownColorMap mO mF).sub (Boundary.pair .srv .srv)) (blownForkOut2 o) =
    blownForkOut2 (mO o) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

private theorem blownStepIn3_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) (q : Lean4dOp) (x : F₁ o) :
    HEq (Boundary.map (mapFiberObj (fiberColorMap (blownColorMap mO mF).sub (Boundary.pair .srv .req)) (blownStepIn2 o q))
          (blownStepIn3 (F := F₁) (q := q) x))
        (blownStepIn3 (F := F₂) (q := q) (mF o x)) := by
  have hB := blownStepIn2_map mO mF o q
  have hS : (Boundary.map (mapFiberObj (blownColorMap mO mF).sub (Boundary.pair .srv .req)) (blownStepIn2 o q)).2 =
            (blownStepIn2 (mO o) q).2 := eq_of_heq (Sigma.mk.inj hB).2
  refine boundary_heq (congrArg (FiberObj _) hB) _ _ fun i => ?_
  cases i with
  | up b => cases b with
    | false => exact fiberObj_mk_heq hS ⟨false⟩ HEq.rfl
    | true  => exact fiberObj_mk_heq hS ⟨true⟩ HEq.rfl

private theorem blownStepOut3_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (r : Sigma Lean4dSig.Ret) (o' : O₁) (x' : F₁ o') :
    HEq (Boundary.map (mapFiberObj (fiberColorMap (blownColorMap mO mF).sub (Boundary.pair .resp .srv)) (blownStepOut2 r o'))
          (blownStepOut3 (F := F₁) (r := r) x'))
        (blownStepOut3 (F := F₂) (r := r) (mF o' x')) := by
  have hB := blownStepOut2_map mO mF r o'
  have hS : (Boundary.map (mapFiberObj (blownColorMap mO mF).sub (Boundary.pair .resp .srv)) (blownStepOut2 r o')).2 =
            (blownStepOut2 r (mO o')).2 := eq_of_heq (Sigma.mk.inj hB).2
  refine boundary_heq (congrArg (FiberObj _) hB) _ _ fun i => ?_
  cases i with
  | up b => cases b with
    | false => exact fiberObj_mk_heq hS ⟨false⟩ HEq.rfl
    | true  => exact fiberObj_mk_heq hS ⟨true⟩ HEq.rfl

private theorem blownForkIn3_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) (x : F₁ o) :
    HEq (Boundary.map (mapFiberObj (fiberColorMap (blownColorMap mO mF).sub (Boundary.unit .srv)) (blownForkIn2 o))
          (blownForkIn3 (F := F₁) x))
        (blownForkIn3 (F := F₂) (mF o x)) := by
  have hB := blownForkIn2_map mO mF o
  have hS : (Boundary.map (mapFiberObj (blownColorMap mO mF).sub (Boundary.unit .srv)) (blownForkIn2 o)).2 =
            (blownForkIn2 (mO o)).2 := eq_of_heq (Sigma.mk.inj hB).2
  exact boundary_heq (congrArg (FiberObj _) hB) _ _ fun _ => fiberObj_mk_heq hS PUnit.unit HEq.rfl

private theorem blownForkOut3_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) (x : F₁ o) :
    HEq (Boundary.map (mapFiberObj (fiberColorMap (blownColorMap mO mF).sub (Boundary.pair .srv .srv)) (blownForkOut2 o))
          (blownForkOut3 (F := F₁) x))
        (blownForkOut3 (F := F₂) (mF o x)) := by
  have hB := blownForkOut2_map mO mF o
  have hS : (Boundary.map (mapFiberObj (blownColorMap mO mF).sub (Boundary.pair .srv .srv)) (blownForkOut2 o)).2 =
            (blownForkOut2 (mO o)).2 := eq_of_heq (Sigma.mk.inj hB).2
  refine boundary_heq (congrArg (FiberObj _) hB) _ _ fun i => ?_
  cases i with
  | up b => cases b with
    | false => exact fiberObj_mk_heq hS ⟨false⟩ HEq.rfl
    | true  => exact fiberObj_mk_heq hS ⟨true⟩ HEq.rfl

private theorem blownStepOut3_map_heq {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o))
    {r₁ r₂ : Sigma Lean4dSig.Ret} {o₁' : O₁} {o₂' : O₂} {x₁' : F₁ o₁'} {x₂' : F₂ o₂'}
    (hR : r₁ = r₂) (hO : mO o₁' = o₂') (hX : HEq (mF o₁' x₁') x₂') :
    HEq (Boundary.map (mapFiberObj (fiberColorMap (blownColorMap mO mF).sub (Boundary.pair .resp .srv)) (blownStepOut2 r₁ o₁'))
          (blownStepOut3 (F := F₁) (r := r₁) x₁'))
        (blownStepOut3 (F := F₂) (r := r₂) x₂') := by
  subst hR; subst hO; cases eq_of_heq hX
  exact blownStepOut3_map mO mF r₁ o₁' x₁'

private def blownStepProfMap {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    {c₁ : ServerCoalg Lean4dSig (Sigma F₁)} {c₂ : ServerCoalg Lean4dSig (Sigma F₂)}
    {mO : O₁ → O₂} {mF : (o : O₁) → F₁ o → F₂ (mO o)}
    (hHom : IsCoalgHom c₁ c₂ (fun s => ⟨mO s.1, mF s.1 s.2⟩)) :
    PolyProfunctorMap
      (fiberColorMap (blownColorMap mO mF).sub (Boundary.pair .srv .req))
      (fiberColorMap (blownColorMap mO mF).sub (Boundary.pair .resp .srv))
      ((blownCoalgLiftSpec c₁).arrowProf .step PUnit.unit)
      ((blownCoalgLiftSpec c₂).arrowProf .step PUnit.unit) :=
  .mk (fun ⟨⟨o, x⟩, q⟩ => (⟨mO o, mF o x⟩, q)) fun ⟨⟨o, x⟩, q⟩ =>
    liftedBaseOfEq _ _
      (blownStepIn2_map mO mF o q)
      (by
        have hEq := hHom ⟨o, x⟩ q
        have hR : (c₁.step ⟨o, x⟩ q).1 = (c₂.step ⟨mO o, mF o x⟩ q).1 := hEq.1.symm
        have hO : mO (c₁.step ⟨o, x⟩ q).2.1 = (c₂.step ⟨mO o, mF o x⟩ q).2.1 :=
          (congrArg Sigma.fst hEq.2).symm
        exact (blownStepOut2_map mO mF ⟨q, (c₁.step ⟨o, x⟩ q).1⟩ (c₁.step ⟨o, x⟩ q).2.1).trans
          (by rw [hR, hO]))
      (blownStepIn3_map mO mF o q x)
      (by
        have hEq := hHom ⟨o, x⟩ q
        have hR : (⟨q, (c₁.step ⟨o, x⟩ q).1⟩ : Sigma Lean4dSig.Ret) = ⟨q, (c₂.step ⟨mO o, mF o x⟩ q).1⟩ :=
          congrArg (Sigma.mk q) hEq.1.symm
        have hS : (⟨mO (c₁.step ⟨o, x⟩ q).2.1, mF (c₁.step ⟨o, x⟩ q).2.1 (c₁.step ⟨o, x⟩ q).2.2⟩ : Sigma F₂) =
            (c₂.step ⟨mO o, mF o x⟩ q).2 := hEq.2.symm
        have hO : mO (c₁.step ⟨o, x⟩ q).2.1 = (c₂.step ⟨mO o, mF o x⟩ q).2.1 :=
          congrArg Sigma.fst hS
        have hX : HEq (mF (c₁.step ⟨o, x⟩ q).2.1 (c₁.step ⟨o, x⟩ q).2.2) (c₂.step ⟨mO o, mF o x⟩ q).2.2 := by
          generalize (c₂.step ⟨mO o, mF o x⟩ q).2 = s₂ at hS
          cases s₂
          exact (Sigma.mk.inj hS).2
        exact blownStepOut3_map_heq mO mF hR hO hX)

private def blownForkProfMap {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (c₁ : ServerCoalg Lean4dSig (Sigma F₁)) (c₂ : ServerCoalg Lean4dSig (Sigma F₂))
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) :
    PolyProfunctorMap
      (fiberColorMap (blownColorMap mO mF).sub (Boundary.unit .srv))
      (fiberColorMap (blownColorMap mO mF).sub (Boundary.pair .srv .srv))
      ((blownCoalgLiftSpec c₁).arrowProf .forkSrv PUnit.unit)
      ((blownCoalgLiftSpec c₂).arrowProf .forkSrv PUnit.unit) :=
  .mk (fun ⟨o, x⟩ => ⟨mO o, mF o x⟩) fun ⟨o, x⟩ =>
    liftedBaseOfEq _ _
      (blownForkIn2_map mO mF o)
      (blownForkOut2_map mO mF o)
      (blownForkIn3_map mO mF o x)
      (blownForkOut3_map mO mF o x)

private theorem boundary_map_empty {X Y : Type} (f : X → Y) :
    Boundary.map f (Boundary.empty : Boundary.{0, 0} X) = Boundary.empty :=
  Sigma.ext rfl (heq_of_eq (funext fun e => PEmpty.elim e))

private def blownDropProfMap {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (c₁ : ServerCoalg Lean4dSig (Sigma F₁)) (c₂ : ServerCoalg Lean4dSig (Sigma F₂))
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) :
    PolyProfunctorMap
      (fiberColorMap (blownColorMap mO mF).sub (Boundary.unit .srv))
      (fiberColorMap (blownColorMap mO mF).sub Boundary.empty)
      ((blownCoalgLiftSpec c₁).arrowProf .dropSrv PUnit.unit)
      ((blownCoalgLiftSpec c₂).arrowProf .dropSrv PUnit.unit) :=
  .mk (fun ⟨o, x⟩ => ⟨mO o, mF o x⟩) fun ⟨o, x⟩ =>
    liftedBaseOfEq _ _
      (blownForkIn2_map mO mF o)
      (boundary_map_empty _)
      (blownForkIn3_map mO mF o x)
      (boundary_heq (congrArg (FiberObj _) (boundary_map_empty _)) _ _ fun e => PEmpty.elim e)

/-- **Forward 3-Level Constructor**: any `IsCoalgHom` between fibered coalgebras lifts to a strict
    3-level `ColorFunctor (blownColorMap mO mF) (blownCoalgCat c₁) (blownCoalgCat c₂)`. -/
def blownFunctorOfHom {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    {c₁ : ServerCoalg Lean4dSig (Sigma F₁)} {c₂ : ServerCoalg Lean4dSig (Sigma F₂)}
    {mO : O₁ → O₂} {mF : (o : O₁) → F₁ o → F₂ (mO o)}
    (hHom : IsCoalgHom c₁ c₂ (fun s => ⟨mO s.1, mF s.1 s.2⟩)) :
    ColorFunctor (blownColorMap mO mF) (blownCoalgCat c₁) (blownCoalgCat c₂) :=
  .color
    (fun
      | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
      | .srv  => .color (fun o => .color (fun x => .point x (mF o x)) PEmpty.elim (fun a => PEmpty.elim a))
                   PEmpty.elim (fun a => PEmpty.elim a)
      | .req  => ColorFunctor.id (ColoredPolycategory.ofType Lean4dOp PEmpty PEmpty.elim)
      | .resp => ColorFunctor.id (ColoredPolycategory.ofType (Sigma Lean4dSig.Ret) PEmpty PEmpty.elim))
    _root_.id
    (fun
      | ⟨.step, .unit⟩    => .lifted (blownColorMap mO mF).sub (blownColorMap mO mF).sub ServiceOp.step.edge (blownStepProfMap hHom)
      | ⟨.forkSrv, .unit⟩ => .lifted (blownColorMap mO mF).sub (blownColorMap mO mF).sub ServiceOp.forkSrv.edge (blownForkProfMap c₁ c₂ mO mF)
      | ⟨.dropSrv, .unit⟩ => .lifted (blownColorMap mO mF).sub (blownColorMap mO mF).sub ServiceOp.dropSrv.edge (blownDropProfMap c₁ c₂ mO mF))

private theorem step_edge_unique_lean4d {op : ServiceOp}
    (h : Hyperedge.map _root_.id _root_.id ServiceOp.step.edge = op.edge) :
    op = .step := by
  cases op with
  | step => rfl
  | forkSrv =>
      have hTy : ULift.{0} Bool = PUnit.{1} := congrArg (fun e => e.1.1) h
      have hSub : Subsingleton (ULift.{0} Bool) := hTy ▸ inferInstanceAs (Subsingleton PUnit.{1})
      exact absurd (congrArg ULift.down (hSub.elim ⟨false⟩ ⟨true⟩)) (by decide)
  | dropSrv =>
      have hTy : ULift.{0} Bool = PUnit.{1} := congrArg (fun e => e.1.1) h
      have hSub : Subsingleton (ULift.{0} Bool) := hTy ▸ inferInstanceAs (Subsingleton PUnit.{1})
      exact absurd (congrArg ULift.down (hSub.elim ⟨false⟩ ⟨true⟩)) (by decide)

private theorem extractColorArrMap {c₁ c₂ : ColorTree.{0, 0}} {cm : ColorMap c₁ c₂}
    {E₁ : ColoredPolycategory c₁} {E₂ : ColoredPolycategory c₂}
    (F : ColorFunctor cm E₁ E₂)
    {O₁ O₂ : Type} {sub₁ : O₁ → ColorTree.{0, 0}} {sub₂ : O₂ → ColorTree.{0, 0}}
    {mapO : O₁ → O₂} {subMap : (o : O₁) → ColorMap (sub₁ o) (sub₂ (mapO o))}
    {fib₁ : (o : O₁) → ColoredPolycategory (sub₁ o)} {fib₂ : (o : O₂) → ColoredPolycategory (sub₂ o)}
    {A₁ A₂ : Type} {arr₁ : A₁ → PolyArrow sub₁ sub₁} {arr₂ : A₂ → PolyArrow sub₂ sub₂}
    (hc₁ : c₁ = .color O₁ sub₁) (hc₂ : c₂ = .color O₂ sub₂)
    (hcm : HEq cm (ColorMap.color mapO subMap))
    (hE₁ : HEq E₁ (ColoredPolycategory.color fib₁ A₁ arr₁))
    (hE₂ : HEq E₂ (ColoredPolycategory.color fib₂ A₂ arr₂)) :
    ∃ mapA : A₁ → A₂, ∀ a : A₁, Nonempty (PolyArrowMap subMap subMap (arr₁ a) (arr₂ (mapA a))) := by
  cases F with
  | point _ _ => exact Bool.noConfusion (congrArg ColorTree.isColor hc₁)
  | color _ mapA arrM =>
      let ⟨hO₁, hSub₁⟩ := ColorTree.color_inj hc₁
      let ⟨hO₂, hSub₂⟩ := ColorTree.color_inj hc₂
      cases hO₁; cases eq_of_heq hSub₁
      cases hO₂; cases eq_of_heq hSub₂
      cases eq_of_heq hcm; cases eq_of_heq hE₁; cases eq_of_heq hE₂
      exact ⟨mapA, fun a => ⟨arrM a⟩⟩

private theorem unliftBaseEdgeAux
    {S₁ S₂ T₁ T₂ : Type}
    {inC₁ : S₁ → ColorTree.{0, 0}} {inC₂ : S₂ → ColorTree.{0, 0}}
    {outC₁ : T₁ → ColorTree.{0, 0}} {outC₂ : T₂ → ColorTree.{0, 0}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))}
    {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
    {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂}
    (am : PolyArrowMap cmIn cmOut a₁ a₂)
    {e₁ : Hyperedge.{0, 0, 0} S₁ T₁} {e₂ : Hyperedge.{0, 0, 0} S₂ T₂}
    {be₁ : Hyperedge.{0, 0, 0} (FiberObj inC₁ e₁.1) (FiberObj outC₁ e₁.2)}
    {be₂ : Hyperedge.{0, 0, 0} (FiberObj inC₂ e₂.1) (FiberObj outC₂ e₂.2)}
    (h₁ : a₁ = .lifted e₁ (.mk PUnit fun _ => .base be₁))
    (h₂ : a₂ = .lifted e₂ (.mk PUnit fun _ => .base be₂)) :
    ∃ (hIn : Boundary.map f e₁.1 = e₂.1) (hOut : Boundary.map g e₁.2 = e₂.2),
      HEq (Boundary.map (mapFiberObj cmIn e₁.1) be₁.1) be₂.1 ∧
      HEq (Boundary.map (mapFiberObj cmOut e₁.2) be₁.2) be₂.2 := by
  cases am with
  | base _ _ _ => exact Bool.noConfusion (congrArg PolyArrow.isLifted h₁)
  | lifted _ _ e' pm =>
      obtain ⟨hE₁, hP₁⟩ := PolyArrow.lifted_inj h₁
      obtain ⟨hE₂, hP₂⟩ := PolyArrow.lifted_inj h₂
      cases hE₁; cases hE₂
      cases eq_of_heq hP₁; cases eq_of_heq hP₂
      cases pm with
      | mk _ hetM =>
          have hBE := PolyArrowMap.edge_eq (hetM PUnit.unit)
          exact ⟨rfl, rfl, heq_of_eq (congrArg Prod.fst hBE), heq_of_eq (congrArg Prod.snd hBE)⟩

private theorem fiberObj_val_heq {X : Type} {c : X → ColorTree.{0, 0}} {I : Type}
    {s₁ s₂ : I → X} {f₁ : I → FiberObj c ⟨I, s₁⟩} {f₂ : I → FiberObj c ⟨I, s₂⟩}
    (hs : s₁ = s₂)
    (hB : HEq (⟨I, f₁⟩ : Boundary.{0, 0} (FiberObj c ⟨I, s₁⟩))
              (⟨I, f₂⟩ : Boundary.{0, 0} (FiberObj c ⟨I, s₂⟩)))
    (i : I) :
    HEq (f₁ i).2 (f₂ i).2 := by
  cases hs
  have hEq : f₁ = f₂ := eq_of_heq (Sigma.mk.inj (eq_of_heq hB)).2
  cases hEq
  exact HEq.rfl

/-- **Non-Vacuous Reverse 3-Level Extractor**: ANY `ColorFunctor (blownColorMap mO mF)` between
    3-level `blownCoalgCat` polycategories forces the EXACT coalgebra homomorphism equation
    `IsCoalgHom c₁ c₂ (fun s => ⟨mO s.1, mF s.1 s.2⟩)` across BOTH outer `O` and inner `F o`! -/
theorem blownHomOfFunctor {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    {c₁ : ServerCoalg Lean4dSig (Sigma F₁)} {c₂ : ServerCoalg Lean4dSig (Sigma F₂)}
    {mO : O₁ → O₂} {mF : (o : O₁) → F₁ o → F₂ (mO o)}
    (F : ColorFunctor (blownColorMap mO mF) (blownCoalgCat c₁) (blownCoalgCat c₂)) :
    IsCoalgHom c₁ c₂ (fun s => ⟨mO s.1, mF s.1 s.2⟩) := by
  rcases extractColorArrMap F rfl rfl HEq.rfl HEq.rfl HEq.rfl with ⟨mapA, hArrM⟩
  rcases hArrM ⟨.step, PUnit.unit⟩ with ⟨hStepA⟩
  have hOp : (mapA ⟨.step, PUnit.unit⟩).1 = .step :=
    step_edge_unique_lean4d (PolyArrowMap.edge_eq hStepA)
  rcases hMapEq : mapA ⟨.step, PUnit.unit⟩ with ⟨op, u⟩
  rw [hMapEq] at hOp hStepA
  dsimp only at hOp
  subst hOp
  cases u
  have pm1 := unliftArrowMap hStepA rfl rfl
  cases pm1 with
  | mk mapK1 hetM1 =>
      intro ⟨o, x⟩ q
      rcases hK1 : mapK1 (⟨o, x⟩, q) with ⟨⟨o₂, x₂⟩, q₂⟩
      have am2 := hetM1 (⟨o, x⟩, q)
      rw [hK1] at am2
      rcases unliftBaseEdgeAux am2 rfl rfl with ⟨hIn2, hOut2, hIn3, hOut3⟩
      have hsIn2 := eq_of_heq (Sigma.mk.inj hIn2).2
      have ho₂ : mO o = o₂ := eq_of_heq (Sigma.mk.inj (congrFun hsIn2 ⟨false⟩)).2
      have hq₂ : q = q₂ := eq_of_heq (Sigma.mk.inj (congrFun hsIn2 ⟨true⟩)).2
      subst ho₂
      subst hq₂
      have hx₂ : mF o x = x₂ := eq_of_heq (fiberObj_val_heq hsIn2 hIn3 ⟨false⟩)
      subst hx₂
      have hsOut2 := eq_of_heq (Sigma.mk.inj hOut2).2
      have hResp : (⟨q, (c₁.step ⟨o, x⟩ q).1⟩ : Sigma Lean4dSig.Ret) = ⟨q, (c₂.step ⟨mO o, mF o x⟩ q).1⟩ :=
        eq_of_heq (Sigma.mk.inj (congrFun hsOut2 ⟨false⟩)).2
      have hr : (c₁.step ⟨o, x⟩ q).1 = (c₂.step ⟨mO o, mF o x⟩ q).1 :=
        eq_of_heq (Sigma.mk.inj hResp).2
      have ho' : mO (c₁.step ⟨o, x⟩ q).2.1 = (c₂.step ⟨mO o, mF o x⟩ q).2.1 :=
        eq_of_heq (Sigma.mk.inj (congrFun hsOut2 ⟨true⟩)).2
      have hx' : HEq (mF (c₁.step ⟨o, x⟩ q).2.1 (c₁.step ⟨o, x⟩ q).2.2) (c₂.step ⟨mO o, mF o x⟩ q).2.2 :=
        fiberObj_val_heq hsOut2 hOut3 ⟨true⟩
      exact ⟨hr.symm, Sigma.ext ho'.symm hx'.symm⟩

/-- Terminal coalgebra unfolding of `coordBaseCoalg oracle` at ledger `L`. -/
def coordUnfold (oracle : PureCompilerOracle) (L : SealLedger) : Lean4dServer :=
  (coordBaseCoalg oracle).unfold ⟨L, PUnit.unit⟩

theorem coordBase_to_blownSpec_isHom (oracle : PureCompilerOracle) :
    IsCoalgHom (coordBaseCoalg oracle) blownSpecCoalg (fun s => ⟨PUnit.unit, coordUnfold oracle s.1⟩) := by
  intro ⟨L, ⟨⟩⟩ q
  have hU := (coordBaseCoalg oracle).unfold_isHom ⟨L, PUnit.unit⟩ q
  dsimp only [blownSpecCoalg, coordUnfold, Server.coalg] at hU ⊢
  rcases hStep : (coordBaseCoalg oracle).step ⟨L, PUnit.unit⟩ q with ⟨rep, ⟨L', ⟨⟩⟩⟩
  rw [hStep] at hU
  dsimp only at hU
  exact ⟨hU.1, Sigma.ext rfl (heq_of_eq hU.2)⟩

theorem blownSpecHom_unfold_eq {O : Type} {F : O → Type}
    {c : ServerCoalg Lean4dSig (Sigma F)} {u : (o : O) → F o → Lean4dServer}
    (hHom : IsCoalgHom c blownSpecCoalg (fun s => ⟨PUnit.unit, u s.1 s.2⟩)) :
    (fun s => u s.1 s.2) = c.unfold :=
  c.unfold_unique (fun s => u s.1 s.2) fun s q => by
    have h := hHom s q
    exact ⟨h.1, eq_of_heq (Sigma.mk.inj h.2).2⟩

/-- Base blueprint `DerivedFunctor`: `coordBaseCat oracle → BlownSpecCat`. -/
def coordBaseFunctor (oracle : PureCompilerOracle) :
    BundledColorFunctor (coordBaseCat oracle) BlownSpecCat :=
  ⟨blownColorMap (fun _ => PUnit.unit) (fun L _ => coordUnfold oracle L),
   blownFunctorOfHom (coordBase_to_blownSpec_isHom oracle)⟩

def coordBaseDerived (oracle : PureCompilerOracle) :
    DerivedFunctor (coordBaseCat oracle) BlownSpecCat :=
  DerivedFunctor.ofAtom (coordBaseFunctor oracle)

/- ### 1.2 All 4 Concrete Regimes Homomorphic to `coordBaseCoalg` & Mechanism-1 `.lift` Recipes -/

theorem slimDirect_isCoalgHom (oracle : PureCompilerOracle) :
    IsCoalgHom (slimDirectCoalg oracle) (coordBaseCoalg oracle) (fun s => ⟨s.1, PUnit.unit⟩) := by
  intro ⟨L, pre⟩ q
  exact ⟨rfl, rfl⟩

theorem nixCached_isCoalgHom (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal)) :
    IsCoalgHom (nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1)
      (coordBaseCoalg oracle) (fun s => ⟨s.1, PUnit.unit⟩) := by
  intro ⟨L, ⟨l1, l2⟩⟩ q
  cases q with
  | checkModule deps mod =>
      have hS := nixL1L2EvalStep_sound hModKey modSlotOf modDepsOf l1 l2 (deps, mod)
      dsimp only [nixCachedCoalg, coordBaseCoalg, coordModelStep, oracleCheckMod] at hS ⊢
      rw [hS]
      cases oracle.checkMod deps mod with
      | ok ms   => exact ⟨rfl, rfl⟩
      | error e => exact ⟨rfl, rfl⟩
  | buildExe deps entry => exact ⟨rfl, rfl⟩
  | verifyExeSeal cand  => exact ⟨rfl, rfl⟩
  | evalFast deps mod decl => exact ⟨rfl, rfl⟩

theorem dynAmbient_isCoalgHom (oracle : PureCompilerOracle)
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool) :
    IsCoalgHom (dynAmbientCoalg oracle ambientOf bumpsExt)
      (coordBaseCoalg oracle) (fun s => ⟨s.1, PUnit.unit⟩) := by
  intro ⟨L, amb⟩ q
  exact ⟨rfl, rfl⟩

theorem isolatedPool_isCoalgHom {n : Nat} (oracle : PureCompilerOracle)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    IsCoalgHom (isolatedPoolCoalg oracle poolPolicy poolCap rssEstimate)
      (coordBaseCoalg oracle) (fun s => ⟨s.1, PUnit.unit⟩) := by
  intro ⟨L, ⟨workers, cursor, budgets⟩⟩ q
  have hP := forgetPool_isCoalgHom poolPolicy { ledger := L, workers := workers, rrCursor := cursor } q
  dsimp only [poolCoalg, coordModelCoalg, forgetPool] at hP
  dsimp only [isolatedPoolCoalg, coordBaseCoalg]
  exact ⟨hP.1, Sigma.ext (congrArg CoordModelState.ledger hP.2) HEq.rfl⟩

theorem forgetRegime_isCoalgHom {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) (i : Lean4dRegime) :
    IsCoalgHom
      (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1 ambientOf bumpsExt poolPolicy poolCap rssEstimate i)
      (coordBaseCoalg oracle) (fun s => ⟨s.1, PUnit.unit⟩) := by
  cases i with
  | slimDirect     => exact slimDirect_isCoalgHom oracle
  | nixCached      => exact nixCached_isCoalgHom oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
  | dynamicAmbient => exact dynAmbient_isCoalgHom oracle ambientOf bumpsExt
  | isolatedPool   => exact isolatedPool_isCoalgHom oracle poolPolicy poolCap rssEstimate

/-- Projection functor from regime `i` down to the base blueprint `coordBaseCat oracle`. -/
def projToCoordFunctor {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) (i : Lean4dRegime) :
    BundledColorFunctor
      (blownCoalgCat (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate i))
      (coordBaseCat oracle) :=
  ⟨blownColorMap _root_.id (fun _ _ => PUnit.unit),
   blownFunctorOfHom (forgetRegime_isCoalgHom oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
     ambientOf bumpsExt poolPolicy poolCap rssEstimate i)⟩

/-- Terminal coalgebra homomorphism of regime `i` directly into `blownSpecCoalg`. -/
theorem regime_to_blownSpec_isHom {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) (i : Lean4dRegime) :
    IsCoalgHom
      (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1 ambientOf bumpsExt poolPolicy poolCap rssEstimate i)
      blownSpecCoalg (fun s => ⟨PUnit.unit, coordUnfold oracle s.1⟩) := by
  intro s q
  have h1 := forgetRegime_isCoalgHom oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
    ambientOf bumpsExt poolPolicy poolCap rssEstimate i s q
  have h2 := coordBase_to_blownSpec_isHom oracle ⟨s.1, PUnit.unit⟩ q
  exact ⟨h2.1.trans h1.1, h2.2.trans (congrArg (fun p : (_ : SealLedger) × PUnit => (⟨PUnit.unit, coordUnfold oracle p.1⟩ : (_ : PUnit) × Lean4dServer)) h1.2)⟩

theorem regimeUnfold_eq_coord {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) (i : Lean4dRegime)
    (L : SealLedger) (x : regimeFib (n := n) oracle modKeyOf poolCap i L) :
    (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1 ambientOf bumpsExt poolPolicy poolCap rssEstimate i).unfold ⟨L, x⟩ =
    coordUnfold oracle L :=
  (congrFun (blownSpecHom_unfold_eq (u := fun L' _ => coordUnfold oracle L')
    (regime_to_blownSpec_isHom oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
      ambientOf bumpsExt poolPolicy poolCap rssEstimate i)) ⟨L, x⟩).symm

/-- **Mechanism 1 (`.lift`) Recipe for Each Patch**:
    each of the 4 concrete regimes is derived via `DerivedFunctor.ofLift` over `coordBaseDerived oracle`! -/
def patchFunctor {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) (i : Lean4dRegime) :
    BundledColorFunctor
      (blownCoalgCat (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate i))
      BlownSpecCat :=
  ⟨blownColorMap (fun _ => PUnit.unit) (fun L _ => coordUnfold oracle L),
   blownFunctorOfHom (regime_to_blownSpec_isHom oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
     ambientOf bumpsExt poolPolicy poolCap rssEstimate i)⟩

def patchDerived {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) (i : Lean4dRegime) :
    DerivedFunctor
      (blownCoalgCat (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate i))
      BlownSpecCat :=
  let p₁ := projToCoordFunctor oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
              ambientOf bumpsExt poolPolicy poolCap rssEstimate i
  let upper := patchFunctor oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
              ambientOf bumpsExt poolPolicy poolCap rssEstimate i
  DerivedFunctor.ofLift p₁ (.id BlownSpecCat) (coordBaseDerived oracle) upper
    (functorSquareOfColorMapEq _ _ _ _ <|
      (ColorMap.id_comp _).trans (blownColorMap_comp_coord (coordUnfold oracle)).symm)

/- ## 2. Mechanism 2 (`.descent`): 3-Order `StackCompat` Gluing & Load-Bearing Descent -/

/-- Construct a 3-order `StackCompatOn` over `lean4dAtlas` from pointwise agreement across
    hidden fibers over the SAME outer `L : SealLedger`. -/
def mkLean4dStackCompat {F : Lean4dRegime → SealLedger → Type}
    (coalg : (i : Lean4dRegime) → ServerCoalg Lean4dSig (Sigma (F i)))
    (u : (i : Lean4dRegime) → (L : SealLedger) → F i L → Lean4dServer)
    (hAgree : ∀ i₁ i₂ (L : SealLedger) (x₁ : F i₁ L) (x₂ : F i₂ L), u i₁ L x₁ = u i₂ L x₂) :
    StackCompatOn (lean4dAtlas coalg) (companion (ColorMap.id BlownSpecTree))
      (fun i => blownColorMap (fun _ => PUnit.unit) (u i)) := by
  intro ⟨i₁, i₂⟩
  refine .lifted _ _ (Hyperedge.unary i₁ i₂)
    (.mk (fun _ => ServicePort.srv) fun _ =>
      .lifted _ _ _
        (.mk (fun _ => PUnit.unit) fun L =>
          .lifted _ _ _
            (.mk (fun p => u i₁ L p.1) fun ⟨x₁, x₂⟩ =>
              .baseOfEq _ _ ?_)))
  exact Prod.ext rfl
    (Sigma.ext rfl (heq_of_eq (funext fun _ => Sigma.ext rfl (heq_of_eq (hAgree i₁ i₂ L x₁ x₂).symm))))

/-- **3-Level `StackCompat` Extractor (Non-Vacuous Overlap Consistency)**:
    from ANY 3-order `StackCompatOn` over `lean4dAtlas`, 3 nested `unliftArrowMap`s + `PolyArrowMap.edge_eq`
    + `hyperedge_unary_inj` extract strict equality `u i₁ L x₁ = u i₂ L x₂`! -/
theorem overlapEqOfStackCompat {F : Lean4dRegime → SealLedger → Type}
    {coalg : (i : Lean4dRegime) → ServerCoalg Lean4dSig (Sigma (F i))}
    {u : (i : Lean4dRegime) → (L : SealLedger) → F i L → Lean4dServer}
    (compat : StackCompatOn (lean4dAtlas coalg) (companion (ColorMap.id BlownSpecTree))
      (fun i => blownColorMap (fun _ => PUnit.unit) (u i)))
    (i₁ i₂ : Lean4dRegime) (L : SealLedger) (x₁ : F i₁ L) (x₂ : F i₂ L) :
    u i₁ L x₁ = u i₂ L x₂ := by
  have pm1 := unliftArrowMap (compat (i₁, i₂)) rfl rfl
  cases pm1 with
  | mk mapK1 hetM1 =>
      have am1 := hetM1 PUnit.unit
      have hEdge1 := PolyArrowMap.edge_eq am1
      cases hPort : mapK1 PUnit.unit with
      | ctrl =>
          rw [hPort] at hEdge1
          have hL := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst hEdge1)).2) PUnit.unit
          exact ServicePort.noConfusion (eq_of_heq (Sigma.mk.inj hL).2)
      | req =>
          rw [hPort] at hEdge1
          have hL := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst hEdge1)).2) PUnit.unit
          exact ServicePort.noConfusion (eq_of_heq (Sigma.mk.inj hL).2)
      | resp =>
          rw [hPort] at hEdge1
          have hL := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst hEdge1)).2) PUnit.unit
          exact ServicePort.noConfusion (eq_of_heq (Sigma.mk.inj hL).2)
      | srv =>
          rw [hPort] at am1
          have pm2 := unliftArrowMap am1 rfl rfl
          cases pm2 with
          | mk mapK2 hetM2 =>
              have am2 := hetM2 L
              have hU : mapK2 L = PUnit.unit := rfl
              rw [hU] at am2
              have pm3 := unliftArrowMap am2 rfl rfl
              cases pm3 with
              | mk mapK3 hetM3 =>
                  have hEdge3 := PolyArrowMap.edge_eq (hetM3 (x₁, x₂))
                  have hL := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst hEdge3)).2) PUnit.unit
                  have hR := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd hEdge3)).2) PUnit.unit
                  have h1 : u i₁ L x₁ = mapK3 (x₁, x₂) := eq_of_heq (Sigma.mk.inj hL).2
                  have h2 : u i₂ L x₂ = mapK3 (x₁, x₂) := eq_of_heq (Sigma.mk.inj hR).2
                  exact h1.trans h2.symm

/-- **Load-Bearing Global Switching Homomorphism from Arbitrary `DescentDatum`**:
    BOTH `d.patches` (via `blownHomOfFunctor`) AND `d.compat` (via 3-level `overlapEqOfStackCompat`)
    are mathematically essential to prove `globalSwitchingCoalg` is homomorphic to `blownSpecCoalg`! -/
theorem switchingHomOfDescent {F : Lean4dRegime → SealLedger → Type}
    {coalg : (i : Lean4dRegime) → ServerCoalg Lean4dSig (Sigma (F i))}
    (switch : RegimeSwitch F)
    (u : (i : Lean4dRegime) → (L : SealLedger) → F i L → Lean4dServer)
    (d : DescentDatum (lean4dAtlas coalg) BlownSpecCat (companion (ColorMap.id BlownSpecTree)))
    (hCm : ∀ i, (d.patches i).colorMap = blownColorMap (fun _ => PUnit.unit) (u i)) :
    IsCoalgHom (globalSwitchingCoalg coalg switch) blownSpecCoalg
      (fun s => ⟨PUnit.unit, u s.2.1 s.1 s.2.2⟩) := by
  have hCompat : StackCompatOn (lean4dAtlas coalg) (companion (ColorMap.id BlownSpecTree))
      (fun i => blownColorMap (fun _ => PUnit.unit) (u i)) :=
    (funext hCm) ▸ d.compat
  have hAgree : ∀ i₁ i₂ L x₁ x₂, u i₁ L x₁ = u i₂ L x₂ :=
    overlapEqOfStackCompat hCompat
  have hPatchHom : ∀ i, IsCoalgHom (coalg i) blownSpecCoalg (fun s => ⟨PUnit.unit, u i s.1 s.2⟩) := by
    intro i
    have fI : ColorFunctor (blownColorMap (fun _ => PUnit.unit) (u i)) (blownCoalgCat (coalg i)) BlownSpecCat :=
      (hCm i) ▸ (d.patches i).functor
    exact blownHomOfFunctor fI
  intro ⟨L, ⟨i, x⟩⟩ q
  dsimp only [globalSwitchingCoalg]
  rcases hSw : switch L ⟨i, x⟩ q with ⟨j, y⟩
  rw [hAgree i j L x y]
  exact hPatchHom j ⟨L, y⟩ q

/-- **Load-Bearing Descent to Global Switching `lojita-lean4d`**:
    constructs `BundledColorFunctor (globalSwitchingCat coalg switch) BlownSpecCat` directly from
    `d.patches` + `d.compat` over `lean4dAtlas`! -/
def descendSwitchingOfCompat {F : Lean4dRegime → SealLedger → Type}
    {coalg : (i : Lean4dRegime) → ServerCoalg Lean4dSig (Sigma (F i))}
    (switch : RegimeSwitch F)
    (u : (i : Lean4dRegime) → (L : SealLedger) → F i L → Lean4dServer)
    (d : DescentDatum (lean4dAtlas coalg) BlownSpecCat (companion (ColorMap.id BlownSpecTree)))
    (hCm : ∀ i, (d.patches i).colorMap = blownColorMap (fun _ => PUnit.unit) (u i)) :
    BundledColorFunctor (globalSwitchingCat coalg switch) BlownSpecCat :=
  ⟨blownColorMap (fun _ => PUnit.unit) (fun L s => u s.1 L s.2),
   blownFunctorOfHom (switchingHomOfDescent switch u d hCm)⟩

/-- Canonical 3-order `StackCompat` & unflattened `.descent` recipe for our 4 concrete regimes. -/
def lean4dStackCompat {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    StackCompat
      (lean4dAtlas (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate))
      BlownSpecCat (companion (ColorMap.id BlownSpecTree))
      (fun i => (patchDerived oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate i).eval) :=
  mkLean4dStackCompat _ (fun _ L _ => coordUnfold oracle L) (fun _ _ _ _ _ => rfl)

/-- **Canonical Unflattened Mechanism-2 `.descent` Recipe**:
    4 Mechanism-1 `.lift` patches glued into the 4-layer unflattened `Atlas.toCat → codomainEnvelope BlownSpecCat`. -/
def globalAtlasDerived {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    DerivedFunctor
      (lean4dAtlas (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate)).toCat
      (codomainEnvelope BlownSpecCat (companion (ColorMap.id BlownSpecTree))) :=
  let A := lean4dAtlas (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
              ambientOf bumpsExt poolPolicy poolCap rssEstimate)
  DerivedFunctor.ofDescent A (companion (ColorMap.id BlownSpecTree))
    (DescentCover.unflattened A BlownSpecCat)
    (patchDerived oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
      ambientOf bumpsExt poolPolicy poolCap rssEstimate)
    (lean4dStackCompat oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
      ambientOf bumpsExt poolPolicy poolCap rssEstimate)

theorem globalAtlas_unglue_roundtrip {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    let A := lean4dAtlas (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
                ambientOf bumpsExt poolPolicy poolCap rssEstimate)
    unglueFunctor A BlownSpecCat (companion (ColorMap.id BlownSpecTree))
      (globalAtlasDerived oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate).eval =
    ⟨fun i => (patchDerived oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
       ambientOf bumpsExt poolPolicy poolCap rssEstimate i).eval,
     lean4dStackCompat oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
       ambientOf bumpsExt poolPolicy poolCap rssEstimate⟩ :=
  rfl

/-- Concrete global switching `lojita-lean4d` functor descended from `globalAtlasDerived`. -/
def globalSwitchingFunctor {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat)
    (switch : RegimeSwitch (regimeFib (n := n) oracle modKeyOf poolCap)) :
    BundledColorFunctor
      (globalSwitchingCat (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate) switch)
      BlownSpecCat :=
  descendSwitchingOfCompat switch (fun _ L _ => coordUnfold oracle L)
    (unglueFunctor _ BlownSpecCat (companion (ColorMap.id BlownSpecTree))
      (globalAtlasDerived oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate).eval)
    (fun _ => rfl)

/-- **Global Coinductive Equivalence**: for ANY runtime regime-switching policy `switch`,
    unfolding `globalSwitchingCoalg` equals `coordUnfold oracle L` across all finite/infinite histories. -/
theorem globalSwitching_unfold_eq_coord {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat)
    (switch : RegimeSwitch (regimeFib (n := n) oracle modKeyOf poolCap))
    (L : SealLedger) (s : GlobalFib (regimeFib (n := n) oracle modKeyOf poolCap) L) :
    (globalSwitchingCoalg (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
      ambientOf bumpsExt poolPolicy poolCap rssEstimate) switch).unfold ⟨L, s⟩ =
    coordUnfold oracle L :=
  (congrFun (blownSpecHom_unfold_eq (u := fun L' _ => coordUnfold oracle L')
    (switchingHomOfDescent switch (fun _ L' _ => coordUnfold oracle L')
      (unglueFunctor _ BlownSpecCat (companion (ColorMap.id BlownSpecTree))
        (globalAtlasDerived oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
          ambientOf bumpsExt poolPolicy poolCap rssEstimate).eval)
      (fun _ => rfl))) ⟨L, s⟩).symm

/-- **Global `SoundKernelLedger` Theorem**:
    `globalSwitchingCoalg` under ANY runtime switching strategy satisfies `SoundKernelLedger`,
    unlocking `ledgerHistorySound` `VirtualCell` and `unforged_exe_seal_across_history`! -/
theorem globalSwitching_soundKernelLedger {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat)
    (switch : RegimeSwitch (regimeFib (n := n) oracle modKeyOf poolCap)) :
    SoundKernelLedger
      (globalSwitchingCoalg (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate) switch)
      (fun s => s.1) (fun _ => True) := by
  intro ⟨L, s⟩ _
  have hStepEq : ∀ q,
      ((globalSwitchingCoalg (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate) switch).step ⟨L, s⟩ q).1 =
        (coordModelStep oracle { ledger := L } q).1 ∧
      ((globalSwitchingCoalg (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate) switch).step ⟨L, s⟩ q).2.1 =
        (coordModelStep oracle { ledger := L } q).2.ledger := by
    intro q
    dsimp only [globalSwitchingCoalg]
    rcases hSw : switch L s q with ⟨j, y⟩
    have hHom := forgetRegime_isCoalgHom oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
      ambientOf bumpsExt poolPolicy poolCap rssEstimate j ⟨L, y⟩ q
    exact ⟨hHom.1.symm, (congrArg Sigma.fst hHom.2).symm⟩
  refine ⟨fun q => ⟨trivial, ?_⟩, fun cand => ?_, fun q => ?_⟩
  · dsimp only
    rw [(hStepEq q).2]
    cases q with
    | checkModule deps mod =>
        dsimp only [coordModelStep]
        cases oracle.checkMod deps mod with
        | ok ms   => exact ⟨fun m hm => List.mem_cons_of_mem ms hm, fun _ he => he⟩
        | error _ => exact ⟨fun _ hm => hm, fun _ he => he⟩
    | buildExe deps entry =>
        dsimp only [coordModelStep]
        cases oracle.buildExe deps entry with
        | ok es   => exact ⟨fun _ hm => hm, fun e he => List.mem_cons_of_mem es he⟩
        | error _ => exact ⟨fun _ hm => hm, fun _ he => he⟩
    | verifyExeSeal _ => exact ⟨fun _ hm => hm, fun _ he => he⟩
    | evalFast _ _ _  => exact ⟨fun _ hm => hm, fun _ he => he⟩
  · exact (hStepEq (.verifyExeSeal cand)).1
  · have ⟨hRep, hLed⟩ := hStepEq q
    cases q with
    | checkModule deps mod =>
        dsimp only [MintOriginPost]
        rw [hLed]
        dsimp only [coordModelStep]
        cases oracle.checkMod deps mod <;> exact fun _ h => h
    | buildExe deps entry =>
        dsimp only [MintOriginPost]
        rw [hRep, hLed]
        dsimp only [coordModelStep]
        cases oracle.buildExe deps entry with
        | ok es =>
            exact ⟨List.mem_cons_self, fun e he => match List.mem_cons.mp he with
              | Or.inl hEq => Or.inr hEq
              | Or.inr hIn => Or.inl hIn⟩
        | error _ => exact fun _ h => h
    | verifyExeSeal _ =>
        dsimp only [MintOriginPost]; rw [hLed]; exact fun _ h => h
    | evalFast _ _ _ =>
        dsimp only [MintOriginPost]; rw [hLed]; exact fun _ h => h

/- ## 3. Three Dialectica `: False` Refutation Gates -/

/-- **Dialectica Gate 1 (3-Order `StackCompat` Refutation of Corrupted `.nixCached` Patch)**:
    ANY corrupted `.nixCached` coalgebra `badNix` whose response disagrees with `slimDirectCoalg`
    on even ONE poisoned cache state `(L, xSlim, xNix)` and ONE request `q` CANNOT satisfy
    3-order `StackCompat` on `lean4dAtlas` (`: False`)! -/
theorem gate_bad_patch_overlap_refuted {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat)
    (badNix : ServerCoalg Lean4dSig (Sigma (NixFib oracle modKeyOf)))
    (badU : (L : SealLedger) → NixFib oracle modKeyOf L → Lean4dServer)
    (badNixF : ColorFunctor (blownColorMap (fun _ => PUnit.unit) badU) (blownCoalgCat badNix) BlownSpecCat)
    (L : SealLedger) (xSlim : SlimFib L) (xNix : NixFib oracle modKeyOf L) (q : Lean4dOp)
    (hDisagree : (badNix.step ⟨L, xNix⟩ q).1 ≠ ((slimDirectCoalg oracle).step ⟨L, xSlim⟩ q).1) :
    let badCoalg : (i : Lean4dRegime) →
        ServerCoalg Lean4dSig (Sigma (regimeFib (n := n) oracle modKeyOf poolCap i)) := fun
      | .nixCached => badNix
      | i => regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
               ambientOf bumpsExt poolPolicy poolCap rssEstimate i
    let badPatches : (i : Lean4dRegime) →
        BundledColorFunctor ((lean4dAtlas badCoalg).patch i) BlownSpecCat := fun
      | .nixCached => ⟨blownColorMap (fun _ => PUnit.unit) badU, badNixF⟩
      | .slimDirect => patchFunctor oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
                         ambientOf bumpsExt poolPolicy poolCap rssEstimate .slimDirect
      | .dynamicAmbient => patchFunctor oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
                             ambientOf bumpsExt poolPolicy poolCap rssEstimate .dynamicAmbient
      | .isolatedPool => patchFunctor oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
                           ambientOf bumpsExt poolPolicy poolCap rssEstimate .isolatedPool
    StackCompat (lean4dAtlas badCoalg) BlownSpecCat (companion (ColorMap.id BlownSpecTree)) badPatches → False := by
  intro badCoalg badPatches hCompat
  let uFam : (i : Lean4dRegime) → (L' : SealLedger) →
      regimeFib (n := n) oracle modKeyOf poolCap i L' → Lean4dServer := fun
    | .nixCached      => badU
    | .slimDirect     => fun L' _ => coordUnfold oracle L'
    | .dynamicAmbient => fun L' _ => coordUnfold oracle L'
    | .isolatedPool   => fun L' _ => coordUnfold oracle L'
  have hCm : (fun i => (badPatches i).colorMap) = (fun i => blownColorMap (fun _ => PUnit.unit) (uFam i)) := by
    funext i; cases i <;> rfl
  have hCompat' : StackCompatOn (lean4dAtlas badCoalg) (companion (ColorMap.id BlownSpecTree))
      (fun i => blownColorMap (fun _ => PUnit.unit) (uFam i)) :=
    hCm ▸ hCompat
  have hSrvEq : coordUnfold oracle L = badU L xNix :=
    overlapEqOfStackCompat hCompat' .slimDirect .nixCached L xSlim xNix
  have hBadHom : IsCoalgHom badNix blownSpecCoalg (fun s => ⟨PUnit.unit, badU s.1 s.2⟩) :=
    blownHomOfFunctor badNixF
  have hSlimHom := regime_to_blownSpec_isHom oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
    ambientOf bumpsExt poolPolicy poolCap rssEstimate .slimDirect
  have hRBad  : ((badU L xNix).call q).1 = (badNix.step ⟨L, xNix⟩ q).1 := (hBadHom ⟨L, xNix⟩ q).1
  have hRSlim : ((coordUnfold oracle L).call q).1 = ((slimDirectCoalg oracle).step ⟨L, xSlim⟩ q).1 :=
    (hSlimHom ⟨L, xSlim⟩ q).1
  rw [hSrvEq] at hRSlim
  exact hDisagree (hRBad.symm.trans hRSlim)

/-- Sequent-calculus (`SeqPro`) Dialectica refutation `[glueTask] ⊢ [⊥]` via `refuteGluePro`. -/
def badPatchRefuteSeq {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat)
    (badNix : ServerCoalg Lean4dSig (Sigma (NixFib oracle modKeyOf)))
    (badU : (L : SealLedger) → NixFib oracle modKeyOf L → Lean4dServer)
    (badNixF : ColorFunctor (blownColorMap (fun _ => PUnit.unit) badU) (blownCoalgCat badNix) BlownSpecCat)
    (L : SealLedger) (xSlim : SlimFib L) (xNix : NixFib oracle modKeyOf L) (q : Lean4dOp)
    (hDisagree : (badNix.step ⟨L, xNix⟩ q).1 ≠ ((slimDirectCoalg oracle).step ⟨L, xSlim⟩ q).1) :
    SeqPro.{1} :=
  let badCoalg : (i : Lean4dRegime) →
      ServerCoalg Lean4dSig (Sigma (regimeFib (n := n) oracle modKeyOf poolCap i)) := fun
    | .nixCached => badNix
    | i => regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
             ambientOf bumpsExt poolPolicy poolCap rssEstimate i
  let A := lean4dAtlas badCoalg
  let cover := DescentCover.unflattened A BlownSpecCat
  let globalT := functorTask A.toCat (codomainEnvelope BlownSpecCat) (fun _ => True) (fun _ => True)
  let badPatches : (i : Lean4dRegime) → BundledColorFunctor (A.patch i) BlownSpecCat := fun
    | .nixCached => ⟨blownColorMap (fun _ => PUnit.unit) badU, badNixF⟩
    | .slimDirect => patchFunctor oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
                       ambientOf bumpsExt poolPolicy poolCap rssEstimate .slimDirect
    | .dynamicAmbient => patchFunctor oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
                           ambientOf bumpsExt poolPolicy poolCap rssEstimate .dynamicAmbient
    | .isolatedPool => patchFunctor oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
                         ambientOf bumpsExt poolPolicy poolCap rssEstimate .isolatedPool
  refuteGluePro cover globalT rfl badPatches
    (gate_bad_patch_overlap_refuted oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
      ambientOf bumpsExt poolPolicy poolCap rssEstimate badNix badU badNixF L xSlim xNix q hDisagree)

/-- **Dialectica Gate 2 (`evalFast` Cannot Forge `ExeSeal` Across ANY Switching Regime)**:
    even under arbitrary runtime regime switches, `.evalFast` never mints any `ExeSeal`. -/
theorem gate_evalFast_cannot_forge_seal_global {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat)
    (switch : RegimeSwitch (regimeFib (n := n) oracle modKeyOf poolCap))
    (L : SealLedger) (s : GlobalFib (regimeFib (n := n) oracle modKeyOf poolCap) L)
    (deps : List ModRef) (mod : ModRef) (decl : Bytes) (cand : ExeSeal)
    (hFresh : cand ∉ L.mintedExes)
    (hForged : cand ∈ ((globalSwitchingCoalg
      (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate) switch).step ⟨L, s⟩ (.evalFast deps mod decl)).2.1.mintedExes) :
    False := by
  have hSound := globalSwitching_soundKernelLedger oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
    ambientOf bumpsExt poolPolicy poolCap rssEstimate switch ⟨L, s⟩ trivial
  exact hFresh (hSound.2.2 (.evalFast deps mod decl) cand hForged)

/-- **Dialectica Gate 3 (Physical `NoCtrl` / Zero `stop` on Global Switching `lojita-lean4d`)**:
    directly inherited from `ServiceBase.lift_arrow_noCtrl`. -/
theorem gate_no_stop_global {F : Lean4dRegime → SealLedger → Type}
    (coalg : (i : Lean4dRegime) → ServerCoalg Lean4dSig (Sigma (F i)))
    (switch : RegimeSwitch F)
    (a : (globalSwitchingCat coalg switch).ArrowIdx) :
    (∀ i, ((globalSwitchingCat coalg switch).arrowEdge a).1.2 i ≠ ServicePort.ctrl) ∧
    (∀ j, ((globalSwitchingCat coalg switch).arrowEdge a).2.2 j ≠ ServicePort.ctrl) :=
  ServiceBase.lift_arrow_noCtrl (blownCoalgLiftSpec (globalSwitchingCoalg coalg switch)) a

/- ## 4. Cross-Layer `TransportPlan`, `AtlasMorphism`, NixOS Early Cutoff & `SeqPro` Cut-Elimination -/

/-- Lift `coordBaseCat oracle` into `BlownSpecTagged` (picking strategy tag `false`). -/
def coordToTaggedFunctor (oracle : PureCompilerOracle) :
    BundledColorFunctor (coordBaseCat oracle) BlownSpecTagged :=
  ⟨blownColorMap (fun _ => PUnit.unit) (fun L _ => coordUnfold oracle L),
   .color
    (fun
      | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
      | .srv  => .color (fun L => .color (fun x => .point x (coordUnfold oracle L)) PEmpty.elim (fun a => PEmpty.elim a))
                   PEmpty.elim (fun a => PEmpty.elim a)
      | .req  => ColorFunctor.id (ColoredPolycategory.ofType Lean4dOp PEmpty PEmpty.elim)
      | .resp => ColorFunctor.id (ColoredPolycategory.ofType (Sigma Lean4dSig.Ret) PEmpty PEmpty.elim))
    (fun
      | ⟨.step, .unit⟩    => ⟨.step, false⟩
      | ⟨.forkSrv, .unit⟩ => ⟨.forkSrv, .unit⟩
      | ⟨.dropSrv, .unit⟩ => ⟨.dropSrv, .unit⟩)
    (fun
      | ⟨.step, .unit⟩    => .lifted _ _ ServiceOp.step.edge
          (blownStepProfMap (F₁ := fun _ => PUnit) (F₂ := fun _ => Lean4dServer)
            (c₁ := coordBaseCoalg oracle) (c₂ := blownSpecCoalg)
            (mO := fun _ => PUnit.unit) (mF := fun L _ => coordUnfold oracle L)
            (coordBase_to_blownSpec_isHom oracle))
      | ⟨.forkSrv, .unit⟩ => .lifted _ _ ServiceOp.forkSrv.edge
          (blownForkProfMap (coordBaseCoalg oracle) blownSpecCoalg
            (fun _ => PUnit.unit) (fun L _ => coordUnfold oracle L))
      | ⟨.dropSrv, .unit⟩ => .lifted _ _ ServiceOp.dropSrv.edge
          (blownDropProfMap (coordBaseCoalg oracle) blownSpecCoalg
            (fun _ => PUnit.unit) (fun L _ => coordUnfold oracle L)))⟩

/-- Lift `multiNixCat` into `BlownSpecTagged` along ANY strategy tag permutation `tagMap : Bool → Bool`. -/
def multiNixPatchFunctor (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal))
    (tagMap : Bool → Bool) :
    BundledColorFunctor (multiNixCat oracle modKeyOf hModKey modSlotOf modDepsOf evicts) BlownSpecTagged :=
  ⟨blownColorMap (fun _ => PUnit.unit) (fun L _ => coordUnfold oracle L),
   .color
    (fun
      | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
      | .srv  => .color (fun L => .color (fun x => .point x (coordUnfold oracle L)) PEmpty.elim (fun a => PEmpty.elim a))
                   PEmpty.elim (fun a => PEmpty.elim a)
      | .req  => ColorFunctor.id (ColoredPolycategory.ofType Lean4dOp PEmpty PEmpty.elim)
      | .resp => ColorFunctor.id (ColoredPolycategory.ofType (Sigma Lean4dSig.Ret) PEmpty PEmpty.elim))
    (fun
      | ⟨.step, tag⟩      => ⟨.step, tagMap tag⟩
      | ⟨.forkSrv, .unit⟩ => ⟨.forkSrv, .unit⟩
      | ⟨.dropSrv, .unit⟩ => ⟨.dropSrv, .unit⟩)
    (fun
      | ⟨.step, tag⟩ =>
          have hHom : IsCoalgHom (nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts tag))
              blownSpecCoalg (fun s => ⟨PUnit.unit, coordUnfold oracle s.1⟩) := by
            intro s q
            have h1 := nixCached_isCoalgHom oracle modKeyOf hModKey modSlotOf modDepsOf (evicts tag) s q
            have h2 := coordBase_to_blownSpec_isHom oracle ⟨s.1, PUnit.unit⟩ q
            exact ⟨h2.1.trans h1.1,
              h2.2.trans (congrArg (fun p : (_ : SealLedger) × PUnit => (⟨PUnit.unit, coordUnfold oracle p.1⟩ : (_ : PUnit) × Lean4dServer)) h1.2)⟩
          .lifted _ _ ServiceOp.step.edge
            (blownStepProfMap (F₁ := NixFib oracle modKeyOf) (F₂ := fun _ => Lean4dServer)
              (c₁ := nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts tag)) (c₂ := blownSpecCoalg)
              (mO := fun _ => PUnit.unit) (mF := fun L _ => coordUnfold oracle L) hHom)
      | ⟨.forkSrv, .unit⟩ =>
          .lifted _ _ ServiceOp.forkSrv.edge
            (blownForkProfMap (nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false)) blownSpecCoalg
              (fun _ => PUnit.unit) (fun L _ => coordUnfold oracle L))
      | ⟨.dropSrv, .unit⟩ =>
          .lifted _ _ ServiceOp.dropSrv.edge
            (blownDropProfMap (nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false)) blownSpecCoalg
              (fun _ => PUnit.unit) (fun L _ => coordUnfold oracle L)))⟩

/-- Projection from `multiNixCat` down to `coordBaseCat oracle`. -/
def multiNixProjToCoord (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal)) :
    BundledColorFunctor (multiNixCat oracle modKeyOf hModKey modSlotOf modDepsOf evicts) (coordBaseCat oracle) :=
  ⟨blownColorMap _root_.id (fun _ _ => PUnit.unit),
   .color
    (fun
      | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
      | .srv  => .color (fun L => .color (fun x => .point x PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a))
                   PEmpty.elim (fun a => PEmpty.elim a)
      | .req  => ColorFunctor.id (ColoredPolycategory.ofType Lean4dOp PEmpty PEmpty.elim)
      | .resp => ColorFunctor.id (ColoredPolycategory.ofType (Sigma Lean4dSig.Ret) PEmpty PEmpty.elim))
    (fun
      | ⟨.step, _⟩        => ⟨.step, .unit⟩
      | ⟨.forkSrv, .unit⟩ => ⟨.forkSrv, .unit⟩
      | ⟨.dropSrv, .unit⟩ => ⟨.dropSrv, .unit⟩)
    (fun
      | ⟨.step, tag⟩ =>
          .lifted _ _ ServiceOp.step.edge
            (blownStepProfMap (F₁ := NixFib oracle modKeyOf) (F₂ := fun _ => PUnit)
              (c₁ := nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts tag)) (c₂ := coordBaseCoalg oracle)
              (mO := _root_.id) (mF := fun _ _ => PUnit.unit)
              (nixCached_isCoalgHom oracle modKeyOf hModKey modSlotOf modDepsOf (evicts tag)))
      | ⟨.forkSrv, .unit⟩ =>
          .lifted _ _ ServiceOp.forkSrv.edge
            (blownForkProfMap (nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false)) (coordBaseCoalg oracle)
              _root_.id (fun _ _ => PUnit.unit))
      | ⟨.dropSrv, .unit⟩ =>
          .lifted _ _ ServiceOp.dropSrv.edge
            (blownDropProfMap (nixCachedCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false)) (coordBaseCoalg oracle)
              _root_.id (fun _ _ => PUnit.unit)))⟩

/-- Mechanism-1 `.lift` patches targeting `BlownSpecTagged` across `multiNixAtlas`. -/
def multiNixAtlasPatches {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) (tagMap : Bool → Bool) :
    (i : Lean4dRegime) →
      DerivedFunctor
        ((multiNixAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evicts
           ambientOf bumpsExt poolPolicy poolCap rssEstimate).patch i)
        BlownSpecTagged
  | .nixCached =>
      let p₁ := multiNixProjToCoord oracle modKeyOf hModKey modSlotOf modDepsOf evicts
      let upper := multiNixPatchFunctor oracle modKeyOf hModKey modSlotOf modDepsOf evicts tagMap
      DerivedFunctor.ofLift p₁ (.id BlownSpecTagged)
        (DerivedFunctor.ofAtom (coordToTaggedFunctor oracle)) upper
        (functorSquareOfColorMapEq _ _ _ _ <|
          (ColorMap.id_comp _).trans (blownColorMap_comp_coord (coordUnfold oracle)).symm)
  | .slimDirect =>
      let p₁ := projToCoordFunctor oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false)
                  ambientOf bumpsExt poolPolicy poolCap rssEstimate .slimDirect
      let upper := (coordToTaggedFunctor oracle).comp p₁
      DerivedFunctor.ofLift p₁ (.id BlownSpecTagged)
        (DerivedFunctor.ofAtom (coordToTaggedFunctor oracle)) upper
        (functorSquareOfColorMapEq _ _ _ _ (ColorMap.id_comp _))
  | .dynamicAmbient =>
      let p₁ := projToCoordFunctor oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false)
                  ambientOf bumpsExt poolPolicy poolCap rssEstimate .dynamicAmbient
      let upper := (coordToTaggedFunctor oracle).comp p₁
      DerivedFunctor.ofLift p₁ (.id BlownSpecTagged)
        (DerivedFunctor.ofAtom (coordToTaggedFunctor oracle)) upper
        (functorSquareOfColorMapEq _ _ _ _ (ColorMap.id_comp _))
  | .isolatedPool =>
      let p₁ := projToCoordFunctor oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false)
                  ambientOf bumpsExt poolPolicy poolCap rssEstimate .isolatedPool
      let upper := (coordToTaggedFunctor oracle).comp p₁
      DerivedFunctor.ofLift p₁ (.id BlownSpecTagged)
        (DerivedFunctor.ofAtom (coordToTaggedFunctor oracle)) upper
        (functorSquareOfColorMapEq _ _ _ _ (ColorMap.id_comp _))

private theorem multiNixAtlasPatches_cm {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) (tagMap : Bool → Bool) (i : Lean4dRegime) :
    (multiNixAtlasPatches oracle modKeyOf hModKey modSlotOf modDepsOf evicts
      ambientOf bumpsExt poolPolicy poolCap rssEstimate tagMap i).eval.colorMap =
    blownColorMap (fun _ => PUnit.unit) (fun L _ => coordUnfold oracle L) := by
  cases i with
  | nixCached      => rfl
  | slimDirect     => exact blownColorMap_comp_coord (coordUnfold oracle)
  | dynamicAmbient => exact blownColorMap_comp_coord (coordUnfold oracle)
  | isolatedPool   => exact blownColorMap_comp_coord (coordUnfold oracle)

def multiNixGlobalCompat {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    StackCompat
      (multiNixAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evicts
        ambientOf bumpsExt poolPolicy poolCap rssEstimate)
      BlownSpecTagged (companion (ColorMap.id BlownSpecTree))
      (fun i => (multiNixAtlasPatches oracle modKeyOf hModKey modSlotOf modDepsOf evicts
        ambientOf bumpsExt poolPolicy poolCap rssEstimate _root_.id i).eval) :=
  let raw : StackCompatOn
      (multiNixAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evicts
        ambientOf bumpsExt poolPolicy poolCap rssEstimate)
      (companion (ColorMap.id BlownSpecTree))
      (fun _ => blownColorMap (fun _ => PUnit.unit) (fun L _ => coordUnfold oracle L)) :=
    mkLean4dStackCompat
      (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf (evicts false)
        ambientOf bumpsExt poolPolicy poolCap rssEstimate)
      (fun _ L _ => coordUnfold oracle L) (fun _ _ _ _ _ => rfl)
  show StackCompatOn
      (multiNixAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evicts
        ambientOf bumpsExt poolPolicy poolCap rssEstimate)
      (companion (ColorMap.id BlownSpecTree))
      (fun i => (multiNixAtlasPatches oracle modKeyOf hModKey modSlotOf modDepsOf evicts
        ambientOf bumpsExt poolPolicy poolCap rssEstimate _root_.id i).eval.colorMap) from
    (funext (multiNixAtlasPatches_cm oracle modKeyOf hModKey modSlotOf modDepsOf evicts
      ambientOf bumpsExt poolPolicy poolCap rssEstimate _root_.id)).symm ▸ raw

/-- Dual-mechanism global `DerivedFunctor` (`.descent` over 4 `.lift` patches) into `BlownSpecTagged`. -/
def multiNixGlobalDerived {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    DerivedFunctor
      (multiNixAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evicts
        ambientOf bumpsExt poolPolicy poolCap rssEstimate).toCat
      (codomainEnvelope BlownSpecTagged (companion (ColorMap.id BlownSpecTree))) :=
  let A := multiNixAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evicts
              ambientOf bumpsExt poolPolicy poolCap rssEstimate
  DerivedFunctor.ofDescent A (companion (ColorMap.id BlownSpecTree))
    (DescentCover.unflattened A BlownSpecTagged)
    (multiNixAtlasPatches oracle modKeyOf hModKey modSlotOf modDepsOf evicts
      ambientOf bumpsExt poolPolicy poolCap rssEstimate _root_.id)
    (multiNixGlobalCompat oracle modKeyOf hModKey modSlotOf modDepsOf evicts
      ambientOf bumpsExt poolPolicy poolCap rssEstimate)

/-- **Cross-Layer `TransportPlan` Swapping Active `EvictStrategy` Tag (`_root_.id ⇝ Bool.not`)**:
    - `.slimDirect` / `.dynamicAmbient` / `.isolatedPool`: `.keep` (zero recompute);
    - `.nixCached`: `.liftCutoff` (reuses `coordToTaggedFunctor` base zero-recompute);
    - Root `.descent`: preserves `ColorMap` identically (zero `StackCompat` re-check)! -/
def evictSwapTransportPlan {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    TransportPlan
      (multiNixGlobalDerived oracle modKeyOf hModKey modSlotOf modDepsOf evicts
        ambientOf bumpsExt poolPolicy poolCap rssEstimate).recipe
      (multiNixAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evicts
        ambientOf bumpsExt poolPolicy poolCap rssEstimate).toCat
      (codomainEnvelope BlownSpecTagged (companion (ColorMap.id BlownSpecTree)))
      (multiNixGlobalDerived oracle modKeyOf hModKey modSlotOf modDepsOf evicts
        ambientOf bumpsExt poolPolicy poolCap rssEstimate).eval.colorMap :=
  let A := multiNixAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evicts
              ambientOf bumpsExt poolPolicy poolCap rssEstimate
  let patches := multiNixAtlasPatches oracle modKeyOf hModKey modSlotOf modDepsOf evicts
                   ambientOf bumpsExt poolPolicy poolCap rssEstimate _root_.id
  let compat := multiNixGlobalCompat oracle modKeyOf hModKey modSlotOf modDepsOf evicts
                  ambientOf bumpsExt poolPolicy poolCap rssEstimate
  let planPatches : (i : Lean4dRegime) →
      TransportPlan (patches i).recipe (A.patch i) BlownSpecTagged (patches i).eval.colorMap := fun
    | .nixCached =>
        .liftCutoff (DerivedFunctor.ofAtom (coordToTaggedFunctor oracle)).recipe
          (functorSquareOfColorMapEq _ _ _ _ <|
            (ColorMap.id_comp _).trans (blownColorMap_comp_coord (coordUnfold oracle)).symm)
          (multiNixPatchFunctor oracle modKeyOf hModKey modSlotOf modDepsOf evicts Bool.not)
          rfl
    | .slimDirect     => .keep (patches .slimDirect).recipe
    | .dynamicAmbient => .keep (patches .dynamicAmbient).recipe
    | .isolatedPool   => .keep (patches .isolatedPool).recipe
  .descent compat (AtlasMorphism.id A) (.id BlownSpecTagged)
    (ProEquiv.refl (companion (ColorMap.id BlownSpecTree))).toFun
    (DescentCover.unflattened A BlownSpecTagged)
    planPatches
    (fun i => ((ColorMap.id_comp _).trans (ColorMap.comp_id _)).symm)
    (multiNixGlobalDerived oracle modKeyOf hModKey modSlotOf modDepsOf evicts
      ambientOf bumpsExt poolPolicy poolCap rssEstimate).eval.colorMap
    (fun d hD =>
      congrArg (ColorMap.color (O₁ := Lean4dRegime) (O₂ := PUnit)
        (sub₁ := A.sub) (sub₂ := fun _ => BlownSpecTree) (fun _ => PUnit.unit)) (funext hD))

/-- **NixOS Early-Cutoff Invariance on `evictSwapTransportPlan`**:
    BOTH the global interface key (`rh.ifaceKey`) AND the `StackCompat` cache key (`rh.compatKey`)
    are strictly invariant when swapping `EvictStrategy`! -/
theorem evictSwap_compatKey_invariant {n : Nat} (rh : RecipeHash.{0, 0})
    (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    let dOrig := multiNixGlobalDerived oracle modKeyOf hModKey modSlotOf modDepsOf evicts
                   ambientOf bumpsExt poolPolicy poolCap rssEstimate
    let plan := evictSwapTransportPlan oracle modKeyOf hModKey modSlotOf modDepsOf evicts
                  ambientOf bumpsExt poolPolicy poolCap rssEstimate
    let A := multiNixAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evicts
               ambientOf bumpsExt poolPolicy poolCap rssEstimate
    rh.ifaceKey plan.apply.eval = rh.ifaceKey dOrig.eval ∧
    rh.compatKey A (fun i => (multiNixAtlasPatches oracle modKeyOf hModKey modSlotOf modDepsOf evicts
      ambientOf bumpsExt poolPolicy poolCap rssEstimate Bool.not i).eval.colorMap) =
    rh.compatKey A (fun i => (multiNixAtlasPatches oracle modKeyOf hModKey modSlotOf modDepsOf evicts
      ambientOf bumpsExt poolPolicy poolCap rssEstimate _root_.id i).eval.colorMap) :=
  ⟨transportPlan_apply_ifaceKey_eq rh _,
   descentEarlyCutoff_compatKey_eq rh _ _ _ fun i =>
     (multiNixAtlasPatches_cm oracle modKeyOf hModKey modSlotOf modDepsOf evicts
       ambientOf bumpsExt poolPolicy poolCap rssEstimate Bool.not i).trans
     (multiNixAtlasPatches_cm oracle modKeyOf hModKey modSlotOf modDepsOf evicts
       ambientOf bumpsExt poolPolicy poolCap rssEstimate _root_.id i).symm⟩

/-- **Source-Side `AtlasMorphism` Specialization (Small-RAM 2-Regime Host `{.slimDirect, .nixCached}`)**:
    indexes directly by `Bool` (zero extra `inductive` or `structure`) and pulls back `globalAtlasDerived`
    via `transportDescentAtlas`! -/
def slimSubIdx : Bool → Lean4dRegime
  | false => .slimDirect
  | true  => .nixCached

def slimSubAtlas {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) : Atlas.{0, 0} Bool where
  sub := fun b => BlownTree SealLedger (regimeFib (n := n) oracle modKeyOf poolCap (slimSubIdx b))
  patch := fun b =>
    blownCoalgCat (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
      ambientOf bumpsExt poolPolicy poolCap rssEstimate (slimSubIdx b))
  Overlap := Bool × Bool
  overlap := fun (b₁, b₂) =>
    .lifted (Hyperedge.unary b₁ b₂)
      (.mk PUnit fun _ =>
        .lifted (Hyperedge.unary ⟨PUnit.unit, ServicePort.srv⟩ ⟨PUnit.unit, ServicePort.srv⟩)
          (.mk SealLedger fun L =>
            .lifted (Hyperedge.unary ⟨PUnit.unit, L⟩ ⟨PUnit.unit, L⟩)
              (.mk (regimeFib (n := n) oracle modKeyOf poolCap (slimSubIdx b₁) L ×
                    regimeFib (n := n) oracle modKeyOf poolCap (slimSubIdx b₂) L) fun ⟨x₁, x₂⟩ =>
                .base (Hyperedge.unary ⟨PUnit.unit, x₁⟩ ⟨PUnit.unit, x₂⟩))))

def slimSubAtlasMorphism {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    AtlasMorphism
      (slimSubAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate)
      (lean4dAtlas (regimeCoalg oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate)) where
  mapIdx     := slimSubIdx
  patchPre   := fun b => DerivedFunctor.id _
  mapOverlap := fun (b₁, b₂) => (slimSubIdx b₁, slimSubIdx b₂)
  overlapMap := fun (b₁, b₂) => by
    refine .lifted _ _ (Hyperedge.unary b₁ b₂)
      (.mk _root_.id fun _ =>
        .lifted _ _ _
          (.mk _root_.id fun L =>
            .lifted _ _ _
              (.mk _root_.id fun ⟨x₁, x₂⟩ =>
                .baseOfEq _ _ ?_)))
    rfl

def slimSubAtlasDerived {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evictL1 : EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    DerivedFunctor
      (slimSubAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
        ambientOf bumpsExt poolPolicy poolCap rssEstimate).toCat
      (codomainEnvelope BlownSpecCat (companion (ColorMap.id BlownSpecTree))) :=
  let A' := slimSubAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
              ambientOf bumpsExt poolPolicy poolCap rssEstimate
  transportDescentAtlas
    (slimSubAtlasMorphism oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
      ambientOf bumpsExt poolPolicy poolCap rssEstimate)
    (DescentCover.unflattened A' BlownSpecCat)
    (patchDerived oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
      ambientOf bumpsExt poolPolicy poolCap rssEstimate)
    (lean4dStackCompat oracle modKeyOf hModKey modSlotOf modDepsOf evictL1
      ambientOf bumpsExt poolPolicy poolCap rssEstimate)

/-- **End-to-End `SeqPro` Cut-Elimination (`vcompProf` + `realizes_vcomp`)**:
    composing `solvePro` (with `multiNixGlobalDerived`) and `recipeTransportPro` (performing
    `evictSwapTransportPlan`) cut-eliminates cleanly to a closed solution preserving the exact global `ColorMap`! -/
theorem global_recipe_cut_eliminated {n : Nat} (oracle : PureCompilerOracle)
    (modKeyOf : ModCheckDrv → ContentKey)
    (hModKey : ∀ a b, modKeyOf a = modKeyOf b → oracleCheckMod oracle a = oracleCheckMod oracle b)
    (modSlotOf : ModCheckDrv → String) (modDepsOf : ModCheckDrv → List ContentKey)
    (evicts : Bool → EvictStrategy (Except Bytes ModSeal))
    (ambientOf : Lean4dOp → List String) (bumpsExt : List String → List String → Bool)
    (poolPolicy : PoolPolicy n Bytes oracle) (poolCap : BudgetVec)
    (rssEstimate : Lean4dOp → Nat) :
    let A := multiNixAtlas oracle modKeyOf hModKey modSlotOf modDepsOf evicts
               ambientOf bumpsExt poolPolicy poolCap rssEstimate
    let E₁ := A.toCat
    let E₂ := codomainEnvelope BlownSpecTagged (companion (ColorMap.id BlownSpecTree))
    let d0 := multiNixGlobalDerived oracle modKeyOf hModKey modSlotOf modDepsOf evicts
                ambientOf bumpsExt poolPolicy poolCap rssEstimate
    let plan := evictSwapTransportPlan oracle modKeyOf hModKey modSlotOf modDepsOf evicts
                  ambientOf bumpsExt poolPolicy poolCap rssEstimate
    let d1 := plan.apply
    let T0 := recipeTask E₁ E₂ (fun d => d.eval.colorMap = d0.eval.colorMap) (fun d => d = d0)
    let T1 := recipeTask E₁ E₂ (fun d => d.eval.colorMap = d0.eval.colorMap) (fun d => d = d1)
    let pSolve : SeqPro.{1} := solvePro T0 ⟨d0, rfl, rfl⟩
    let step : (d : DerivedFunctor E₁ E₂) → (cm' : ColorMap _ _) × TransportPlan d.recipe E₁ E₂ cm' :=
      fun d => ⟨d1.eval.colorMap, .replace d.recipe d1⟩
    let pTrans : SeqPro.{1} :=
      recipeTransportPro (E₁ := E₁) (E₂ := E₂) (E'₁ := E₁) (E'₂ := E₂)
        (fun d => d.eval.colorMap = d0.eval.colorMap) (fun d => d = d0)
        (fun d => d.eval.colorMap = d0.eval.colorMap) (fun d => d = d1)
        step (fun _ _ => plan.apply_colorMap) (fun _ _ _ => rfl)
    ∃ f, Realizes (vcompProf pSolve pTrans) Boundary.empty (Boundary.unit T1) f := by
  intro A E₁ E₂ d0 plan d1 T0 T1 pSolve step pTrans
  exact ⟨_, realizes_vcomp (realizes_seqPro _ _ _) (realizes_seqPro _ _ _)⟩

end LojitaSys.Lean4d.Proofs
