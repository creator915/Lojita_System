import LojitaCtx.ColoredPolycategory
import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.Base
import LojitaCtx.Oracle.Coalg
import LojitaKernel.Kernel
import LojitaKernel.EquipmentProofs
import LojitaKernel.Recipe
import LojitaSys.Orch.SafetyGate
import LojitaSys.Orch.DefaultAsync.Spec

namespace LojitaSys.Orch.DefaultAsync.Proofs
open LojitaCtx.ColoredPolycategory LojitaCtx.Posix LojitaCtx.Oracle
open LojitaKernel.Kernel LojitaKernel.EquipmentProofs LojitaKernel.Recipe
open LojitaSys.Orch.SafetyGate LojitaSys.Orch.DefaultAsync.Spec

/- ## 1. Mechanism-1 `OrchBase.lift` Forgetful Functor & `DerivedFunctor.ofLift` -/

private theorem orchTripleFiber_map {sub₁ sub₂ : OrchPort → ColorTree.{0, 0}}
    (sm : (p : OrchPort) → ColorMap (sub₁ p) (sub₂ p))
    (a b c : OrchPort) (va : (sub₁ a).Obj) (vb : (sub₁ b).Obj) (vc : (sub₁ c).Obj) :
    Boundary.map (mapFiberObj sm (tripleOrchBnd a b c)) (orchTripleFiber va vb vc) =
    orchTripleFiber ((sm a).mapObj va) ((sm b).mapObj vb) ((sm c).mapObj vc) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with
  | inl u => cases u with | up b => cases b <;> rfl
  | inr u => cases u; rfl

private theorem orchQuadFiber_map {sub₁ sub₂ : OrchPort → ColorTree.{0, 0}}
    (sm : (p : OrchPort) → ColorMap (sub₁ p) (sub₂ p))
    (a b c d : OrchPort) (va : (sub₁ a).Obj) (vb : (sub₁ b).Obj) (vc : (sub₁ c).Obj) (vd : (sub₁ d).Obj) :
    Boundary.map (mapFiberObj sm (quadOrchBnd a b c d)) (orchQuadFiber va vb vc vd) =
    orchQuadFiber ((sm a).mapObj va) ((sm b).mapObj vb) ((sm c).mapObj vc) ((sm d).mapObj vd) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with
  | inl u => cases u with | up b => cases b <;> rfl
  | inr u => cases u with | up b => cases b <;> rfl

private theorem orchPairFiber_map {sub₁ sub₂ : OrchPort → ColorTree.{0, 0}}
    (sm : (p : OrchPort) → ColorMap (sub₁ p) (sub₂ p))
    (a b : OrchPort) (va : (sub₁ a).Obj) (vb : (sub₁ b).Obj) :
    Boundary.map (mapFiberObj sm (Boundary.pair a b)) (orchPairFiber va vb) =
    orchPairFiber ((sm a).mapObj va) ((sm b).mapObj vb) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

def defaultAsyncToSlotCountCm :
    ColorMap.{0, 0} (.color OrchPort defaultAsyncSubColor) (.color OrchPort slotCountSubColor) :=
  .color _root_.id fun
    | .parentWait  => .color (fun p => p.activeLeafJobs) (fun p => .point p p.activeLeafJobs)
    | .leafSlot    => .color (fun _ => PUnit.unit) (fun n => .point n PUnit.unit)
    | .childCtrl   => .color (fun _ => PUnit.unit) (fun x => .point x PUnit.unit)
    | .ledgerPort  => .color (fun l => l.1.length) (fun l => .point l l.1.length)
    | .harvestPort => .color (fun _ => PUnit.unit) (fun b => .point b PUnit.unit)

/-- Forgetful `BundledColorFunctor` from `defaultAsyncLiftCat` onto base `slotCountBaseCat`. -/
def projToSlotCount : BundledColorFunctor defaultAsyncLiftCat slotCountBaseCat :=
  let cm := defaultAsyncToSlotCountCm
  ⟨cm, .color
    (fun
      | .parentWait  => .color (fun p => .point p p.activeLeafJobs) PEmpty.elim (fun a => PEmpty.elim a)
      | .leafSlot    => .color (fun n => .point n PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .childCtrl   => .color (fun x => .point x PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .ledgerPort  => .color (fun l => .point l l.1.length) PEmpty.elim (fun a => PEmpty.elim a)
      | .harvestPort => .color (fun b => .point b PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a))
    _root_.id
    (fun
      | ⟨.spawnGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.spawnGen.edge
            (.mk (fun ⟨pool, _, _, refuted, _⟩ => (pool.activeLeafJobs, refuted.length))
              fun ⟨pool, slotId, ipcOpen, refuted, rk⟩ =>
                .baseOfEq _ _ (Prod.ext
                  (orchTripleFiber_map cm.sub .parentWait .leafSlot .ledgerPort pool slotId (refuted, rk))
                  (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort _ _ _)))
      | ⟨.waitInspectGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.waitInspectGen.edge
            (.mk (fun ⟨pool, _, ⟨refuted, _⟩, _⟩ => (pool.activeLeafJobs, refuted.length))
              fun ⟨pool, ctrl, led, curSeals⟩ =>
                .baseOfEq _ _ (Prod.ext
                  (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort pool ctrl led)
                  (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort _ _ _)))
      | ⟨.waitSettleGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.waitSettleGen.edge
            (.mk (fun ⟨pool, _, ⟨refuted, _⟩, _⟩ => (pool.activeLeafJobs, refuted.length))
              fun ⟨pool, ctrl, led, snap⟩ =>
                .baseOfEq _ _ (Prod.ext
                  (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort pool ctrl led)
                  (orchQuadFiber_map cm.sub .parentWait .leafSlot .ledgerPort .harvestPort _ _ _ _)))
      | ⟨.abortGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.abortGen.edge
            (.mk (fun ⟨pool, _, ⟨refuted, _⟩, _⟩ => (pool.activeLeafJobs, refuted.length))
              fun ⟨pool, ctrl, ⟨refuted, rk⟩, badSnap⟩ =>
                .baseOfEq _ _ (Prod.ext
                  (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort pool ctrl (refuted, rk))
                  (orchTripleFiber_map cm.sub .parentWait .leafSlot .ledgerPort _ _ _)))
      | ⟨.harvestGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.harvestGen.edge
            (.mk (fun ⟨pool, ⟨refuted, _⟩, _⟩ => (pool.activeLeafJobs, refuted.length))
              fun ⟨pool, led, snap⟩ =>
                .baseOfEq _ _ (Prod.ext
                  (orchTripleFiber_map cm.sub .parentWait .ledgerPort .harvestPort pool led snap)
                  (orchPairFiber_map cm.sub .parentWait .ledgerPort _ _))))⟩

def slotCountToBlueprintCm :
    ColorMap.{0, 0} (.color OrchPort slotCountSubColor) (.color OrchPort orchBlueprintSubColor) :=
  .color _root_.id fun
    | .parentWait  => .color (fun _ => PUnit.unit) (fun n => .point n PUnit.unit)
    | .leafSlot    => .color (fun _ => PUnit.unit) (fun u => .point u PUnit.unit)
    | .childCtrl   => .color (fun _ => PUnit.unit) (fun u => .point u PUnit.unit)
    | .ledgerPort  => .color (fun _ => PUnit.unit) (fun n => .point n PUnit.unit)
    | .harvestPort => .color (fun _ => PUnit.unit) (fun u => .point u PUnit.unit)

def slotCountToBlueprint : BundledColorFunctor slotCountBaseCat orchBlueprintCat :=
  let cm := slotCountToBlueprintCm
  ⟨cm, .color
    (fun
      | .parentWait  => .color (fun n => .point n PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .leafSlot    => .color (fun u => .point u PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .childCtrl   => .color (fun u => .point u PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .ledgerPort  => .color (fun n => .point n PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .harvestPort => .color (fun u => .point u PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a))
    _root_.id
    (fun
      | ⟨.spawnGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.spawnGen.edge
            (.mk (fun _ => PUnit.unit) fun ⟨act, ref⟩ =>
              .baseOfEq _ _ (Prod.ext
                (orchTripleFiber_map cm.sub .parentWait .leafSlot .ledgerPort act PUnit.unit ref)
                (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort (act + 1) PUnit.unit ref)))
      | ⟨.waitInspectGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.waitInspectGen.edge
            (.mk (fun _ => PUnit.unit) fun ⟨act, ref⟩ =>
              .baseOfEq _ _ (Prod.ext
                (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort act PUnit.unit ref)
                (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort act PUnit.unit ref)))
      | ⟨.waitSettleGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.waitSettleGen.edge
            (.mk (fun _ => PUnit.unit) fun ⟨act, ref⟩ =>
              .baseOfEq _ _ (Prod.ext
                (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort act PUnit.unit ref)
                (orchQuadFiber_map cm.sub .parentWait .leafSlot .ledgerPort .harvestPort (act - 1) PUnit.unit ref PUnit.unit)))
      | ⟨.abortGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.abortGen.edge
            (.mk (fun _ => PUnit.unit) fun ⟨act, ref⟩ =>
              .baseOfEq _ _ (Prod.ext
                (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort act PUnit.unit ref)
                (orchTripleFiber_map cm.sub .parentWait .leafSlot .ledgerPort (act - 1) PUnit.unit (ref + 1))))
      | ⟨.harvestGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.harvestGen.edge
            (.mk (fun _ => PUnit.unit) fun ⟨act, ref⟩ =>
              .baseOfEq _ _ (Prod.ext
                (orchTripleFiber_map cm.sub .parentWait .ledgerPort .harvestPort act ref PUnit.unit)
                (orchPairFiber_map cm.sub .parentWait .ledgerPort act ref))))⟩

def defaultAsyncToBlueprintCm :
    ColorMap.{0, 0} (.color OrchPort defaultAsyncSubColor) (.color OrchPort orchBlueprintSubColor) :=
  .color _root_.id fun
    | .parentWait  => .color (fun _ => PUnit.unit) (fun p => .point p PUnit.unit)
    | .leafSlot    => .color (fun _ => PUnit.unit) (fun n => .point n PUnit.unit)
    | .childCtrl   => .color (fun _ => PUnit.unit) (fun x => .point x PUnit.unit)
    | .ledgerPort  => .color (fun _ => PUnit.unit) (fun l => .point l PUnit.unit)
    | .harvestPort => .color (fun _ => PUnit.unit) (fun b => .point b PUnit.unit)

def defaultAsyncToBlueprint : BundledColorFunctor defaultAsyncLiftCat orchBlueprintCat :=
  let cm := defaultAsyncToBlueprintCm
  ⟨cm, .color
    (fun
      | .parentWait  => .color (fun p => .point p PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .leafSlot    => .color (fun n => .point n PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .childCtrl   => .color (fun x => .point x PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .ledgerPort  => .color (fun l => .point l PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a)
      | .harvestPort => .color (fun b => .point b PUnit.unit) PEmpty.elim (fun a => PEmpty.elim a))
    _root_.id
    (fun
      | ⟨.spawnGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.spawnGen.edge
            (.mk (fun _ => PUnit.unit) fun ⟨pool, slotId, ipcOpen, refuted, rk⟩ =>
              .baseOfEq _ _ (Prod.ext
                (orchTripleFiber_map cm.sub .parentWait .leafSlot .ledgerPort pool slotId (refuted, rk))
                (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort _ _ _)))
      | ⟨.waitInspectGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.waitInspectGen.edge
            (.mk (fun _ => PUnit.unit) fun ⟨pool, ctrl, led, curSeals⟩ =>
              .baseOfEq _ _ (Prod.ext
                (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort pool ctrl led)
                (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort _ _ _)))
      | ⟨.waitSettleGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.waitSettleGen.edge
            (.mk (fun _ => PUnit.unit) fun ⟨pool, ctrl, led, snap⟩ =>
              .baseOfEq _ _ (Prod.ext
                (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort pool ctrl led)
                (orchQuadFiber_map cm.sub .parentWait .leafSlot .ledgerPort .harvestPort _ _ _ _)))
      | ⟨.abortGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.abortGen.edge
            (.mk (fun _ => PUnit.unit) fun ⟨pool, ctrl, ⟨refuted, rk⟩, badSnap⟩ =>
              .baseOfEq _ _ (Prod.ext
                (orchTripleFiber_map cm.sub .parentWait .childCtrl .ledgerPort pool ctrl (refuted, rk))
                (orchTripleFiber_map cm.sub .parentWait .leafSlot .ledgerPort _ _ _)))
      | ⟨.harvestGen, .unit⟩ =>
          .lifted cm.sub cm.sub OrchGen.harvestGen.edge
            (.mk (fun _ => PUnit.unit) fun ⟨pool, led, snap⟩ =>
              .baseOfEq _ _ (Prod.ext
                (orchTripleFiber_map cm.sub .parentWait .ledgerPort .harvestPort pool led snap)
                (orchPairFiber_map cm.sub .parentWait .ledgerPort _ _))))⟩

theorem defaultAsyncToBlueprintCm_eq :
    slotCountToBlueprintCm.comp defaultAsyncToSlotCountCm = defaultAsyncToBlueprintCm := by
  change ColorMap.color _root_.id _ = ColorMap.color _root_.id _
  refine congrArg (ColorMap.color _root_.id) (funext fun p => ?_)
  cases p <;> rfl

/-- Mechanism-1 `DerivedFunctor.ofLift` witness over `OrchBase.lift` closed via `functorSquareOfColorMapEq`. -/
def defaultAsyncLiftDerived : DerivedFunctor defaultAsyncLiftCat orchBlueprintCat :=
  DerivedFunctor.ofLift projToSlotCount (.id orchBlueprintCat)
    (DerivedFunctor.ofAtom slotCountToBlueprint) defaultAsyncToBlueprint
    (functorSquareOfColorMapEq _ _ _ _ ((ColorMap.id_comp _).trans defaultAsyncToBlueprintCm_eq.symm))

/- ## 2. Mechanism-2 3-Level `OrchBlownTree` Functor Algebra, `StackCompat` & `defaultAsyncDerived` -/

def orchBlownColorMap {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) :
    ColorMap.{0, 0} (OrchBlownTree O₁ F₁) (OrchBlownTree O₂ F₂) :=
  .color _root_.id fun
    | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
    | .srv  => .color mO (fun o => .color (mF o) (fun x => .point x (mF o x)))
    | .req  => ColorMap.id (ColorTree.mono AsyncOrchOp _root_.id)
    | .resp => ColorMap.id (ColorTree.mono (Sigma AsyncOrchSig.Ret) _root_.id)

theorem orchBlownColorMap_comp {O₁ O₂ O₃ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type} {F₃ : O₃ → Type}
    (mO₂ : O₂ → O₃) (mF₂ : (o : O₂) → F₂ o → F₃ (mO₂ o))
    (mO₁ : O₁ → O₂) (mF₁ : (o : O₁) → F₁ o → F₂ (mO₁ o)) :
    (orchBlownColorMap mO₂ mF₂).comp (orchBlownColorMap mO₁ mF₁) =
    orchBlownColorMap (fun o => mO₂ (mO₁ o)) (fun o x => mF₂ (mO₁ o) (mF₁ o x)) := by
  change ColorMap.color _root_.id _ = ColorMap.color _root_.id _
  refine congrArg (ColorMap.color _root_.id) (funext fun p => ?_)
  cases p with
  | ctrl => rfl
  | srv  => rfl
  | req  => exact ColorMap.id_comp _
  | resp => exact ColorMap.id_comp _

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

private theorem oStepIn2_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) (q : AsyncOrchOp) :
    Boundary.map (mapFiberObj (orchBlownColorMap mO mF).sub (Boundary.pair .srv .req)) (oStepIn2 o q) =
    oStepIn2 (mO o) q := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

private theorem oStepOut2_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (r : Sigma AsyncOrchSig.Ret) (o' : O₁) :
    Boundary.map (mapFiberObj (orchBlownColorMap mO mF).sub (Boundary.pair .resp .srv)) (oStepOut2 r o') =
    oStepOut2 r (mO o') := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

private theorem oForkIn2_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) :
    Boundary.map (mapFiberObj (orchBlownColorMap mO mF).sub (Boundary.unit .srv)) (oForkIn2 o) =
    oForkIn2 (mO o) :=
  Sigma.ext rfl (heq_of_eq (funext fun _ => rfl))

private theorem oForkOut2_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) :
    Boundary.map (mapFiberObj (orchBlownColorMap mO mF).sub (Boundary.pair .srv .srv)) (oForkOut2 o) =
    oForkOut2 (mO o) := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  cases i with | up b => cases b <;> rfl

private theorem oStepIn3_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) (q : AsyncOrchOp) (x : F₁ o) :
    HEq (Boundary.map (mapFiberObj (fiberColorMap (orchBlownColorMap mO mF).sub (Boundary.pair .srv .req)) (oStepIn2 o q))
          (oStepIn3 (F := F₁) (q := q) x))
        (oStepIn3 (F := F₂) (q := q) (mF o x)) := by
  have hB := oStepIn2_map mO mF o q
  have hS : (Boundary.map (mapFiberObj (orchBlownColorMap mO mF).sub (Boundary.pair .srv .req)) (oStepIn2 o q)).2 =
            (oStepIn2 (mO o) q).2 := eq_of_heq (Sigma.mk.inj hB).2
  refine boundary_heq (congrArg (FiberObj _) hB) _ _ fun i => ?_
  cases i with
  | up b => cases b with
    | false => exact fiberObj_mk_heq hS ⟨false⟩ HEq.rfl
    | true  => exact fiberObj_mk_heq hS ⟨true⟩ HEq.rfl

private theorem oStepOut3_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (r : Sigma AsyncOrchSig.Ret) (o' : O₁) (x' : F₁ o') :
    HEq (Boundary.map (mapFiberObj (fiberColorMap (orchBlownColorMap mO mF).sub (Boundary.pair .resp .srv)) (oStepOut2 r o'))
          (oStepOut3 (F := F₁) (r := r) x'))
        (oStepOut3 (F := F₂) (r := r) (mF o' x')) := by
  have hB := oStepOut2_map mO mF r o'
  have hS : (Boundary.map (mapFiberObj (orchBlownColorMap mO mF).sub (Boundary.pair .resp .srv)) (oStepOut2 r o')).2 =
            (oStepOut2 r (mO o')).2 := eq_of_heq (Sigma.mk.inj hB).2
  refine boundary_heq (congrArg (FiberObj _) hB) _ _ fun i => ?_
  cases i with
  | up b => cases b with
    | false => exact fiberObj_mk_heq hS ⟨false⟩ HEq.rfl
    | true  => exact fiberObj_mk_heq hS ⟨true⟩ HEq.rfl

private theorem oForkIn3_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) (x : F₁ o) :
    HEq (Boundary.map (mapFiberObj (fiberColorMap (orchBlownColorMap mO mF).sub (Boundary.unit .srv)) (oForkIn2 o))
          (oForkIn3 (F := F₁) x))
        (oForkIn3 (F := F₂) (mF o x)) := by
  have hB := oForkIn2_map mO mF o
  have hS : (Boundary.map (mapFiberObj (orchBlownColorMap mO mF).sub (Boundary.unit .srv)) (oForkIn2 o)).2 =
            (oForkIn2 (mO o)).2 := eq_of_heq (Sigma.mk.inj hB).2
  exact boundary_heq (congrArg (FiberObj _) hB) _ _ fun _ => fiberObj_mk_heq hS PUnit.unit HEq.rfl

private theorem oForkOut3_map {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) (o : O₁) (x : F₁ o) :
    HEq (Boundary.map (mapFiberObj (fiberColorMap (orchBlownColorMap mO mF).sub (Boundary.pair .srv .srv)) (oForkOut2 o))
          (oForkOut3 (F := F₁) x))
        (oForkOut3 (F := F₂) (mF o x)) := by
  have hB := oForkOut2_map mO mF o
  have hS : (Boundary.map (mapFiberObj (orchBlownColorMap mO mF).sub (Boundary.pair .srv .srv)) (oForkOut2 o)).2 =
            (oForkOut2 (mO o)).2 := eq_of_heq (Sigma.mk.inj hB).2
  refine boundary_heq (congrArg (FiberObj _) hB) _ _ fun i => ?_
  cases i with
  | up b => cases b with
    | false => exact fiberObj_mk_heq hS ⟨false⟩ HEq.rfl
    | true  => exact fiberObj_mk_heq hS ⟨true⟩ HEq.rfl

private theorem oStepOut3_map_heq {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o))
    {r₁ r₂ : Sigma AsyncOrchSig.Ret} {o₁' : O₁} {o₂' : O₂} {x₁' : F₁ o₁'} {x₂' : F₂ o₂'}
    (hR : r₁ = r₂) (hO : mO o₁' = o₂') (hX : HEq (mF o₁' x₁') x₂') :
    HEq (Boundary.map (mapFiberObj (fiberColorMap (orchBlownColorMap mO mF).sub (Boundary.pair .resp .srv)) (oStepOut2 r₁ o₁'))
          (oStepOut3 (F := F₁) (r := r₁) x₁'))
        (oStepOut3 (F := F₂) (r := r₂) x₂') := by
  subst hR; subst hO; cases eq_of_heq hX
  exact oStepOut3_map mO mF r₁ o₁' x₁'

private theorem boundary_map_empty {X Y : Type} (f : X → Y) :
    Boundary.map f (Boundary.empty : Boundary.{0, 0} X) = Boundary.empty :=
  Sigma.ext rfl (heq_of_eq (funext fun e => PEmpty.elim e))

private def oStepProfMap {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    {c₁ : ServerCoalg AsyncOrchSig (Sigma F₁)} {c₂ : ServerCoalg AsyncOrchSig (Sigma F₂)}
    {mO : O₁ → O₂} {mF : (o : O₁) → F₁ o → F₂ (mO o)}
    (hHom : IsCoalgHom c₁ c₂ (fun s => ⟨mO s.1, mF s.1 s.2⟩)) :
    PolyProfunctorMap
      (fiberColorMap (orchBlownColorMap mO mF).sub (Boundary.pair .srv .req))
      (fiberColorMap (orchBlownColorMap mO mF).sub (Boundary.pair .resp .srv))
      ((orchBlownLiftSpec c₁).arrowProf .step PUnit.unit)
      ((orchBlownLiftSpec c₂).arrowProf .step PUnit.unit) :=
  .mk (fun ⟨⟨o, x⟩, q⟩ => (⟨mO o, mF o x⟩, q)) fun ⟨⟨o, x⟩, q⟩ =>
    liftedBaseOfEq _ _
      (oStepIn2_map mO mF o q)
      (by
        have hEq := hHom ⟨o, x⟩ q
        have hR : (c₁.step ⟨o, x⟩ q).1 = (c₂.step ⟨mO o, mF o x⟩ q).1 := hEq.1.symm
        have hO : mO (c₁.step ⟨o, x⟩ q).2.1 = (c₂.step ⟨mO o, mF o x⟩ q).2.1 :=
          (congrArg Sigma.fst hEq.2).symm
        exact (oStepOut2_map mO mF ⟨q, (c₁.step ⟨o, x⟩ q).1⟩ (c₁.step ⟨o, x⟩ q).2.1).trans
          (by rw [hR, hO]))
      (oStepIn3_map mO mF o q x)
      (by
        have hEq := hHom ⟨o, x⟩ q
        have hR : (⟨q, (c₁.step ⟨o, x⟩ q).1⟩ : Sigma AsyncOrchSig.Ret) = ⟨q, (c₂.step ⟨mO o, mF o x⟩ q).1⟩ :=
          congrArg (Sigma.mk q) hEq.1.symm
        have hS : (⟨mO (c₁.step ⟨o, x⟩ q).2.1, mF (c₁.step ⟨o, x⟩ q).2.1 (c₁.step ⟨o, x⟩ q).2.2⟩ : Sigma F₂) =
            (c₂.step ⟨mO o, mF o x⟩ q).2 := hEq.2.symm
        have hO : mO (c₁.step ⟨o, x⟩ q).2.1 = (c₂.step ⟨mO o, mF o x⟩ q).2.1 :=
          congrArg Sigma.fst hS
        have hX : HEq (mF (c₁.step ⟨o, x⟩ q).2.1 (c₁.step ⟨o, x⟩ q).2.2) (c₂.step ⟨mO o, mF o x⟩ q).2.2 := by
          generalize (c₂.step ⟨mO o, mF o x⟩ q).2 = s₂ at hS
          cases s₂
          exact (Sigma.mk.inj hS).2
        exact oStepOut3_map_heq mO mF hR hO hX)

private def oForkProfMap {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (c₁ : ServerCoalg AsyncOrchSig (Sigma F₁)) (c₂ : ServerCoalg AsyncOrchSig (Sigma F₂))
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) :
    PolyProfunctorMap
      (fiberColorMap (orchBlownColorMap mO mF).sub (Boundary.unit .srv))
      (fiberColorMap (orchBlownColorMap mO mF).sub (Boundary.pair .srv .srv))
      ((orchBlownLiftSpec c₁).arrowProf .forkSrv PUnit.unit)
      ((orchBlownLiftSpec c₂).arrowProf .forkSrv PUnit.unit) :=
  .mk (fun ⟨o, x⟩ => ⟨mO o, mF o x⟩) fun ⟨o, x⟩ =>
    liftedBaseOfEq _ _ (oForkIn2_map mO mF o) (oForkOut2_map mO mF o)
      (oForkIn3_map mO mF o x) (oForkOut3_map mO mF o x)

private def oDropProfMap {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    (c₁ : ServerCoalg AsyncOrchSig (Sigma F₁)) (c₂ : ServerCoalg AsyncOrchSig (Sigma F₂))
    (mO : O₁ → O₂) (mF : (o : O₁) → F₁ o → F₂ (mO o)) :
    PolyProfunctorMap
      (fiberColorMap (orchBlownColorMap mO mF).sub (Boundary.unit .srv))
      (fiberColorMap (orchBlownColorMap mO mF).sub Boundary.empty)
      ((orchBlownLiftSpec c₁).arrowProf .dropSrv PUnit.unit)
      ((orchBlownLiftSpec c₂).arrowProf .dropSrv PUnit.unit) :=
  .mk (fun ⟨o, x⟩ => ⟨mO o, mF o x⟩) fun ⟨o, x⟩ =>
    liftedBaseOfEq _ _ (oForkIn2_map mO mF o) (boundary_map_empty _)
      (oForkIn3_map mO mF o x)
      (boundary_heq (congrArg (FiberObj _) (boundary_map_empty _)) _ _ fun e => PEmpty.elim e)

/-- Any `IsCoalgHom` between 3-level `AsyncOrchSig` coalgebras lifts to a strict `ColorFunctor`. -/
def orchBlownFunctorOfHom {O₁ O₂ : Type} {F₁ : O₁ → Type} {F₂ : O₂ → Type}
    {c₁ : ServerCoalg AsyncOrchSig (Sigma F₁)} {c₂ : ServerCoalg AsyncOrchSig (Sigma F₂)}
    {mO : O₁ → O₂} {mF : (o : O₁) → F₁ o → F₂ (mO o)}
    (hHom : IsCoalgHom c₁ c₂ (fun s => ⟨mO s.1, mF s.1 s.2⟩)) :
    ColorFunctor (orchBlownColorMap mO mF) (orchBlownCoalgCat c₁) (orchBlownCoalgCat c₂) :=
  .color
    (fun
      | .ctrl => .point ServicePort.ctrl ServicePort.ctrl
      | .srv  => .color (fun o => .color (fun x => .point x (mF o x)) PEmpty.elim (fun a => PEmpty.elim a))
                   PEmpty.elim (fun a => PEmpty.elim a)
      | .req  => ColorFunctor.id (ColoredPolycategory.ofType AsyncOrchOp PEmpty PEmpty.elim)
      | .resp => ColorFunctor.id (ColoredPolycategory.ofType (Sigma AsyncOrchSig.Ret) PEmpty PEmpty.elim))
    _root_.id
    (fun
      | ⟨.step, .unit⟩    => .lifted (orchBlownColorMap mO mF).sub (orchBlownColorMap mO mF).sub ServiceOp.step.edge (oStepProfMap hHom)
      | ⟨.forkSrv, .unit⟩ => .lifted (orchBlownColorMap mO mF).sub (orchBlownColorMap mO mF).sub ServiceOp.forkSrv.edge (oForkProfMap c₁ c₂ mO mF)
      | ⟨.dropSrv, .unit⟩ => .lifted (orchBlownColorMap mO mF).sub (orchBlownColorMap mO mF).sub ServiceOp.dropSrv.edge (oDropProfMap c₁ c₂ mO mF))

def orchCoordUnfold (c : SharedCoord) : Server AsyncOrchSig :=
  orchCoordBaseCoalg.unfold ⟨c, PUnit.unit⟩

theorem orchCoordBase_to_spec_isHom :
    IsCoalgHom orchCoordBaseCoalg orchBlownSpecCoalg (fun s => ⟨PUnit.unit, orchCoordUnfold s.1⟩) := by
  intro ⟨c, ⟨⟩⟩ q
  have hU := orchCoordBaseCoalg.unfold_isHom ⟨c, PUnit.unit⟩ q
  dsimp only [orchBlownSpecCoalg, orchCoordUnfold, Server.coalg] at hU ⊢
  rcases hStep : orchCoordBaseCoalg.step ⟨c, PUnit.unit⟩ q with ⟨rep, ⟨c', ⟨⟩⟩⟩
  rw [hStep] at hU
  dsimp only at hU
  exact ⟨hU.1, Sigma.ext rfl (heq_of_eq hU.2)⟩

def orchCoordBaseFunctor : BundledColorFunctor OrchCoordBaseCat OrchBlownSpecCat :=
  ⟨orchBlownColorMap (fun _ => PUnit.unit) (fun c _ => orchCoordUnfold c),
   orchBlownFunctorOfHom orchCoordBase_to_spec_isHom⟩

def orchCoordBaseDerived : DerivedFunctor OrchCoordBaseCat OrchBlownSpecCat :=
  DerivedFunctor.ofAtom orchCoordBaseFunctor

theorem orchPatch_forget_isHom (i : OrchOpPatch) :
    IsCoalgHom (orchPatchCoalg i) orchCoordBaseCoalg (fun s => ⟨s.1, PUnit.unit⟩) := by
  cases i <;> intro s q <;> exact ⟨rfl, rfl⟩

def orchPatchProjToCoord (i : OrchOpPatch) :
    BundledColorFunctor (orchBlownCoalgCat (orchPatchCoalg i)) OrchCoordBaseCat :=
  ⟨orchBlownColorMap _root_.id (fun _ _ => PUnit.unit),
   orchBlownFunctorOfHom (orchPatch_forget_isHom i)⟩

theorem orchPatch_to_spec_isHom (i : OrchOpPatch) :
    IsCoalgHom (orchPatchCoalg i) orchBlownSpecCoalg (fun s => ⟨PUnit.unit, orchCoordUnfold s.1⟩) := by
  intro s q
  have h1 := orchPatch_forget_isHom i s q
  have h2 := orchCoordBase_to_spec_isHom ⟨s.1, PUnit.unit⟩ q
  exact ⟨h2.1.trans h1.1,
    h2.2.trans (congrArg (fun p : (_ : SharedCoord) × PUnit =>
      (⟨PUnit.unit, orchCoordUnfold p.1⟩ : (_ : PUnit) × Server AsyncOrchSig)) h1.2)⟩

def orchPatchFunctor (i : OrchOpPatch) :
    BundledColorFunctor (orchBlownCoalgCat (orchPatchCoalg i)) OrchBlownSpecCat :=
  ⟨orchBlownColorMap (fun _ => PUnit.unit) (fun c _ => orchCoordUnfold c),
   orchBlownFunctorOfHom (orchPatch_to_spec_isHom i)⟩

/-- Each of the 4 `OrchOpPatch`es is derived via Mechanism-1 `.ofLift` over `orchCoordBaseDerived`. -/
def orchPatchDerived (i : OrchOpPatch) :
    DerivedFunctor (orchBlownCoalgCat (orchPatchCoalg i)) OrchBlownSpecCat :=
  DerivedFunctor.ofLift (orchPatchProjToCoord i) (.id OrchBlownSpecCat)
    orchCoordBaseDerived (orchPatchFunctor i)
    (functorSquareOfColorMapEq _ _ _ _ <|
      (ColorMap.id_comp _).trans
        (orchBlownColorMap_comp (F₁ := orchPatchFib i) (F₂ := fun _ => PUnit)
          (F₃ := fun _ => Server AsyncOrchSig)
          (fun _ => PUnit.unit) (fun c _ => orchCoordUnfold c)
          _root_.id (fun _ _ => PUnit.unit)).symm)

/-- 3-order `StackCompat` gluing all 4 patches across the shared `SharedCoord` overlap. -/
def defaultAsyncStackCompat :
    StackCompat defaultAsyncAtlas OrchBlownSpecCat
      (companion (ColorMap.id OrchBlownSpecTree))
      (fun i => (orchPatchDerived i).eval) := by
  intro ⟨i₁, i₂⟩
  exact .lifted _ _ (Hyperedge.unary i₁ i₂)
    (.mk (fun _ => ServicePort.srv) fun _ =>
      .lifted _ _ _
        (.mk (fun _ => PUnit.unit) fun c =>
          .lifted _ _ _
            (.mk (fun _ => orchCoordUnfold c) fun ⟨_, _⟩ =>
              .baseOfEq _ _ rfl)))

/-- Canonical Mechanism-2 `.ofDescent` derivation of the 4-patch `DefaultAsync` orchestrator. -/
def defaultAsyncDerived :
    DerivedFunctor defaultAsyncAtlas.toCat
      (codomainEnvelope OrchBlownSpecCat (companion (ColorMap.id OrchBlownSpecTree))) :=
  DerivedFunctor.ofDescent defaultAsyncAtlas
    (companion (ColorMap.id OrchBlownSpecTree))
    (DescentCover.unflattened defaultAsyncAtlas OrchBlownSpecCat)
    orchPatchDerived
    defaultAsyncStackCompat

theorem defaultAsync_unglue_roundtrip :
    unglueFunctor defaultAsyncAtlas OrchBlownSpecCat
      (companion (ColorMap.id OrchBlownSpecTree)) defaultAsyncDerived.eval =
    ⟨fun i => (orchPatchDerived i).eval, defaultAsyncStackCompat⟩ :=
  rfl

/-- Non-vacuity 3-level extractor: ANY `StackCompatOn` on `defaultAsyncAtlas` forces strict agreement
    across hidden private fibers over the SAME outer `SharedCoord`. -/
theorem orchOverlapEqOfStackCompat
    {u : (i : OrchOpPatch) → (c : SharedCoord) → orchPatchFib i c → Server AsyncOrchSig}
    (compat : StackCompatOn defaultAsyncAtlas (companion (ColorMap.id OrchBlownSpecTree))
      (fun i => orchBlownColorMap (fun _ => PUnit.unit) (u i)))
    (i₁ i₂ : OrchOpPatch) (c : SharedCoord) (x₁ : orchPatchFib i₁ c) (x₂ : orchPatchFib i₂ c) :
    u i₁ c x₁ = u i₂ c x₂ := by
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
              have am2 := hetM2 c
              have hU : mapK2 c = PUnit.unit := rfl
              rw [hU] at am2
              have pm3 := unliftArrowMap am2 rfl rfl
              cases pm3 with
              | mk mapK3 hetM3 =>
                  have hEdge3 := PolyArrowMap.edge_eq (hetM3 (x₁, x₂))
                  have hL := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.fst hEdge3)).2) PUnit.unit
                  have hR := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd hEdge3)).2) PUnit.unit
                  have h1 : u i₁ c x₁ = mapK3 (x₁, x₂) := eq_of_heq (Sigma.mk.inj hL).2
                  have h2 : u i₂ c x₂ = mapK3 (x₁, x₂) := eq_of_heq (Sigma.mk.inj hR).2
                  exact h1.trans h2.symm

/- ## 3. Constructive `WellFounded Lex3Lt` & Complete `OrchSafetyCert` -/

private theorem nat_strong_ind {P : Nat → Prop}
    (step : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  have hAux : ∀ k m, m < k → P m := by
    intro k
    induction k with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
        intro m hm
        exact step m (fun j hj => ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hm)))
  exact hAux (n + 1) n (Nat.lt_succ_self n)

private theorem lex3Acc (a b c : Nat) : Acc Lex3Lt ⟨a, b, c⟩ := by
  revert b c
  refine nat_strong_ind (P := fun a => ∀ b c, Acc Lex3Lt ⟨a, b, c⟩) (fun a ihA => ?_) a
  intro b
  refine nat_strong_ind (P := fun b => ∀ c, Acc Lex3Lt ⟨a, b, c⟩) (fun b ihB => ?_) b
  intro c
  refine nat_strong_ind (P := fun c => Acc Lex3Lt ⟨a, b, c⟩) (fun c ihC => ?_) c
  refine Acc.intro _ fun ⟨a', b', c'⟩ hLt => ?_
  rcases hLt with hA | ⟨hAEq, hB | ⟨hBEq, hC⟩⟩
  · exact ihA a' hA b' c'
  · subst hAEq; exact ihB b' hB c'
  · subst hAEq; subst hBEq; exact ihC c' hC

/-- Pure constructive Lean 4 proof (zero Mathlib) that lexicographic `Lex3Lt` is Well-Founded. -/
theorem lex3Lt_wf : WellFounded Lex3Lt :=
  ⟨fun ⟨a, b, c⟩ => lex3Acc a b c⟩

private theorem orchWaitPath_rank_lt {u v : OrchLayer} (h : OrchWaitPath u v) :
    v.rank < u.rank := by
  induction h with
  | single hE => exact hE
  | step hE _ ih => exact Nat.lt_trans ih hE

private theorem mkDefaultAsyncWatchPlanAux_complete (ipcFlags : List Bool) :
    ∀ (nextId : Nat) (e : AsyncWatchEntry),
      e ∈ mkDefaultAsyncWatchPlanAux nextId ipcFlags → e.Complete := by
  induction ipcFlags with
  | nil => intro _ _ h; cases h
  | cons b rest ih =>
      intro nextId e hMem
      cases List.mem_cons.mp hMem with
      | inl hEq =>
          subst hEq
          exact ⟨rfl, fun hb => hb⟩
      | inr hTail => exact ih (nextId + 1) e hTail

private theorem rrSelectReadyAux_hits_offset (flags : List Bool) (n start : Nat)
    (hn : n = flags.length) :
    ∀ steps k, k < steps → steps ≤ n →
      flags[(start + (n - steps + k)) % n]? = some true →
      (rrSelectReadyAux flags n start steps).isSome = true
  | 0, _, hk, _, _ => by cases hk
  | step + 1, 0, _, _, hm => by
      have hOff : n - (step + 1) + 0 = n - (step + 1) := by omega
      rw [hOff] at hm
      simp [rrSelectReadyAux, hm]
  | step + 1, k + 1, hk, hle, hm => by
      simp only [rrSelectReadyAux]
      cases hm0 : flags[(start + (n - (step + 1))) % n]? with
      | none =>
          have hOff : n - (step + 1) + (k + 1) = n - step + k := by omega
          rw [hOff] at hm
          exact rrSelectReadyAux_hits_offset flags n start hn step k
            (Nat.lt_of_succ_lt_succ hk) (by omega) hm
      | some b =>
          cases b with
          | true => rfl
          | false =>
              have hOff : n - (step + 1) + (k + 1) = n - step + k := by omega
              rw [hOff] at hm
              exact rrSelectReadyAux_hits_offset flags n start hn step k
                (Nat.lt_of_succ_lt_succ hk) (by omega) hm

private theorem rrSelectReady_complete (cur : Nat) (flags : List Bool) (j : Nat)
    (hj : j < flags.length) (hReady : flags[j] = true) :
    (rrSelectReady cur flags).isSome = true := by
  have hPos : 0 < flags.length := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have hNe0 : (flags.length == 0) = false := by simp [Nat.ne_of_gt hPos]
  simp only [rrSelectReady, hNe0, Bool.false_eq_true, ↓reduceIte]
  let n := flags.length
  let s := cur % n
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
  apply rrSelectReadyAux_hits_offset flags n s rfl n k hkLt (Nat.le_refl n)
  rw [hMod, List.getElem?_eq_getElem hj, hReady]

private theorem rrSelectReady_immediate_at_cursor (flags : List Bool) (j : Nat)
    (hj : j < flags.length) (hReady : flags[j] = true) :
    rrSelectReady j flags = some (j, (j + 1) % flags.length) := by
  cases hLen : flags.length with
  | zero => omega
  | succ m =>
      have hMod : j % (m + 1) = j := Nat.mod_eq_of_lt (hLen ▸ hj)
      have hSub : m + 1 - (m + 1) = 0 := Nat.sub_self _
      have hIdx : (j % (m + 1) + (m + 1 - (m + 1))) % (m + 1) = j := by
        rw [hSub, Nat.add_zero, hMod, hMod]
      have hGet : flags[j]? = some true := by
        rw [List.getElem?_eq_getElem hj, hReady]
      simp only [rrSelectReady, hLen, rrSelectReadyAux, hIdx, hGet]
      rfl

/-- Complete constructive `OrchSafetyCert` for `DefaultAsync` discharging all 9 safety obligations. -/
def defaultAsyncSafetyCert : OrchSafetyCert defaultAsyncLiftSpec defaultAsyncDerived where
  slotCtrlConserved := fun a => orchBase_slot_ctrl_conserved a.1
  waitGraphAcyclic :=
    ⟨fun u hP => Nat.lt_irrefl u.rank (orchWaitPath_rank_lt hP),
     fun v hE => Nat.not_lt_zero v.rank hE⟩
  leafSlotDeadlockFree := fun maxSlots waitParents hPos => by
    refine ⟨rfl, ?_⟩
    simp only [LeafSlotPool.canAdmitLeaf, decide_eq_true_eq]
    omega
  mkWatchPlan := mkDefaultAsyncWatchPlan
  pollCoverageSound := fun ipcFlags e hMem =>
    mkDefaultAsyncWatchPlanAux_complete ipcFlags 0 e hMem
  deadlineMonotonic := fun now₁ now₂ dl hLe => by
    by_cases h1 : dl > now₁ <;> by_cases h2 : dl > now₂ <;>
      simp [monotonicRemMs, h1, h2] <;> omega
  stallBreakerBounded := fun m cnt hLe hLim => by
    simp [stepStallMonitor, Nat.not_lt.mpr hLe, hLim]
  noRefutedSnapCycle := fun refuted snap hMem => by
    simp [admitSpecSnap, hMem]
  revisionRankWellFounded := lex3Lt_wf
  rrNoStarvation := ⟨rrSelectReady_complete, rrSelectReady_immediate_at_cursor⟩

/- ## 4. Positive `VirtualCell` Soundness & 3 Dialectica `: False` Anti-Vacuity Refutations -/

/-- Abstract Boolean boundary shapes matching `OrchBase` hyperedges. -/
inductive OrchBoolBnd where
  | empty
  | unit   (b : Bool)
  | pair   (b₁ b₂ : Bool)
  | triple (b₁ b₂ b₃ : Bool)
  | quad   (b₁ b₂ b₃ b₄ : Bool)
  deriving Repr, DecidableEq, Inhabited

def OrchBoolBnd.toBoundary : OrchBoolBnd → Boundary.{0, 0} Bool
  | .empty            => Boundary.empty
  | .unit b           => Boundary.unit b
  | .pair b₁ b₂       => Boundary.pair b₁ b₂
  | .triple b₁ b₂ b₃  => tripleOrchBnd b₁ b₂ b₃
  | .quad b₁ b₂ b₃ b₄ => quadOrchBnd b₁ b₂ b₃ b₄

def OrchBoolBnd.hasToken : OrchBoolBnd → Bool
  | .empty            => false
  | .unit b           => b
  | .pair b₁ b₂       => b₁ || b₂
  | .triple b₁ b₂ b₃  => b₁ || b₂ || b₃
  | .quad b₁ b₂ b₃ b₄ => b₁ || b₂ || b₃ || b₄

def projSlotCtrl : ColorMap.{0, 0} OrchBaseTree BoolTree :=
  .color OrchPort.isSlotOrCtrl (fun p => .point p p.isSlotOrCtrl)

def orchBasePro : Proarrow.{0, 0} OrchBaseTree OrchBaseTree :=
  .mk OrchGen (fun g => .base g.edge)

def slotCtrlConservingPro : Proarrow.{0, 0} BoolTree BoolTree :=
  .mk { p : OrchBoolBnd × OrchBoolBnd // p.1.hasToken = p.2.hasToken }
    (fun ⟨⟨a, b⟩, _⟩ => .base (a.toBoundary, b.toBoundary))

private def orchGenBoolPair : OrchGen → { p : OrchBoolBnd × OrchBoolBnd // p.1.hasToken = p.2.hasToken }
  | .spawnGen       => ⟨(.triple false true false, .triple false true false), rfl⟩
  | .waitInspectGen => ⟨(.triple false true false, .triple false true false), rfl⟩
  | .waitSettleGen  => ⟨(.triple false true false, .quad false true false false), rfl⟩
  | .abortGen       => ⟨(.triple false true false, .triple false true false), rfl⟩
  | .harvestGen     => ⟨(.triple false false false, .pair false false), rfl⟩

/-- Positive abstract-interpretation `VirtualCell`: all 5 legal `OrchGen` arrows project into `slotCtrlConservingPro`. -/
def orchBase_sound :
    VirtualCell projSlotCtrl projSlotCtrl (.single orchBasePro) slotCtrlConservingPro :=
  .mk orchGenBoolPair fun
    | .spawnGen =>
        .baseOfEq _ _ (Prod.ext
          (Sigma.ext rfl (heq_of_eq (funext fun | .inl ⟨false⟩ => rfl | .inl ⟨true⟩ => rfl | .inr .unit => rfl)))
          (Sigma.ext rfl (heq_of_eq (funext fun | .inl ⟨false⟩ => rfl | .inl ⟨true⟩ => rfl | .inr .unit => rfl))))
    | .waitInspectGen =>
        .baseOfEq _ _ (Prod.ext
          (Sigma.ext rfl (heq_of_eq (funext fun | .inl ⟨false⟩ => rfl | .inl ⟨true⟩ => rfl | .inr .unit => rfl)))
          (Sigma.ext rfl (heq_of_eq (funext fun | .inl ⟨false⟩ => rfl | .inl ⟨true⟩ => rfl | .inr .unit => rfl))))
    | .waitSettleGen =>
        .baseOfEq _ _ (Prod.ext
          (Sigma.ext rfl (heq_of_eq (funext fun | .inl ⟨false⟩ => rfl | .inl ⟨true⟩ => rfl | .inr .unit => rfl)))
          (Sigma.ext rfl (heq_of_eq (funext fun | .inl ⟨false⟩ => rfl | .inl ⟨true⟩ => rfl | .inr ⟨false⟩ => rfl | .inr ⟨true⟩ => rfl))))
    | .abortGen =>
        .baseOfEq _ _ (Prod.ext
          (Sigma.ext rfl (heq_of_eq (funext fun | .inl ⟨false⟩ => rfl | .inl ⟨true⟩ => rfl | .inr .unit => rfl)))
          (Sigma.ext rfl (heq_of_eq (funext fun | .inl ⟨false⟩ => rfl | .inl ⟨true⟩ => rfl | .inr .unit => rfl))))
    | .harvestGen =>
        .baseOfEq _ _ (Prod.ext
          (Sigma.ext rfl (heq_of_eq (funext fun | .inl ⟨false⟩ => rfl | .inl ⟨true⟩ => rfl | .inr .unit => rfl)))
          (Sigma.ext rfl (heq_of_eq (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl))))

/-- Hypothetical leaky arrow dropping an active `.childCtrl` handle into empty output `()`. -/
def leakyChildCtrlPro : Proarrow.{0, 0} OrchBaseTree OrchBaseTree :=
  .mk PUnit (fun _ => .base (Boundary.unit .childCtrl, Boundary.empty))

private def BoolHasTrue (b : Boundary.{0, 0} Bool) : Prop :=
  ∃ i : b.1, b.2 i = true

private theorem orchBoolBnd_hasToken_of_true : (x : OrchBoolBnd) → BoolHasTrue x.toBoundary → x.hasToken = true
  | .empty, ⟨e, _⟩ => PEmpty.elim e
  | .unit _, ⟨_, h⟩ => h
  | .pair _ _, ⟨⟨false⟩, h⟩ => by change _ = true at h; simp [OrchBoolBnd.hasToken, OrchBoolBnd.toBoundary, Boundary.pair] at h ⊢; exact Or.inl h
  | .pair _ _, ⟨⟨true⟩, h⟩ => by simp [OrchBoolBnd.hasToken, OrchBoolBnd.toBoundary, Boundary.pair] at h ⊢; exact Or.inr h
  | .triple _ _ _, ⟨.inl ⟨false⟩, h⟩ => by simp [OrchBoolBnd.hasToken, OrchBoolBnd.toBoundary, tripleOrchBnd, parallelBoundary, Boundary.pair, Boundary.unit] at h ⊢; exact Or.inl (Or.inl h)
  | .triple _ _ _, ⟨.inl ⟨true⟩, h⟩ => by simp [OrchBoolBnd.hasToken, OrchBoolBnd.toBoundary, tripleOrchBnd, parallelBoundary, Boundary.pair, Boundary.unit] at h ⊢; exact Or.inl (Or.inr h)
  | .triple _ _ _, ⟨.inr .unit, h⟩ => by simp [OrchBoolBnd.hasToken, OrchBoolBnd.toBoundary, tripleOrchBnd, parallelBoundary, Boundary.pair, Boundary.unit] at h ⊢; exact Or.inr h
  | .quad _ _ _ _, ⟨.inl ⟨false⟩, h⟩ => by simp [OrchBoolBnd.hasToken, OrchBoolBnd.toBoundary, quadOrchBnd, parallelBoundary, Boundary.pair] at h ⊢; exact Or.inl (Or.inl (Or.inl h))
  | .quad _ _ _ _, ⟨.inl ⟨true⟩, h⟩ => by simp [OrchBoolBnd.hasToken, OrchBoolBnd.toBoundary, quadOrchBnd, parallelBoundary, Boundary.pair] at h ⊢; exact Or.inl (Or.inl (Or.inr h))
  | .quad _ _ _ _, ⟨.inr ⟨false⟩, h⟩ => by simp [OrchBoolBnd.hasToken, OrchBoolBnd.toBoundary, quadOrchBnd, parallelBoundary, Boundary.pair] at h ⊢; exact Or.inl (Or.inr h)
  | .quad _ _ _ _, ⟨.inr ⟨true⟩, h⟩ => by simp [OrchBoolBnd.hasToken, OrchBoolBnd.toBoundary, quadOrchBnd, parallelBoundary, Boundary.pair] at h ⊢; exact Or.inr h

private theorem orchBoolBnd_true_of_hasToken : (x : OrchBoolBnd) → x.hasToken = true → BoolHasTrue x.toBoundary
  | .empty, h => Bool.noConfusion h
  | .unit b, h => ⟨PUnit.unit, h⟩
  | .pair b₁ b₂, h => by
      cases b₁ with
      | true => exact ⟨⟨false⟩, rfl⟩
      | false =>
          cases b₂ with
          | true => exact ⟨⟨true⟩, rfl⟩
          | false => exact Bool.noConfusion h
  | .triple b₁ b₂ b₃, h => by
      cases b₁ with
      | true => exact ⟨.inl ⟨false⟩, rfl⟩
      | false =>
          cases b₂ with
          | true => exact ⟨.inl ⟨true⟩, rfl⟩
          | false =>
              cases b₃ with
              | true => exact ⟨.inr .unit, rfl⟩
              | false => exact Bool.noConfusion h
  | .quad b₁ b₂ b₃ b₄, h => by
      cases b₁ with
      | true => exact ⟨.inl ⟨false⟩, rfl⟩
      | false =>
          cases b₂ with
          | true => exact ⟨.inl ⟨true⟩, rfl⟩
          | false =>
              cases b₃ with
              | true => exact ⟨.inr ⟨false⟩, rfl⟩
              | false =>
                  cases b₄ with
                  | true => exact ⟨.inr ⟨true⟩, rfl⟩
                  | false => exact Bool.noConfusion h

/-- **Dialectica Refutation 1**: a hypothetical leaky arrow `(.childCtrl) → ()` cannot project
    into `slotCtrlConservingPro` (`VirtualCell ... → False`). -/
theorem refute_leak_childCtrl :
    VirtualCell projSlotCtrl projSlotCtrl (.single leakyChildCtrlPro) slotCtrlConservingPro → False := by
  intro ⟨mapK, hetM⟩
  have hEdge := PolyArrowMap.edge_eq (hetM PUnit.unit)
  rcases hK : mapK PUnit.unit with ⟨⟨a, b⟩, hTok⟩
  rw [hK] at hEdge
  have hIn : Boundary.map OrchPort.isSlotOrCtrl (Boundary.unit .childCtrl) = a.toBoundary :=
    congrArg Prod.fst hEdge
  have hOut : Boundary.map OrchPort.isSlotOrCtrl Boundary.empty = b.toBoundary :=
    congrArg Prod.snd hEdge
  have hSrcTrue : BoolHasTrue (Boundary.map OrchPort.isSlotOrCtrl (Boundary.unit .childCtrl)) :=
    ⟨PUnit.unit, rfl⟩
  have hATrue : BoolHasTrue a.toBoundary := hIn ▸ hSrcTrue
  have hATok : a.hasToken = true := orchBoolBnd_hasToken_of_true a hATrue
  have hBTok : b.hasToken = true := hTok.symm.trans hATok
  have hBTrue : BoolHasTrue b.toBoundary := orchBoolBnd_true_of_hasToken b hBTok
  have hEmptyTrue : BoolHasTrue (Boundary.map OrchPort.isSlotOrCtrl Boundary.empty) :=
    hOut.symm ▸ hBTrue
  rcases hEmptyTrue with ⟨e, _⟩
  exact PEmpty.elim e

/-- **Dialectica Refutation 2**: a previously refuted `snapHash` can never pass `admitSpecSnap`. -/
theorem refute_redispatch_refuted_snap (refuted : RefutedSnapSet) (snap : Bytes) :
    snap ∈ refuted ∧ admitSpecSnap refuted snap = true → False := by
  rintro ⟨hMem, hAdm⟩
  have hFalse : admitSpecSnap refuted snap = false :=
    defaultAsyncSafetyCert.noRefutedSnapCycle refuted snap hMem
  rw [hFalse] at hAdm
  exact Bool.noConfusion hAdm

/-- **Dialectica Refutation 3**: no revision transition can self-loop at the same `Lex3Rank`. -/
theorem refute_lex3_self_loop (r : Lex3Rank) : Lex3Lt r r → False := by
  rintro (hA | ⟨_, hB | ⟨_, hC⟩⟩)
  · exact Nat.lt_irrefl r.remBlueprintRevs hA
  · exact Nat.lt_irrefl r.remAtlasGlueRetries hB
  · exact Nat.lt_irrefl r.remLeafAttempts hC

end LojitaSys.Orch.DefaultAsync.Proofs
