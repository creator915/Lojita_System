import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaSys.Scope.Base

namespace LojitaSys.Scope.Proofs
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaSys.Scope.Base

/- ## 1. Port Isomorphism Suite & Valid Chain Combinators -/

def ScopePortIso.refl (b : Boundary.{0, 0} ScopeColor) : ScopePortIso b b where
  bij   := Bij.refl b.1
  ports := fun _ => rfl

def ScopePortIso.symm {b₁ b₂ : Boundary.{0, 0} ScopeColor} (iso : ScopePortIso b₁ b₂) :
    ScopePortIso b₂ b₁ where
  bij   := iso.bij.symm
  ports := fun j =>
    ((congrArg b₂.2 (iso.bij.apply_symm_apply j)).symm).trans (iso.ports (iso.bij.symm j)).symm

def ScopePortIso.trans {b₁ b₂ b₃ : Boundary.{0, 0} ScopeColor}
    (iso₁ : ScopePortIso b₁ b₂) (iso₂ : ScopePortIso b₂ b₃) : ScopePortIso b₁ b₃ where
  bij   := iso₁.bij.trans iso₂.bij
  ports := fun i => (iso₁.ports i).trans (iso₂.ports (iso₁.bij i))

def ScopePortIso.parCongr {b₁ b₁' b₂ b₂' : Boundary.{0, 0} ScopeColor}
    (iso₁ : ScopePortIso b₁ b₁') (iso₂ : ScopePortIso b₂ b₂') :
    ScopePortIso (parallelBoundary b₁ b₂) (parallelBoundary b₁' b₂') where
  bij   := Bij.sumCongr iso₁.bij iso₂.bij
  ports
    | .inl i => iso₁.ports i
    | .inr j => iso₂.ports j

def ScopePortIso.pairToPar (x y : ScopeColor) :
    ScopePortIso (Boundary.pair x y) (parallelBoundary (Boundary.unit x) (Boundary.unit y)) where
  bij :=
    { toFun     := fun | ⟨false⟩ => .inl .unit | ⟨true⟩ => .inr .unit
      invFun    := fun | .inl _  => ⟨false⟩    | .inr _ => ⟨true⟩
      left_inv  := fun | ⟨false⟩ => rfl        | ⟨true⟩ => rfl
      right_inv := fun | .inl _  => rfl        | .inr _ => rfl }
  ports := fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl

def ScopePortIso.parUnitRight (b : Boundary.{0, 0} ScopeColor) :
    ScopePortIso (parallelBoundary b Boundary.empty) b where
  bij :=
    { toFun     := fun | .inl i => i | .inr e => PEmpty.elim e
      invFun    := Sum.inl
      left_inv  := fun | .inl _ => rfl | .inr e => PEmpty.elim e
      right_inv := fun _ => rfl }
  ports := fun | .inl _ => rfl | .inr e => PEmpty.elim e

def ScopePortIso.parSwap (b₁ b₂ : Boundary.{0, 0} ScopeColor) :
    ScopePortIso (parallelBoundary b₁ b₂) (parallelBoundary b₂ b₁) where
  bij :=
    { toFun     := fun | .inl i => .inr i | .inr j => .inl j
      invFun    := fun | .inl j => .inr j | .inr i => .inl i
      left_inv  := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | .inl _ => rfl | .inr _ => rfl }
  ports := fun | .inl _ => rfl | .inr _ => rfl

def ScopePortIso.parAssoc (b₁ b₂ b₃ : Boundary.{0, 0} ScopeColor) :
    ScopePortIso (parallelBoundary (parallelBoundary b₁ b₂) b₃)
                 (parallelBoundary b₁ (parallelBoundary b₂ b₃)) where
  bij :=
    { toFun     := fun | .inl (.inl i) => .inl i | .inl (.inr j) => .inr (.inl j) | .inr k => .inr (.inr k)
      invFun    := fun | .inl i => .inl (.inl i) | .inr (.inl j) => .inl (.inr j) | .inr (.inr k) => .inr k
      left_inv  := fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl
      right_inv := fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
  ports := fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl

theorem ScopeValidChain.single {P : Proarrow.{0, 0} ScopeTree ScopeTree} (h : ScopeValidStep P) :
    ScopeValidChain (.single P) :=
  .cons h .nil

theorem ScopeValidChain.append {ch₁ ch₂ : ProChain.{0, 0} ScopeTree ScopeTree}
    (h₁ : ScopeValidChain ch₁) (h₂ : ScopeValidChain ch₂) :
    ScopeValidChain (ch₁.append ch₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hP _ ih => exact .cons hP ih

/- ## 2. Generator-Level Conservation Laws & `LiftSpec` Inheritance -/

private def emptyBij {α β : Type} (hA : α → False) (hB : β → False) : Bij α β where
  toFun     := fun a => False.elim (hA a)
  invFun    := fun b => False.elim (hB b)
  left_inv  := fun a => False.elim (hA a)
  right_inv := fun b => False.elim (hB b)

theorem ScopeOp.edge_conservesSpec (op : ScopeOp) :
    Nonempty (Bij (SpecPorts op.edge.1) (SpecPorts op.edge.2)) := by
  cases op with
  | inspectSpec => exact ⟨Bij.refl _⟩
  | editObjSrc =>
    exact ⟨emptyBij (fun ⟨_, h⟩ => Bool.noConfusion h) (fun ⟨_, h⟩ => Bool.noConfusion h)⟩
  | runWorkbench =>
    exact ⟨emptyBij (fun ⟨⟨b⟩, h⟩ => by cases b <;> cases h) (fun ⟨⟨b⟩, h⟩ => by cases b <;> cases h)⟩
  | checkAgainstSpec =>
    refine ⟨{
      toFun := fun ⟨⟨b⟩, h⟩ => match b, h with | false, _ => ⟨⟨false⟩, rfl⟩
      invFun := fun ⟨⟨b⟩, h⟩ => match b, h with | false, _ => ⟨⟨false⟩, rfl⟩
      left_inv := fun ⟨⟨b⟩, h⟩ => match b, h with | false, _ => rfl
      right_inv := fun ⟨⟨b⟩, h⟩ => match b, h with | false, _ => rfl
    }⟩
  | forkSealed =>
    exact ⟨emptyBij (fun ⟨_, h⟩ => Bool.noConfusion h) (fun ⟨⟨b⟩, h⟩ => by cases b <;> cases h)⟩
  | dropSealed =>
    exact ⟨emptyBij (fun ⟨_, h⟩ => Bool.noConfusion h) (fun ⟨e, _⟩ => PEmpty.elim e)⟩
  | parentDeploy =>
    exact ⟨emptyBij (fun ⟨⟨b⟩, h⟩ => by cases b <;> cases h) (fun ⟨_, h⟩ => Bool.noConfusion h)⟩

theorem ScopeOp.edge_noMintSealed (op : ScopeOp) :
    Nonempty (SealAuthPorts op.edge.2) → Nonempty (SealAuthPorts op.edge.1) := by
  cases op with
  | inspectSpec      => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩
  | editObjSrc       => rintro ⟨⟨_, h⟩⟩; cases h
  | runWorkbench     => rintro ⟨⟨⟨b⟩, h⟩⟩; cases b <;> cases h
  | checkAgainstSpec => intro _; exact ⟨⟨⟨false⟩, rfl⟩⟩
  | forkSealed       => intro _; exact ⟨⟨PUnit.unit, rfl⟩⟩
  | dropSealed       => rintro ⟨⟨e, _⟩⟩; exact PEmpty.elim e
  | parentDeploy     => rintro ⟨⟨_, h⟩⟩; cases h

theorem ScopeOp.edge_conservesParentExec (op : ScopeOp) :
    Nonempty (Bij (ParentExecPorts op.edge.1) (ParentExecPorts op.edge.2)) := by
  cases op with
  | inspectSpec =>
    exact ⟨emptyBij (fun ⟨_, h⟩ => Bool.noConfusion h) (fun ⟨_, h⟩ => Bool.noConfusion h)⟩
  | editObjSrc =>
    exact ⟨emptyBij (fun ⟨_, h⟩ => Bool.noConfusion h) (fun ⟨_, h⟩ => Bool.noConfusion h)⟩
  | runWorkbench =>
    exact ⟨emptyBij (fun ⟨⟨b⟩, h⟩ => by cases b <;> cases h) (fun ⟨⟨b⟩, h⟩ => by cases b <;> cases h)⟩
  | checkAgainstSpec =>
    exact ⟨emptyBij (fun ⟨⟨b⟩, h⟩ => by cases b <;> cases h) (fun ⟨⟨b⟩, h⟩ => by cases b <;> cases h)⟩
  | forkSealed =>
    exact ⟨emptyBij (fun ⟨_, h⟩ => Bool.noConfusion h) (fun ⟨⟨b⟩, h⟩ => by cases b <;> cases h)⟩
  | dropSealed =>
    exact ⟨emptyBij (fun ⟨_, h⟩ => Bool.noConfusion h) (fun ⟨e, _⟩ => PEmpty.elim e)⟩
  | parentDeploy =>
    refine ⟨{
      toFun := fun ⟨⟨b⟩, h⟩ => match b, h with | false, _ => ⟨PUnit.unit, rfl⟩
      invFun := fun ⟨_, _⟩ => ⟨⟨false⟩, rfl⟩
      left_inv := fun ⟨⟨b⟩, h⟩ => match b, h with | false, _ => rfl
      right_inv := fun ⟨u, _⟩ => by cases u; rfl
    }⟩

/-- Iterated fibration inheritance: any `ScopeBase.lift spec` inherits all 3 base conservation laws. -/
theorem ScopeBase.lift_arrow_laws (spec : LiftSpec.{0, 0} ScopeBase)
    (a : (ScopeBase.lift spec).ArrowIdx) :
    Nonempty (Bij (SpecPorts ((ScopeBase.lift spec).arrowEdge a).1)
                  (SpecPorts ((ScopeBase.lift spec).arrowEdge a).2)) ∧
    (Nonempty (SealAuthPorts ((ScopeBase.lift spec).arrowEdge a).2) →
     Nonempty (SealAuthPorts ((ScopeBase.lift spec).arrowEdge a).1)) ∧
    Nonempty (Bij (ParentExecPorts ((ScopeBase.lift spec).arrowEdge a).1)
                  (ParentExecPorts ((ScopeBase.lift spec).arrowEdge a).2)) :=
  ⟨ScopeOp.edge_conservesSpec a.1, ScopeOp.edge_noMintSealed a.1, ScopeOp.edge_conservesParentExec a.1⟩

/-- Base projection inheritance for `ScopeBase.lift spec`. -/
theorem ScopeBase.lift_baseProjection_laws (spec : LiftSpec.{0, 0} ScopeBase)
    (a : (ScopeBase.lift spec).baseProjection.ArrowIdx) :
    Nonempty (Bij (SpecPorts ((ScopeBase.lift spec).baseProjection.arrowEdge a).1)
                  (SpecPorts ((ScopeBase.lift spec).baseProjection.arrowEdge a).2)) ∧
    (Nonempty (SealAuthPorts ((ScopeBase.lift spec).baseProjection.arrowEdge a).2) →
     Nonempty (SealAuthPorts ((ScopeBase.lift spec).baseProjection.arrowEdge a).1)) ∧
    Nonempty (Bij (ParentExecPorts ((ScopeBase.lift spec).baseProjection.arrowEdge a).1)
                  (ParentExecPorts ((ScopeBase.lift spec).baseProjection.arrowEdge a).2)) :=
  ⟨ScopeOp.edge_conservesSpec a.1, ScopeOp.edge_noMintSealed a.1, ScopeOp.edge_conservesParentExec a.1⟩

/- ## 3. Three `VirtualCell` Abstract Interpretations onto `BoolTree` -/

def ProConservesSpec : Proarrow.{0, 0} ScopeTree ScopeTree → Prop
  | .mk _ het => ∀ k, ArrowConservesSpec (het k)

def ProNoMintSealed : Proarrow.{0, 0} ScopeTree ScopeTree → Prop
  | .mk _ het => ∀ k, ArrowNoMintSealed (het k)

def ProConservesParentExec : Proarrow.{0, 0} ScopeTree ScopeTree → Prop
  | .mk _ het => ∀ k, ArrowConservesParentExec (het k)

def ScopeProIsBase : Proarrow.{0, 0} ScopeTree ScopeTree → Prop
  | .mk _ het => ∀ k, (het k).isLifted = false

private def specParallelEquiv (b₁ b₂ : Boundary.{0, 0} ScopeColor) :
    Bij (SpecPorts (parallelBoundary b₁ b₂)) (SpecPorts b₁ ⊕ SpecPorts b₂) where
  toFun     | ⟨.inl i, h⟩ => .inl ⟨i, h⟩ | ⟨.inr j, h⟩ => .inr ⟨j, h⟩
  invFun    | .inl ⟨i, h⟩ => ⟨.inl i, h⟩ | .inr ⟨j, h⟩ => ⟨.inr j, h⟩
  left_inv  | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
  right_inv | .inl ⟨_, _⟩ => rfl | .inr ⟨_, _⟩ => rfl

private def execParallelEquiv (b₁ b₂ : Boundary.{0, 0} ScopeColor) :
    Bij (ParentExecPorts (parallelBoundary b₁ b₂)) (ParentExecPorts b₁ ⊕ ParentExecPorts b₂) where
  toFun     | ⟨.inl i, h⟩ => .inl ⟨i, h⟩ | ⟨.inr j, h⟩ => .inr ⟨j, h⟩
  invFun    | .inl ⟨i, h⟩ => ⟨.inl i, h⟩ | .inr ⟨j, h⟩ => ⟨.inr j, h⟩
  left_inv  | ⟨.inl _, _⟩ => rfl | ⟨.inr _, _⟩ => rfl
  right_inv | .inl ⟨_, _⟩ => rfl | .inr ⟨_, _⟩ => rfl

private theorem nonempty_sealAuth_parallel {b₁ b₂ : Boundary.{0, 0} ScopeColor} :
    Nonempty (SealAuthPorts (parallelBoundary b₁ b₂)) ↔
      Nonempty (SealAuthPorts b₁) ∨ Nonempty (SealAuthPorts b₂) := by
  constructor
  · rintro ⟨⟨x, hx⟩⟩
    cases x with
    | inl i => exact .inl ⟨⟨i, hx⟩⟩
    | inr j => exact .inr ⟨⟨j, hx⟩⟩
  · rintro (⟨⟨i, hi⟩⟩ | ⟨⟨j, hj⟩⟩)
    · exact ⟨⟨.inl i, hi⟩⟩
    · exact ⟨⟨.inr j, hj⟩⟩

private theorem validStep_conservesSpec {P : Proarrow.{0, 0} ScopeTree ScopeTree}
    (h : ScopeValidStep P) : ProConservesSpec P := by
  induction h with
  | base => intro op; exact ScopeOp.edge_conservesSpec op
  | id => intro _; exact ⟨Bij.refl _⟩
  | @reindex b₁ b₂ iso =>
    intro _
    exact ⟨{
      toFun := fun ⟨i, hi⟩ => ⟨iso.bij i, (congrArg isSpecRo (iso.ports i)).symm.trans hi⟩
      invFun := fun ⟨j, hj⟩ =>
        ⟨iso.bij.symm j,
          (congrArg isSpecRo (iso.ports (iso.bij.symm j))).trans
            ((congrArg (fun x => isSpecRo (b₂.2 x)) (iso.bij.apply_symm_apply j)).trans hj)⟩
      left_inv := fun ⟨i, _⟩ => Subtype.ext (iso.bij.left_inv i)
      right_inv := fun ⟨j, _⟩ => Subtype.ext (iso.bij.right_inv j)
    }⟩
  | @frame ctx Q _ ih =>
    cases Q with
    | mk _ het =>
      intro k
      rcases ih k with ⟨e⟩
      exact ⟨(specParallelEquiv ctx (het k).edge.1)
        |>.trans (Bij.sumCongr (Bij.refl _) e)
        |>.trans (specParallelEquiv ctx (het k).edge.2).symm⟩

private theorem validStep_noMintSealed {P : Proarrow.{0, 0} ScopeTree ScopeTree}
    (h : ScopeValidStep P) : ProNoMintSealed P := by
  induction h with
  | base => intro op; exact ScopeOp.edge_noMintSealed op
  | id => intro _ hx; exact hx
  | @reindex b₁ b₂ iso =>
    intro _
    rintro ⟨⟨j, hj⟩⟩
    have hEq := iso.ports (iso.bij.symm j)
    have hBack := congrArg (fun x => hasSealAuth (b₂.2 x)) (iso.bij.apply_symm_apply j)
    exact ⟨⟨iso.bij.symm j, (congrArg hasSealAuth hEq).trans (hBack.trans hj)⟩⟩
  | @frame ctx Q _ ih =>
    cases Q with
    | mk _ het =>
      intro k hOut
      have hOr := (nonempty_sealAuth_parallel (b₁ := ctx) (b₂ := (het k).edge.2)).mp hOut
      apply (nonempty_sealAuth_parallel (b₁ := ctx) (b₂ := (het k).edge.1)).mpr
      rcases hOr with hCtx | hQ
      · exact .inl hCtx
      · exact .inr (ih k hQ)

private theorem validStep_conservesParentExec {P : Proarrow.{0, 0} ScopeTree ScopeTree}
    (h : ScopeValidStep P) : ProConservesParentExec P := by
  induction h with
  | base => intro op; exact ScopeOp.edge_conservesParentExec op
  | id => intro _; exact ⟨Bij.refl _⟩
  | @reindex b₁ b₂ iso =>
    intro _
    exact ⟨{
      toFun := fun ⟨i, hi⟩ => ⟨iso.bij i, (congrArg isParentExec (iso.ports i)).symm.trans hi⟩
      invFun := fun ⟨j, hj⟩ =>
        ⟨iso.bij.symm j,
          (congrArg isParentExec (iso.ports (iso.bij.symm j))).trans
            ((congrArg (fun x => isParentExec (b₂.2 x)) (iso.bij.apply_symm_apply j)).trans hj)⟩
      left_inv := fun ⟨i, _⟩ => Subtype.ext (iso.bij.left_inv i)
      right_inv := fun ⟨j, _⟩ => Subtype.ext (iso.bij.right_inv j)
    }⟩
  | @frame ctx Q _ ih =>
    cases Q with
    | mk _ het =>
      intro k
      rcases ih k with ⟨e⟩
      exact ⟨(execParallelEquiv ctx (het k).edge.1)
        |>.trans (Bij.sumCongr (Bij.refl _) e)
        |>.trans (execParallelEquiv ctx (het k).edge.2).symm⟩

private theorem composeArrow_conservesSpec
    (a₁ a₂ : PolyArrow ScopeTree.subColor ScopeTree.subColor) (comp : Composable a₁ a₂)
    (h₁ : ArrowConservesSpec a₁) (h₂ : ArrowConservesSpec a₂) :
    ArrowConservesSpec (composeArrow a₁ a₂ comp) := by
  rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
  cases a₁ with
  | base eA =>
    cases a₂ with
    | base eB =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      cases eA; cases eB
      dsimp only [PolyArrow.edge] at hMid e₁ e₂
      cases hMid; exact ⟨e₁.trans e₂⟩
    | lifted _ _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
  | lifted eA _ =>
    cases a₂ with
    | base _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
    | lifted eB _ =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      cases eA; cases eB
      dsimp only [PolyArrow.edge] at hMid e₁ e₂
      cases hMid; exact ⟨e₁.trans e₂⟩

private theorem composeArrow_noMintSealed
    (a₁ a₂ : PolyArrow ScopeTree.subColor ScopeTree.subColor) (comp : Composable a₁ a₂)
    (h₁ : ArrowNoMintSealed a₁) (h₂ : ArrowNoMintSealed a₂) :
    ArrowNoMintSealed (composeArrow a₁ a₂ comp) := by
  cases a₁ with
  | base eA =>
    cases a₂ with
    | base eB =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      cases eA; cases eB
      dsimp only [PolyArrow.edge] at hMid h₁ h₂
      cases hMid; exact fun hOut => h₁ (h₂ hOut)
    | lifted _ _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
  | lifted _ _ =>
    cases a₂ with
    | base _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
    | lifted _ _ =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      dsimp only [ArrowNoMintSealed, composeArrow, PolyArrow.edge] at hMid h₁ h₂ ⊢
      rw [hMid] at h₁
      exact fun hOut => h₁ (h₂ hOut)

private theorem composeArrow_conservesParentExec
    (a₁ a₂ : PolyArrow ScopeTree.subColor ScopeTree.subColor) (comp : Composable a₁ a₂)
    (h₁ : ArrowConservesParentExec a₁) (h₂ : ArrowConservesParentExec a₂) :
    ArrowConservesParentExec (composeArrow a₁ a₂ comp) := by
  rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
  cases a₁ with
  | base eA =>
    cases a₂ with
    | base eB =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      cases eA; cases eB
      dsimp only [PolyArrow.edge] at hMid e₁ e₂
      cases hMid; exact ⟨e₁.trans e₂⟩
    | lifted _ _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
  | lifted eA _ =>
    cases a₂ with
    | base _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
    | lifted eB _ =>
      rcases comp with ⟨⟨⟨_, hMid⟩⟩⟩
      cases eA; cases eB
      dsimp only [PolyArrow.edge] at hMid e₁ e₂
      cases hMid; exact ⟨e₁.trans e₂⟩

private theorem vcompProf_conservesSpec {P₁ P₂ : Proarrow.{0, 0} ScopeTree ScopeTree}
    (h₁ : ProConservesSpec P₁) (h₂ : ProConservesSpec P₂) :
    ProConservesSpec (vcompProf P₁ P₂) := by
  cases P₁ with | mk _ het₁ =>
  cases P₂ with | mk _ het₂ =>
  rintro ⟨k₁, k₂, comp⟩
  exact composeArrow_conservesSpec (het₁ k₁) (het₂ k₂) comp (h₁ k₁) (h₂ k₂)

private theorem vcompProf_noMintSealed {P₁ P₂ : Proarrow.{0, 0} ScopeTree ScopeTree}
    (h₁ : ProNoMintSealed P₁) (h₂ : ProNoMintSealed P₂) :
    ProNoMintSealed (vcompProf P₁ P₂) := by
  cases P₁ with | mk _ het₁ =>
  cases P₂ with | mk _ het₂ =>
  rintro ⟨k₁, k₂, comp⟩
  exact composeArrow_noMintSealed (het₁ k₁) (het₂ k₂) comp (h₁ k₁) (h₂ k₂)

private theorem vcompProf_conservesParentExec {P₁ P₂ : Proarrow.{0, 0} ScopeTree ScopeTree}
    (h₁ : ProConservesParentExec P₁) (h₂ : ProConservesParentExec P₂) :
    ProConservesParentExec (vcompProf P₁ P₂) := by
  cases P₁ with | mk _ het₁ =>
  cases P₂ with | mk _ het₂ =>
  rintro ⟨k₁, k₂, comp⟩
  exact composeArrow_conservesParentExec (het₁ k₁) (het₂ k₂) comp (h₁ k₁) (h₂ k₂)

private theorem evalAux_conservesSpec {rest : ProChain.{0, 0} ScopeTree ScopeTree}
    (hRest : ScopeValidChain rest) :
    ∀ {P : Proarrow.{0, 0} ScopeTree ScopeTree},
      ProConservesSpec P → ProConservesSpec (evalChainAux P rest) := by
  induction hRest with
  | nil => intro _ hP; exact hP
  | cons hQ _ ih => intro _ hP; exact vcompProf_conservesSpec hP (ih (validStep_conservesSpec hQ))

private theorem evalAux_noMintSealed {rest : ProChain.{0, 0} ScopeTree ScopeTree}
    (hRest : ScopeValidChain rest) :
    ∀ {P : Proarrow.{0, 0} ScopeTree ScopeTree},
      ProNoMintSealed P → ProNoMintSealed (evalChainAux P rest) := by
  induction hRest with
  | nil => intro _ hP; exact hP
  | cons hQ _ ih => intro _ hP; exact vcompProf_noMintSealed hP (ih (validStep_noMintSealed hQ))

private theorem evalAux_conservesParentExec {rest : ProChain.{0, 0} ScopeTree ScopeTree}
    (hRest : ScopeValidChain rest) :
    ∀ {P : Proarrow.{0, 0} ScopeTree ScopeTree},
      ProConservesParentExec P → ProConservesParentExec (evalChainAux P rest) := by
  induction hRest with
  | nil => intro _ hP; exact hP
  | cons hQ _ ih =>
      intro _ hP
      exact vcompProf_conservesParentExec hP (ih (validStep_conservesParentExec hQ))

theorem validChain_conservesSpec {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) : ProConservesSpec (evalChain ch) := by
  cases hCh with
  | nil => intro _; exact ⟨Bij.refl _⟩
  | cons hP hRest => exact evalAux_conservesSpec hRest (validStep_conservesSpec hP)

theorem validChain_noMintSealed {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) : ProNoMintSealed (evalChain ch) := by
  cases hCh with
  | nil => intro _ hx; exact hx
  | cons hP hRest => exact evalAux_noMintSealed hRest (validStep_noMintSealed hP)

theorem validChain_conservesParentExec {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) : ProConservesParentExec (evalChain ch) := by
  cases hCh with
  | nil => intro _; exact ⟨Bij.refl _⟩
  | cons hP hRest => exact evalAux_conservesParentExec hRest (validStep_conservesParentExec hP)

private theorem validStep_isBase {P : Proarrow.{0, 0} ScopeTree ScopeTree}
    (h : ScopeValidStep P) : ScopeProIsBase P := by
  induction h with
  | base => intro _; rfl
  | id => intro _; rfl
  | reindex _ => intro _; rfl
  | @frame _ Q _ _ => cases Q with | mk _ _ => intro _; rfl

private theorem composeArrow_isBase
    (a₁ a₂ : PolyArrow ScopeTree.subColor ScopeTree.subColor) (comp : Composable a₁ a₂)
    (h₁ : a₁.isLifted = false) (h₂ : a₂.isLifted = false) :
    (composeArrow a₁ a₂ comp).isLifted = false := by
  cases a₁ with
  | base _ =>
    cases a₂ with
    | base _ => rfl
    | lifted _ _ => exact Bool.noConfusion h₂
  | lifted _ _ => exact Bool.noConfusion h₁

private theorem vcompProf_isBase {P₁ P₂ : Proarrow.{0, 0} ScopeTree ScopeTree}
    (h₁ : ScopeProIsBase P₁) (h₂ : ScopeProIsBase P₂) :
    ScopeProIsBase (vcompProf P₁ P₂) := by
  cases P₁ with | mk _ het₁ =>
  cases P₂ with | mk _ het₂ =>
  rintro ⟨k₁, k₂, comp⟩
  exact composeArrow_isBase (het₁ k₁) (het₂ k₂) comp (h₁ k₁) (h₂ k₂)

private theorem evalAux_isBase {rest : ProChain.{0, 0} ScopeTree ScopeTree}
    (hRest : ScopeValidChain rest) :
    ∀ {P : Proarrow.{0, 0} ScopeTree ScopeTree},
      ScopeProIsBase P → ScopeProIsBase (evalChainAux P rest) := by
  induction hRest with
  | nil => intro _ hP; exact hP
  | cons hQ _ ih => intro _ hP; exact vcompProf_isBase hP (ih (validStep_isBase hQ))

private theorem validChain_isBase {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) : ScopeProIsBase (evalChain ch) := by
  cases hCh with
  | nil => intro _; rfl
  | cons hP hRest => exact evalAux_isBase hRest (validStep_isBase hP)

private def arrowMapOfBool (f : ScopeColor → Bool)
    (a : PolyArrow ScopeTree.subColor ScopeTree.subColor) (h : a.isLifted = false) :
    PolyArrowMap (ColorMap.color f (fun c => .point c (f c))).sub
                 (ColorMap.color f (fun c => .point c (f c))).sub
                 a (.base (Hyperedge.map f f a.edge)) := by
  cases a with
  | base edge => exact .base _ _ edge
  | lifted _ _ => exact Bool.noConfusion h

private def pro_spec_sound (P : Proarrow.{0, 0} ScopeTree ScopeTree)
    (hCons : ProConservesSpec P) (hBase : ScopeProIsBase P) :
    PolyProfunctorMap projSpecRo.sub projSpecRo.sub P (specConservingImage P) := by
  cases P with
  | mk K het =>
    exact .mk (fun k => ⟨k, hCons k⟩) (fun k => arrowMapOfBool isSpecRo (het k) (hBase k))

private def pro_sealAuth_sound (P : Proarrow.{0, 0} ScopeTree ScopeTree)
    (hMono : ProNoMintSealed P) (hBase : ScopeProIsBase P) :
    PolyProfunctorMap projSealAuth.sub projSealAuth.sub P (sealAuthMonotoneImage P) := by
  cases P with
  | mk K het =>
    exact .mk (fun k => ⟨k, hMono k⟩) (fun k => arrowMapOfBool hasSealAuth (het k) (hBase k))

private def pro_parentExec_sound (P : Proarrow.{0, 0} ScopeTree ScopeTree)
    (hCons : ProConservesParentExec P) (hBase : ScopeProIsBase P) :
    PolyProfunctorMap projParentExec.sub projParentExec.sub P (parentExecConservingImage P) := by
  cases P with
  | mk K het =>
    exact .mk (fun k => ⟨k, hCons k⟩) (fun k => arrowMapOfBool isParentExec (het k) (hBase k))

/-- **Abstract Interpretation Soundness 1 (`VirtualCell` onto `BoolTree`)**:
    Every valid scope chain projects along `projSpecRo` into `specConservingImage`. -/
def validChain_spec_sound {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) :
    VirtualCell projSpecRo projSpecRo ch (specConservingImage (evalChain ch)) :=
  pro_spec_sound (evalChain ch) (validChain_conservesSpec hCh) (validChain_isBase hCh)

/-- **Abstract Interpretation Soundness 2 (`VirtualCell` onto `BoolTree`)**:
    Every valid scope chain projects along `projSealAuth` into `sealAuthMonotoneImage`. -/
def validChain_sealAuth_sound {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) :
    VirtualCell projSealAuth projSealAuth ch (sealAuthMonotoneImage (evalChain ch)) :=
  pro_sealAuth_sound (evalChain ch) (validChain_noMintSealed hCh) (validChain_isBase hCh)

/-- **Abstract Interpretation Soundness 3 (`VirtualCell` onto `BoolTree`)**:
    Every valid scope chain projects along `projParentExec` into `parentExecConservingImage`. -/
def validChain_parentExec_sound {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) :
    VirtualCell projParentExec projParentExec ch (parentExecConservingImage (evalChain ch)) :=
  pro_parentExec_sound (evalChain ch) (validChain_conservesParentExec hCh) (validChain_isBase hCh)

/- ## 4. Non-Vacuous Extraction from `VirtualCell` & All Three `: False` Refutation Gates -/

private def boolPortsOfEq (f : ScopeColor → Bool) {b₁ b₂ : Boundary.{0, 0} ScopeColor}
    (h : Boundary.map f b₁ = Boundary.map f b₂) :
    Bij { i : b₁.1 // f (b₁.2 i) = true } { j : b₂.1 // f (b₂.2 j) = true } := by
  cases b₁ with | mk I₁ f₁ =>
  cases b₂ with | mk I₂ f₂ =>
  dsimp only [Boundary.map] at h
  injection h with hI hf
  subst hI
  have hf' : (fun i => f (f₁ i)) = (fun i => f (f₂ i)) := eq_of_heq hf
  exact
    { toFun     := fun ⟨i, hi⟩ => ⟨i, (congrFun hf' i).symm.trans hi⟩
      invFun    := fun ⟨i, hi⟩ => ⟨i, (congrFun hf' i).trans hi⟩
      left_inv  := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Reverse extraction 1: recover bijective `.specRo` conservation directly from the `VirtualCell`. -/
theorem spec_bij_of_cell {P : Proarrow.{0, 0} ScopeTree ScopeTree}
    (cell : PolyProfunctorMap projSpecRo.sub projSpecRo.sub P (specConservingImage P))
    {src tgt : Boundary.{0, 0} ScopeColor} (hReal : ScopeRealizesEdge P src tgt) :
    Nonempty (Bij (SpecPorts src) (SpecPorts tgt)) := by
  cases P with | mk K het =>
  rcases hReal with ⟨k, hk⟩
  cases cell with | mk mapIdx mapArr =>
  have hEdge := PolyArrowMap.edge_eq (mapArr k)
  rcases hm : mapIdx k with ⟨k', ⟨e'⟩⟩
  rw [hm] at hEdge
  have hEdge' : Hyperedge.map isSpecRo isSpecRo (het k).edge =
                Hyperedge.map isSpecRo isSpecRo (het k').edge := hEdge
  rw [hk] at hEdge'
  have hIn  := boolPortsOfEq isSpecRo (congrArg Prod.fst hEdge')
  have hOut := boolPortsOfEq isSpecRo (congrArg Prod.snd hEdge')
  exact ⟨hIn.trans (e'.trans hOut.symm)⟩

/-- Reverse extraction 2: recover seal-authority monotonicity directly from the `VirtualCell`. -/
theorem sealAuth_mono_of_cell {P : Proarrow.{0, 0} ScopeTree ScopeTree}
    (cell : PolyProfunctorMap projSealAuth.sub projSealAuth.sub P (sealAuthMonotoneImage P))
    {src tgt : Boundary.{0, 0} ScopeColor} (hReal : ScopeRealizesEdge P src tgt) :
    Nonempty (SealAuthPorts tgt) → Nonempty (SealAuthPorts src) := by
  cases P with | mk K het =>
  rcases hReal with ⟨k, hk⟩
  cases cell with | mk mapIdx mapArr =>
  have hEdge := PolyArrowMap.edge_eq (mapArr k)
  rcases hm : mapIdx k with ⟨k', hMono⟩
  rw [hm] at hEdge
  have hEdge' : Hyperedge.map hasSealAuth hasSealAuth (het k).edge =
                Hyperedge.map hasSealAuth hasSealAuth (het k').edge := hEdge
  rw [hk] at hEdge'
  have hIn  := boolPortsOfEq hasSealAuth (congrArg Prod.fst hEdge')
  have hOut := boolPortsOfEq hasSealAuth (congrArg Prod.snd hEdge')
  intro ⟨x⟩
  rcases hMono ⟨hOut x⟩ with ⟨y⟩
  exact ⟨hIn.symm y⟩

/-- Reverse extraction 3: recover bijective `.parentExec` conservation directly from the `VirtualCell`. -/
theorem parentExec_bij_of_cell {P : Proarrow.{0, 0} ScopeTree ScopeTree}
    (cell : PolyProfunctorMap projParentExec.sub projParentExec.sub P (parentExecConservingImage P))
    {src tgt : Boundary.{0, 0} ScopeColor} (hReal : ScopeRealizesEdge P src tgt) :
    Nonempty (Bij (ParentExecPorts src) (ParentExecPorts tgt)) := by
  cases P with | mk K het =>
  rcases hReal with ⟨k, hk⟩
  cases cell with | mk mapIdx mapArr =>
  have hEdge := PolyArrowMap.edge_eq (mapArr k)
  rcases hm : mapIdx k with ⟨k', ⟨e'⟩⟩
  rw [hm] at hEdge
  have hEdge' : Hyperedge.map isParentExec isParentExec (het k).edge =
                Hyperedge.map isParentExec isParentExec (het k').edge := hEdge
  rw [hk] at hEdge'
  have hIn  := boolPortsOfEq isParentExec (congrArg Prod.fst hEdge')
  have hOut := boolPortsOfEq isParentExec (congrArg Prod.snd hEdge')
  exact ⟨hIn.trans (e'.trans hOut.symm)⟩

/-- **Refutation Gate 1 (`cannot_drop_or_forge_spec : ... → False`)**:
    No valid scope chain can drop an existing `.specRo` port or forge `.specRo` out of a `NoSpec` input. -/
theorem cannot_drop_or_forge_spec {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) {src tgt : Boundary.{0, 0} ScopeColor}
    (hMismatch : (Nonempty (SpecPorts src) ∧ NoSpec tgt) ∨ (NoSpec src ∧ Nonempty (SpecPorts tgt)))
    (hReal : ScopeRealizesEdge (evalChain ch) src tgt) : False := by
  rcases spec_bij_of_cell (validChain_spec_sound hCh) hReal with ⟨e⟩
  rcases hMismatch with ⟨⟨i⟩, hNoOut⟩ | ⟨hNoIn, ⟨j⟩⟩
  · let ⟨j, hj⟩ := e i
    have hF := hNoOut j; rw [hj] at hF; cases hF
  · let ⟨i, hi⟩ := e.symm j
    have hF := hNoIn i; rw [hi] at hF; cases hF

/-- Corollary of Gate 1: `.specRo` can never be duplicated from a single-spec boundary. -/
theorem cannot_duplicate_spec {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) {src tgt : Boundary.{0, 0} ScopeColor}
    (hSub : Subsingleton (SpecPorts src))
    {j₁ j₂ : tgt.1} (hne : j₁ ≠ j₂)
    (hj₁ : tgt.2 j₁ = .specRo) (hj₂ : tgt.2 j₂ = .specRo)
    (hReal : ScopeRealizesEdge (evalChain ch) src tgt) : False := by
  rcases spec_bij_of_cell (validChain_spec_sound hCh) hReal with ⟨e⟩
  have h1 : isSpecRo (tgt.2 j₁) = true := by rw [hj₁]; rfl
  have h2 : isSpecRo (tgt.2 j₂) = true := by rw [hj₂]; rfl
  have hEq : e.symm ⟨j₁, h1⟩ = e.symm ⟨j₂, h2⟩ := hSub.elim _ _
  exact hne (congrArg Subtype.val (e.symm.injective hEq))

/-- **Refutation Gate 2 (`cannot_mint_sealed_without_spec : ... → False`)**:
    From any input without `.specRo` or pre-existing `.objSealed` (`NoSealAuth src`),
    no valid scope chain can ever mint an `.objSealed` deliverable. -/
theorem cannot_mint_sealed_without_spec {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) {src tgt : Boundary.{0, 0} ScopeColor}
    (hNoAuthIn : NoSealAuth src)
    (hSealedOut : ∃ j : tgt.1, tgt.2 j = .objSealed)
    (hReal : ScopeRealizesEdge (evalChain ch) src tgt) : False := by
  rcases hSealedOut with ⟨j, hj⟩
  have hOutAuth : Nonempty (SealAuthPorts tgt) := ⟨⟨j, by rw [hj]; rfl⟩⟩
  rcases sealAuth_mono_of_cell (validChain_sealAuth_sound hCh) hReal hOutAuth with ⟨⟨i, hi⟩⟩
  have hF := hNoAuthIn i
  rw [hi] at hF
  cases hF

/-- Concrete specialization of Gate 2: a workbench holding `(metaWb, objSrc)` cannot mint `objSealed`. -/
theorem gate_workbench_cannot_mint_sealed {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) :
    ScopeRealizesEdge (evalChain ch)
      (Boundary.pair .metaWb .objSrc) (Boundary.pair .metaWb .objSealed) → False :=
  cannot_mint_sealed_without_spec hCh
    (fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl)
    ⟨⟨true⟩, rfl⟩

/-- Auxiliary helper: `composeArrow` preserves the source boundary `edge.1`. -/
private theorem composeArrow_edge_fst
    (a₁ a₂ : PolyArrow ScopeTree.subColor ScopeTree.subColor) (comp : Composable a₁ a₂) :
    (composeArrow a₁ a₂ comp).edge.1 = a₁.edge.1 := by
  cases a₁ with
  | base _ =>
    cases a₂ with
    | base _ => rfl
    | lifted _ _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
  | lifted _ _ =>
    cases a₂ with
    | base _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
    | lifted _ _ => rfl

private theorem evalChainAux_src_hasExec {P : Proarrow.{0, 0} ScopeTree ScopeTree}
    (hP : match P with | .mk _ het => ∀ k, Nonempty (ParentExecPorts (het k).edge.1))
    (rest : ProChain.{0, 0} ScopeTree ScopeTree) :
    match evalChainAux P rest with | .mk _ het => ∀ k, Nonempty (ParentExecPorts (het k).edge.1) := by
  cases rest with
  | nil => exact hP
  | cons Q tail =>
    dsimp only [evalChainAux]
    cases P with | mk K₁ het₁ =>
    cases hEv : evalChainAux Q tail with | mk K₂ het₂ =>
    rintro ⟨k₁, k₂, comp⟩
    dsimp only [vcompProf]
    rw [composeArrow_edge_fst]
    exact hP k₁

private theorem evalChain_append_nonempty_eq {P : Proarrow.{0, 0} ScopeTree ScopeTree}
    (ch₁ ch₂ : ProChain.{0, 0} ScopeTree ScopeTree) :
    evalChain (ch₁.append (.cons P ch₂)) =
      match ch₁ with
      | .nil _ => evalChainAux P ch₂
      | .cons Q rest => vcompProf Q (evalChain (rest.append (.cons P ch₂))) := by
  cases ch₁ with
  | nil => rfl
  | cons Q rest =>
    cases rest with
    | nil => rfl
    | cons R tail => rfl

private theorem deploy_chain_requires_parentExec
    {ch₁ : ProChain.{0, 0} ScopeTree ScopeTree} (h₁ : ScopeValidChain ch₁)
    (ctx : Boundary.{0, 0} ScopeColor) (ch₂ : ProChain.{0, 0} ScopeTree ScopeTree) :
    match evalChain (ch₁.append (.cons (scopeFramePro ctx deployPro) ch₂)) with
    | .mk _ het => ∀ k, Nonempty (ParentExecPorts (het k).edge.1) := by
  induction h₁ with
  | nil =>
    dsimp only [ProChain.append, evalChain]
    apply evalChainAux_src_hasExec
    intro _
    exact ⟨⟨.inr ⟨false⟩, rfl⟩⟩
  | @cons P rest hP _ ih =>
    rw [evalChain_append_nonempty_eq]
    dsimp only []
    have hCons := validStep_conservesParentExec hP
    cases P with | mk K₁ het₁ =>
    cases hRest : evalChain (rest.append (.cons (scopeFramePro ctx deployPro) ch₂)) with
    | mk K₂ het₂ =>
      rw [hRest] at ih
      dsimp only [vcompProf]
      rintro ⟨k₁, k₂, comp⟩
      rw [composeArrow_edge_fst]
      have hMid : (het₁ k₁).edge.2 = (het₂ k₂).edge.1 := comp.down.down.2
      rcases hCons k₁ with ⟨e⟩
      rcases ih k₂ with ⟨x⟩
      rw [← hMid] at x
      exact ⟨e.symm x⟩

/-- **Refutation Gate 3a (`cannot_forge_parentExec : ... → False`)**:
    A child node holding `NoParentExec src` can never forge `.parentExec` in any valid chain. -/
theorem cannot_forge_parentExec {ch : ProChain.{0, 0} ScopeTree ScopeTree}
    (hCh : ScopeValidChain ch) {src tgt : Boundary.{0, 0} ScopeColor}
    (hNoExecIn : NoParentExec src)
    (hExecOut : Nonempty (ParentExecPorts tgt))
    (hReal : ScopeRealizesEdge (evalChain ch) src tgt) : False := by
  rcases parentExec_bij_of_cell (validChain_parentExec_sound hCh) hReal with ⟨e⟩
  rcases hExecOut with ⟨j⟩
  let ⟨i, hi⟩ := e.symm j
  have hF := hNoExecIn i
  rw [hi] at hF
  cases hF

/-- **Refutation Gate 3b (`child_cannot_deploy_without_parentExec : ... → False`)**:
    No valid child prefix `ch₁` starting from `NoParentExec src` can ever compose into a
    host deployment step `scopeFramePro ctx deployPro` followed by any continuation `ch₂`. -/
theorem child_cannot_deploy_without_parentExec
    {ch₁ : ProChain.{0, 0} ScopeTree ScopeTree} (h₁ : ScopeValidChain ch₁)
    (ctx : Boundary.{0, 0} ScopeColor)
    (ch₂ : ProChain.{0, 0} ScopeTree ScopeTree)
    {src tgt : Boundary.{0, 0} ScopeColor}
    (hNoExecIn : NoParentExec src)
    (hReal : ScopeRealizesEdge (evalChain (ch₁.append (.cons (scopeFramePro ctx deployPro) ch₂))) src tgt) :
    False := by
  have hReq := deploy_chain_requires_parentExec h₁ ctx ch₂
  cases hEv : evalChain (ch₁.append (.cons (scopeFramePro ctx deployPro) ch₂)) with
  | mk K het =>
    rw [hEv] at hReq hReal
    rcases hReal with ⟨k, hk⟩
    rcases hReq k with ⟨⟨i, hi⟩⟩
    have hSrcEq : (het k).edge.1 = src := congrArg Prod.fst hk
    cases hSrcEq
    have hF := hNoExecIn i
    rw [hi] at hF
    cases hF

/- ## 5. Positive Dialectica Reachability Witness (`verify` → `parentDeploy`) -/

private def HasScopeBaseArrow :
    Proarrow.{0, 0} ScopeTree ScopeTree → Boundary.{0, 0} ScopeColor → Boundary.{0, 0} ScopeColor → Prop
  | .mk _ het, b₁, b₂ => ∃ k, het k = .base (b₁, b₂)

private theorem vcomp_scope_reachable {P₁ P₂ : Proarrow.{0, 0} ScopeTree ScopeTree}
    {b₁ b₂ b₃ : Boundary.{0, 0} ScopeColor}
    (h₁ : HasScopeBaseArrow P₁ b₁ b₂) (h₂ : HasScopeBaseArrow P₂ b₂ b₃) :
    HasScopeBaseArrow (vcompProf P₁ P₂) b₁ b₃ := by
  cases P₁ with | mk _ het₁ =>
  cases P₂ with | mk _ het₂ =>
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  have hComp : Composable (het₁ k₁) (het₂ k₂) :=
    ⟨⟨⟨by rw [hk₁, hk₂]; rfl, by rw [hk₁, hk₂]; rfl⟩⟩⟩
  refine ⟨⟨k₁, k₂, hComp⟩, ?_⟩
  dsimp only [vcompProf]
  revert hComp
  rw [hk₁, hk₂]
  intro _
  rfl

/-- Legitimate end-to-end scope chain:
    `(parentExec, (specRo, objSrc))` → `id(parentExec) ⊗ checkAgainstSpec` → regroup →
    `id(specRo) ⊗ parentDeploy` → `(specRo, parentExec)`. -/
def verifyAndParentDeployChain : ProChain.{0, 0} ScopeTree ScopeTree :=
  let uExec : Boundary.{0, 0} ScopeColor := Boundary.unit .parentExec
  let uSpec : Boundary.{0, 0} ScopeColor := Boundary.unit .specRo
  let step1Out := parallelBoundary uExec (Boundary.pair .specRo .objSealed)
  let step2In  := parallelBoundary uSpec (Boundary.pair .parentExec .objSealed)
  .cons (scopeFramePro uExec scopeBasePro)
    (.cons (scopeReindexPro step1Out step2In)
      (.single (scopeFramePro uSpec scopeBasePro)))

theorem verifyAndParentDeployChain_valid : ScopeValidChain verifyAndParentDeployChain := by
  let uExec : Boundary.{0, 0} ScopeColor := Boundary.unit .parentExec
  let uSpec : Boundary.{0, 0} ScopeColor := Boundary.unit .specRo
  let uSeal : Boundary.{0, 0} ScopeColor := Boundary.unit .objSealed
  let iso : ScopePortIso
      (parallelBoundary uExec (Boundary.pair .specRo .objSealed))
      (parallelBoundary uSpec (Boundary.pair .parentExec .objSealed)) :=
    ScopePortIso.trans
      (ScopePortIso.trans
        (ScopePortIso.trans
          (ScopePortIso.trans
            (ScopePortIso.parCongr (ScopePortIso.refl uExec) (ScopePortIso.pairToPar .specRo .objSealed))
            (ScopePortIso.symm (ScopePortIso.parAssoc uExec uSpec uSeal)))
          (ScopePortIso.parCongr (ScopePortIso.parSwap uExec uSpec) (ScopePortIso.refl uSeal)))
        (ScopePortIso.parAssoc uSpec uExec uSeal))
      (ScopePortIso.parCongr (ScopePortIso.refl uSpec) (ScopePortIso.symm (ScopePortIso.pairToPar .parentExec .objSealed)))
  exact .cons (.frame uExec .base) (.cons (.reindex iso) (ScopeValidChain.single (.frame uSpec .base)))

theorem verifyAndParentDeploy_reachable :
    ScopeRealizesEdge (evalChain verifyAndParentDeployChain)
      (parallelBoundary (Boundary.unit .parentExec) (Boundary.pair .specRo .objSrc))
      (parallelBoundary (Boundary.unit .specRo) (Boundary.unit .parentExec)) := by
  let uExec : Boundary.{0, 0} ScopeColor := Boundary.unit .parentExec
  let uSpec : Boundary.{0, 0} ScopeColor := Boundary.unit .specRo
  have h1 : HasScopeBaseArrow (scopeFramePro uExec scopeBasePro)
      (parallelBoundary uExec (Boundary.pair .specRo .objSrc))
      (parallelBoundary uExec (Boundary.pair .specRo .objSealed)) := ⟨.checkAgainstSpec, rfl⟩
  have h2 : HasScopeBaseArrow
      (scopeReindexPro
        (parallelBoundary uExec (Boundary.pair .specRo .objSealed))
        (parallelBoundary uSpec (Boundary.pair .parentExec .objSealed)))
      (parallelBoundary uExec (Boundary.pair .specRo .objSealed))
      (parallelBoundary uSpec (Boundary.pair .parentExec .objSealed)) := ⟨PUnit.unit, rfl⟩
  have h3 : HasScopeBaseArrow (scopeFramePro uSpec scopeBasePro)
      (parallelBoundary uSpec (Boundary.pair .parentExec .objSealed))
      (parallelBoundary uSpec (Boundary.unit .parentExec)) := ⟨.parentDeploy, rfl⟩
  have hAll := vcomp_scope_reachable h1 (vcomp_scope_reachable h2 h3)
  change ScopeRealizesEdge (evalChain verifyAndParentDeployChain) _ _
  rcases hAll with ⟨k, hk⟩
  exact ⟨k, congrArg PolyArrow.edge hk⟩

end LojitaSys.Scope.Proofs
