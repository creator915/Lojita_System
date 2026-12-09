import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaKernel.Kernel
import LojitaSys.MathSystem.Base
import LojitaSys.MathSystem.Proofs

namespace LojitaSys.MathSystem.EquationalGroupSys
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaKernel.Kernel
open LojitaSys.MathSystem.Base LojitaSys.MathSystem.Proofs

/- ## 1. `{0, 1}`-Colored Group Theory Syntax: Terms (Block 0) & Equations (Block 1) -/

/-- Free `n`-variable group terms (Color Block `0` 1-cells). -/
inductive GrpTerm (n : Nat) where
  | var (i : Fin n)
  | one
  | inv (t : GrpTerm n)
  | mul (a b : GrpTerm n)
  deriving Repr, DecidableEq, Inhabited

/-- Variable substitution `σ : Fin n → GrpTerm m` lifted structurally to `GrpTerm n → GrpTerm m`. -/
def GrpTerm.subst {n m : Nat} (σ : Fin n → GrpTerm m) : GrpTerm n → GrpTerm m
  | .var i   => σ i
  | .one     => .one
  | .inv t   => .inv (t.subst σ)
  | .mul a b => .mul (a.subst σ) (b.subst σ)

/-- Canonical variable `x` in 2-variable group terms. -/
def varX : GrpTerm 2 := .var ⟨0, by decide⟩

/-- Canonical variable `y` in 2-variable group terms. -/
def varY : GrpTerm 2 := .var ⟨1, by decide⟩

/-- Formal group equation `lhs ≡_arity rhs` (Color Block `1` syntactic propositions). -/
structure GrpEq where
  arity : Nat
  lhs   : GrpTerm arity
  rhs   : GrpTerm arity
  deriving Repr, DecidableEq, Inhabited

/-- Headline provable group equation `(x * y)⁻¹ ≡₂ y⁻¹ * x⁻¹`. -/
def invMulEq : GrpEq where
  arity := 2
  lhs   := .inv (.mul varX varY)
  rhs   := .mul (.inv varY) (.inv varX)

/-- Headline independent (non-provable) equation `x * y ≡₂ y * x` (commutativity). -/
def commEq : GrpEq where
  arity := 2
  lhs   := .mul varX varY
  rhs   := .mul varY varX

/-- Two-color grading `{0, 1}` separating terms (`term` = Color `0`) from equations (`eq` = Color `1`). -/
inductive GrpLevel where
  | term
  | eq
  deriving Repr, DecidableEq, Inhabited

/-- Sub-color tree for each grade of the `{0, 1}`-colored group tower. -/
def GrpLevel.subTree : GrpLevel → ColorTree.{0, 0}
  | .term => ColorTree.mono PUnit _root_.id
  | .eq   => ColorTree.mono GrpEq _root_.id

/-- Explicit 2-level `{0, 1}`-colored tower `ColorTree` (`.term` block + `.eq` block). -/
abbrev GrpTowerTree : ColorTree.{0, 0} :=
  .color GrpLevel GrpLevel.subTree

/-- Color Block `0` algebraic signature generators `{ one : 0 → 1, inv : 1 → 1, mul : 2 → 1 }`. -/
inductive GrpTermOp where
  | oneOp
  | invOp
  | mulOp
  deriving Repr, DecidableEq, Inhabited

def GrpTermOp.edge : GrpTermOp → Hyperedge.{0, 0, 0} PUnit PUnit
  | .oneOp => (Boundary.empty, Boundary.unit PUnit.unit)
  | .invOp => (Boundary.unit PUnit.unit, Boundary.unit PUnit.unit)
  | .mulOp => (Boundary.pair PUnit.unit PUnit.unit, Boundary.unit PUnit.unit)

/-- Color Block `0` term polycategory over single sort `*`. -/
def GrpTermPoly : ColoredPolycategory.{0, 0} (ColorTree.mono PUnit _root_.id) :=
  ColoredPolycategory.ofType PUnit GrpTermOp GrpTermOp.edge

/-- Flattened `{0, 1}`-colored object space: Color `0` carrier `sort0` and Color `1` equations `eq1 e`. -/
inductive GrpColorObj where
  | sort0
  | eq1 (e : GrpEq)
  deriving Repr, DecidableEq, Inhabited

/-- All `{0, 1}`-colored generators of Equational Group Theory:
    Color `0` term constructors + Color `1` group axioms + equivalence/congruence/substitution 2-cells. -/
inductive GrpRule where
  | termOne
  | termInv
  | termMul
  | mul_assoc (n : Nat) (a b c : GrpTerm n)
  | one_mul   (n : Nat) (a : GrpTerm n)
  | mul_one   (n : Nat) (a : GrpTerm n)
  | inv_mul   (n : Nat) (a : GrpTerm n)
  | mul_inv   (n : Nat) (a : GrpTerm n)
  | eq_refl   (n : Nat) (t : GrpTerm n)
  | eq_symm   (n : Nat) (t₁ t₂ : GrpTerm n)
  | eq_trans  (n : Nat) (t₁ t₂ t₃ : GrpTerm n)
  | congr_mul (n : Nat) (a₁ a₂ b₁ b₂ : GrpTerm n)
  | congr_inv (n : Nat) (a₁ a₂ : GrpTerm n)
  | subst_eq  (n m : Nat) (σ : Fin n → GrpTerm m) (t₁ t₂ : GrpTerm n)

/-- Shaped source/target boundary for every `{0, 1}`-colored Group Theory generator rule. -/
def GrpRule.shapedEdge : GrpRule → ShapedBnd GrpColorObj × ShapedBnd GrpColorObj
  | .termOne =>
      (ShapedBnd.empty, ShapedBnd.unit .sort0)
  | .termInv =>
      (ShapedBnd.unit .sort0, ShapedBnd.unit .sort0)
  | .termMul =>
      (ShapedBnd.pair .sort0 .sort0, ShapedBnd.unit .sort0)
  | .mul_assoc n a b c =>
      (ShapedBnd.empty, ShapedBnd.unit (.eq1 ⟨n, .mul (.mul a b) c, .mul a (.mul b c)⟩))
  | .one_mul n a =>
      (ShapedBnd.empty, ShapedBnd.unit (.eq1 ⟨n, .mul .one a, a⟩))
  | .mul_one n a =>
      (ShapedBnd.empty, ShapedBnd.unit (.eq1 ⟨n, .mul a .one, a⟩))
  | .inv_mul n a =>
      (ShapedBnd.empty, ShapedBnd.unit (.eq1 ⟨n, .mul (.inv a) a, .one⟩))
  | .mul_inv n a =>
      (ShapedBnd.empty, ShapedBnd.unit (.eq1 ⟨n, .mul a (.inv a), .one⟩))
  | .eq_refl n t =>
      (ShapedBnd.empty, ShapedBnd.unit (.eq1 ⟨n, t, t⟩))
  | .eq_symm n t₁ t₂ =>
      (ShapedBnd.unit (.eq1 ⟨n, t₁, t₂⟩), ShapedBnd.unit (.eq1 ⟨n, t₂, t₁⟩))
  | .eq_trans n t₁ t₂ t₃ =>
      (ShapedBnd.pair (.eq1 ⟨n, t₁, t₂⟩) (.eq1 ⟨n, t₂, t₃⟩), ShapedBnd.unit (.eq1 ⟨n, t₁, t₃⟩))
  | .congr_mul n a₁ a₂ b₁ b₂ =>
      (ShapedBnd.pair (.eq1 ⟨n, a₁, a₂⟩) (.eq1 ⟨n, b₁, b₂⟩),
       ShapedBnd.unit (.eq1 ⟨n, .mul a₁ b₁, .mul a₂ b₂⟩))
  | .congr_inv n a₁ a₂ =>
      (ShapedBnd.unit (.eq1 ⟨n, a₁, a₂⟩), ShapedBnd.unit (.eq1 ⟨n, .inv a₁, .inv a₂⟩))
  | .subst_eq n m σ t₁ t₂ =>
      (ShapedBnd.unit (.eq1 ⟨n, t₁, t₂⟩), ShapedBnd.unit (.eq1 ⟨m, t₁.subst σ, t₂.subst σ⟩))

/-- Underlying `Hyperedge` boundary of a Group Theory generator rule. -/
def GrpRule.edge (r : GrpRule) : Hyperedge.{0, 0, 0} GrpColorObj GrpColorObj :=
  let p := r.shapedEdge
  (p.1.toBoundary, p.2.toBoundary)

/-- Mono color tree over the flattened `{0, 1}`-colored group objects. -/
abbrev GrpTree : ColorTree.{0, 0} :=
  ColorTree.mono GrpColorObj _root_.id

/-- Explicit `ColorMap` identifying `GrpTowerTree.flatten` with `GrpTree`. -/
def towerFlatToGrpTree : ColorMap.{0, 0} GrpTowerTree.flatten GrpTree :=
  .color
    (fun
      | ⟨.term, _⟩ => .sort0
      | ⟨.eq, e⟩   => .eq1 e)
    (fun
      | ⟨.term, _⟩ => .point PUnit.unit GrpColorObj.sort0
      | ⟨.eq, e⟩   => .point e (GrpColorObj.eq1 e))

/-- Generator `ColoredPolycategory` for `{0, 1}`-colored Equational Group Theory. -/
def GrpPolyBase : ColoredPolycategory.{0, 0} GrpTree :=
  ColoredPolycategory.ofType GrpColorObj GrpRule GrpRule.edge

/-- Proarrow collecting all Group Theory generators. -/
def grpBasePro : Proarrow.{0, 0} GrpTree GrpTree :=
  .mk GrpRule (fun r => .base r.edge)

/-- Color-preserving port bijection between shaped `{0, 1}`-colored boundaries. -/
structure GrpPortIso (b₁ b₂ : ShapedBnd GrpColorObj) where
  bij   : Bij b₁.shape.Idx b₂.shape.Idx
  ports : ∀ i, b₁.label i = b₂.label (bij i)

/-- Single-arrow reindexing proarrow between shaped Group Theory boundaries. -/
def grpReindexPro (b₁ b₂ : ShapedBnd GrpColorObj) : Proarrow.{0, 0} GrpTree GrpTree :=
  .mk PUnit (fun _ => .base (b₁.toBoundary, b₂.toBoundary))

/-- Legal single wiring steps of `EquationalGroupSys`: generator, identity, port reindexing, and framing. -/
inductive GrpValidStep : Proarrow.{0, 0} GrpTree GrpTree → Prop where
  | base    : GrpValidStep grpBasePro
  | id      : GrpValidStep (companion (ColorMap.id GrpTree))
  | reindex {b₁ b₂ : ShapedBnd GrpColorObj} (iso : GrpPortIso b₁ b₂) :
      GrpValidStep (grpReindexPro b₁ b₂)
  | frame   (ctx : ShapedBnd GrpColorObj) {P : Proarrow.{0, 0} GrpTree GrpTree} :
      GrpValidStep P → GrpValidStep (frameMono ctx.toBoundary P)

/-- Legal derivation chains in `EquationalGroupSys`. -/
inductive GrpValidChain : ProChain.{0, 0} GrpTree GrpTree → Prop where
  | nil  : GrpValidChain (.nil GrpTree)
  | cons {P : Proarrow.{0, 0} GrpTree GrpTree} {rest : ProChain.{0, 0} GrpTree GrpTree} :
      GrpValidStep P → GrpValidChain rest → GrpValidChain (.cons P rest)

private theorem grpValidChain_append {c₁ c₂ : ProChain.{0, 0} GrpTree GrpTree}
    (h₁ : GrpValidChain c₁) (h₂ : GrpValidChain c₂) :
    GrpValidChain (c₁.append c₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hP _ ih => exact .cons hP ih

/-- Deeply-embedded `{0, 1}`-colored Equational Group Theory `PolyDeductionSystem`. -/
def groupPolyDeduction : PolyDeductionSystem.{0, 0} where
  tree         := GrpTree
  generators   := GrpPolyBase
  ValidWiring  := GrpValidChain
  valid_nil    := .nil
  valid_append := fun h₁ h₂ => grpValidChain_append h₁ h₂

/-- Unified `MathSystem` view of Equational Group Theory. -/
def groupMathSys : MathSystem.{1, 1} :=
  groupPolyDeduction.toMathSystem

/-- Global-point statement for a formal group equation `e : GrpEq`. -/
def eqStmt (e : GrpEq) : PolyStmt groupPolyDeduction :=
  groupPolyDeduction.globalStmt (.eq1 e)

/-- Headline provable goal `(x * y)⁻¹ ≡₂ y⁻¹ * x⁻¹` inside `groupMathSys`. -/
def invMulGoal : PolyStmt groupPolyDeduction :=
  eqStmt invMulEq

/-- Headline independent goal `x * y ≡₂ y * x` inside `groupMathSys`. -/
def commGoal : PolyStmt groupPolyDeduction :=
  eqStmt commEq

/- ## 2. Derivation Combinators & Positive Proof of `(x * y)⁻¹ ≡₂ y⁻¹ * x⁻¹` -/

private theorem grpValidStep_allBase {P : Proarrow.{0, 0} GrpTree GrpTree}
    (h : GrpValidStep P) : ProAllBase P := by
  induction h with
  | base => intro _; rfl
  | id => intro _; rfl
  | reindex _ => intro _; rfl
  | @frame ctx Q _ _ =>
    cases Q with
    | mk _ _ => intro _; rfl

private theorem composeArrow_base_props
    (a₁ a₂ : PolyArrow GrpTree.subColor GrpTree.subColor) (comp : Composable a₁ a₂)
    (h₁ : a₁.isLifted = false) (h₂ : a₂.isLifted = false) :
    (composeArrow a₁ a₂ comp).isLifted = false ∧
    (composeArrow a₁ a₂ comp).edge = (a₁.edge.1, a₂.edge.2) := by
  cases a₁ with
  | base _ =>
    cases a₂ with
    | base _ => exact ⟨rfl, rfl⟩
    | lifted _ _ => exact Bool.noConfusion h₂
  | lifted _ _ => exact Bool.noConfusion h₁

private theorem vcomp_allBase {P₁ P₂ : Proarrow.{0, 0} GrpTree GrpTree}
    (h₁ : ProAllBase P₁) (h₂ : ProAllBase P₂) : ProAllBase (vcompProf P₁ P₂) := by
  cases P₁ with
  | mk K₁ het₁ =>
    cases P₂ with
    | mk K₂ het₂ =>
      rintro ⟨k₁, k₂, comp⟩
      exact (composeArrow_base_props (het₁ k₁) (het₂ k₂) comp (h₁ k₁) (h₂ k₂)).1

private theorem grpEvalAux_allBase {rest : ProChain.{0, 0} GrpTree GrpTree}
    (hRest : GrpValidChain rest) :
    ∀ {P : Proarrow.{0, 0} GrpTree GrpTree}, ProAllBase P → ProAllBase (evalChainAux P rest) := by
  induction hRest with
  | nil => intro P hP; exact hP
  | cons hQ _ ih => intro P hP; exact vcomp_allBase hP (ih (grpValidStep_allBase hQ))

/-- Every legal derivation chain in `EquationalGroupSys` evaluates to a 1-layer `.base` proarrow. -/
theorem grpValidChain_allBase {ch : ProChain.{0, 0} GrpTree GrpTree}
    (hCh : GrpValidChain ch) : ProAllBase (evalChain ch) := by
  cases hCh with
  | nil => intro _; rfl
  | cons hP hRest => exact grpEvalAux_allBase hRest (grpValidStep_allBase hP)

private theorem grp_sameKind {b₁ b₂ b₃ : Boundary.{0, 0} GrpColorObj}
    (d₁ : groupMathSys.Prove (b₁, b₂)) (d₂ : groupMathSys.Prove (b₂, b₃)) :
    proReachesIsLifted (evalChain d₁.chain) d₁.hit =
    proReachesIsLifted (evalChain d₂.chain) d₂.hit := by
  have h1 : ∀ (P : Proarrow.{0, 0} GrpTree GrpTree) (b : Hyperedge.{0, 0, 0} GrpColorObj GrpColorObj)
      (hB : ProAllBase P) (hit : PolyChainReaches P b), proReachesIsLifted P hit = false := by
    intro P b hB hit
    cases P with
    | mk K het => exact hB hit.1
  exact (h1 _ _ (grpValidChain_allBase d₁.isValid) d₁.hit).trans
        (h1 _ _ (grpValidChain_allBase d₂.isValid) d₂.hit).symm

/-- Sequential cut composition specialized to `groupMathSys` (auto-discharges layer tag). -/
def grpComp {b₁ b₂ b₃ : Boundary.{0, 0} GrpColorObj}
    (d₁ : groupMathSys.Prove (b₁, b₂)) (d₂ : groupMathSys.Prove (b₂, b₃)) :
    groupMathSys.Prove (b₁, b₃) :=
  PolyDerivation.comp d₁ d₂ (grp_sameKind d₁ d₂)

/-- Convert a list of endoproarrows on `GrpTree` into a `ProChain`. -/
def chainOfSteps : List (Proarrow.{0, 0} GrpTree GrpTree) → ProChain.{0, 0} GrpTree GrpTree
  | []      => .nil GrpTree
  | P :: ps => .cons P (chainOfSteps ps)

private theorem chainOfSteps_append (ps₁ ps₂ : List (Proarrow.{0, 0} GrpTree GrpTree)) :
    (chainOfSteps ps₁).append (chainOfSteps ps₂) = chainOfSteps (ps₁ ++ ps₂) := by
  induction ps₁ with
  | nil => rfl
  | cons P ps ih => exact congrArg (ProChain.cons P) ih

private theorem chainOfSteps_valid :
    ∀ (ps : List (Proarrow.{0, 0} GrpTree GrpTree)),
      (∀ P, P ∈ ps → GrpValidStep P) → GrpValidChain (chainOfSteps ps)
  | [], _ => .nil
  | P :: ps, h =>
      .cons (h P (List.mem_cons_self ..))
        (chainOfSteps_valid ps (fun Q hQ => h Q (List.mem_cons_of_mem P hQ)))

/-- Step-list witness for constructing modular derivations that lower cleanly to `groupMathSys.Prove`. -/
structure GrpStepDeriv (b : PolyStmt groupPolyDeduction) where
  steps   : List (Proarrow.{0, 0} GrpTree GrpTree)
  allOk   : ∀ P, P ∈ steps → GrpValidStep P
  reaches : PolyChainReaches (evalChain (chainOfSteps steps)) b

/-- Lower a step-list derivation into a canonical `groupMathSys.Prove` point. -/
def GrpStepDeriv.toProve {b : PolyStmt groupPolyDeduction} (d : GrpStepDeriv b) :
    groupMathSys.Prove b where
  chain   := chainOfSteps d.steps
  isValid := chainOfSteps_valid d.steps d.allOk
  hit     := d.reaches

private def grpStepComp {b₁ b₂ b₃ : Boundary.{0, 0} GrpColorObj}
    (d₁ : GrpStepDeriv (b₁, b₂)) (d₂ : GrpStepDeriv (b₂, b₃)) :
    GrpStepDeriv (b₁, b₃) := by
  rcases d₁ with ⟨s₁, h₁, hit₁⟩
  rcases d₂ with ⟨s₂, h₂, hit₂⟩
  cases s₁ with
  | nil =>
    rcases hit₁ with ⟨o, hE⟩
    have hEq : b₁ = b₂ := (congrArg Prod.fst hE).symm.trans (congrArg Prod.snd hE)
    subst hEq
    exact ⟨s₂, h₂, hit₂⟩
  | cons P ps₁ =>
    cases s₂ with
    | nil =>
      rcases hit₂ with ⟨o, hE⟩
      have hEq : b₂ = b₃ := (congrArg Prod.fst hE).symm.trans (congrArg Prod.snd hE)
      subst hEq
      exact ⟨P :: ps₁, h₁, hit₁⟩
    | cons Q ps₂ =>
      let d := grpComp (GrpStepDeriv.mk (P :: ps₁) h₁ hit₁).toProve (GrpStepDeriv.mk (Q :: ps₂) h₂ hit₂).toProve
      have hCh : d.chain = chainOfSteps ((P :: ps₁) ++ (Q :: ps₂)) :=
        chainOfSteps_append (P :: ps₁) (Q :: ps₂)
      refine ⟨(P :: ps₁) ++ (Q :: ps₂), ?_, hCh ▸ d.hit⟩
      intro R hR
      rcases List.mem_append.mp hR with hL | hR'
      · exact h₁ R hL
      · exact h₂ R hR'

private def frameReachesAux (ctx : ShapedBnd GrpColorObj) :
    (P : Proarrow.{0, 0} GrpTree GrpTree) → (ps : List (Proarrow.{0, 0} GrpTree GrpTree)) →
    {b₁ b₂ : Boundary.{0, 0} GrpColorObj} →
    ProAllBase P → (∀ Q, Q ∈ ps → GrpValidStep Q) →
    PolyChainReaches (evalChainAux P (chainOfSteps ps)) (b₁, b₂) →
    PolyChainReaches (evalChainAux (frameMono ctx.toBoundary P) (chainOfSteps (ps.map (frameMono ctx.toBoundary))))
      (parallelBoundary ctx.toBoundary b₁, parallelBoundary ctx.toBoundary b₂)
  | P, [], _, _, _, _, hit => by
    cases P with
    | mk K het =>
      rcases hit with ⟨k, hE⟩
      refine ⟨k, ?_⟩
      change (parallelBoundary ctx.toBoundary (het k).edge.1,
              parallelBoundary ctx.toBoundary (het k).edge.2) = _
      rw [hE]
      rfl
  | P, Q :: rest, b₁, b₂, hBP, hRest, hit => by
    have hQ : GrpValidStep Q := hRest Q (List.mem_cons_self ..)
    have hTailOk : ∀ R, R ∈ rest → GrpValidStep R := fun R hR => hRest R (List.mem_cons_of_mem Q hR)
    have hTail : GrpValidChain (chainOfSteps rest) := chainOfSteps_valid rest hTailOk
    dsimp only [List.map, chainOfSteps, evalChainAux] at hit ⊢
    cases P with
    | mk KP hetP =>
      cases hEv : evalChainAux Q (chainOfSteps rest) with
      | mk KR hetR =>
        rw [hEv] at hit
        rcases hit with ⟨⟨kP, kR, comp⟩, hE⟩
        have hBR : ProAllBase (evalChainAux Q (chainOfSteps rest)) :=
          grpEvalAux_allBase hTail (grpValidStep_allBase hQ)
        rw [hEv] at hBR
        have hProps := composeArrow_base_props (hetP kP) (hetR kR) comp (hBP kP) (hBR kR)
        have hMid : (hetP kP).edge.2 = (hetR kR).edge.1 := comp.down.down.2
        have hEdgeEq : ((hetP kP).edge.1, (hetR kR).edge.2) = (b₁, b₂) := hProps.2.symm.trans hE
        have hIn : (hetP kP).edge.1 = b₁ := congrArg Prod.fst hEdgeEq
        have hOut : (hetR kR).edge.2 = b₂ := congrArg Prod.snd hEdgeEq
        have hitR : PolyChainReaches (evalChainAux Q (chainOfSteps rest)) ((hetP kP).edge.2, b₂) := by
          rw [hEv]
          exact ⟨kR, Prod.ext hMid.symm hOut⟩
        have hRec := frameReachesAux ctx Q rest (grpValidStep_allBase hQ) hTailOk hitR
        cases hEvF : evalChainAux (frameMono ctx.toBoundary Q) (chainOfSteps (rest.map (frameMono ctx.toBoundary))) with
        | mk KF hetF =>
          rw [hEvF] at hRec
          rcases hRec with ⟨kF, hEF⟩
          have hRestFValid : GrpValidChain (chainOfSteps (rest.map (frameMono ctx.toBoundary))) :=
            chainOfSteps_valid _ (fun R hR => by
              rcases List.mem_map.mp hR with ⟨S, hS, rfl⟩
              exact .frame ctx (hTailOk S hS))
          have hBF : ProAllBase (evalChainAux (frameMono ctx.toBoundary Q)
              (chainOfSteps (rest.map (frameMono ctx.toBoundary)))) :=
            grpEvalAux_allBase hRestFValid (grpValidStep_allBase (.frame ctx hQ))
          rw [hEvF] at hBF
          have hLF : (hetF kF).isLifted = false := hBF kF
          let aHead : PolyArrow GrpTree.subColor GrpTree.subColor :=
            .base (parallelBoundary ctx.toBoundary (hetP kP).edge.1,
                   parallelBoundary ctx.toBoundary (hetP kP).edge.2)
          have hCompF : Composable aHead (hetF kF) :=
            ⟨⟨⟨hLF.symm, (congrArg Prod.fst hEF).symm⟩⟩⟩
          refine ⟨⟨kP, kF, hCompF⟩, ?_⟩
          have hPropsF := composeArrow_base_props aHead (hetF kF) hCompF rfl hLF
          have hP1 : aHead.edge.1 = parallelBoundary ctx.toBoundary b₁ :=
            congrArg (parallelBoundary ctx.toBoundary) hIn
          have hP2 : (hetF kF).edge.2 = parallelBoundary ctx.toBoundary b₂ :=
            congrArg Prod.snd hEF
          exact hPropsF.2.trans (Prod.ext hP1 hP2)

/-- Lift any step-list derivation under a left context frame `ctx`. -/
def grpStepFrame (ctx : ShapedBnd GrpColorObj) {b₁ b₂ : Boundary.{0, 0} GrpColorObj}
    (d : GrpStepDeriv (b₁, b₂)) :
    GrpStepDeriv (parallelBoundary ctx.toBoundary b₁, parallelBoundary ctx.toBoundary b₂) := by
  rcases d with ⟨steps, hOk, hit⟩
  cases steps with
  | nil =>
    rcases hit with ⟨o, hE⟩
    have h1 : Boundary.unit o = b₁ := congrArg Prod.fst hE
    have h2 : Boundary.unit o = b₂ := congrArg Prod.snd hE
    have hEq : b₁ = b₂ := h1.symm.trans h2
    subst hEq
    have hIso : GrpPortIso (ShapedBnd.par ctx (ShapedBnd.unit o)) (ShapedBnd.par ctx (ShapedBnd.unit o)) :=
      ⟨Bij.refl _, fun _ => rfl⟩
    refine ⟨[grpReindexPro (ShapedBnd.par ctx (ShapedBnd.unit o)) (ShapedBnd.par ctx (ShapedBnd.unit o))],
            fun R hR => by
              simp only [List.mem_singleton] at hR
              rw [hR]; exact .reindex hIso,
            ⟨PUnit.unit, ?_⟩⟩
    change (parallelBoundary ctx.toBoundary (Boundary.unit o),
            parallelBoundary ctx.toBoundary (Boundary.unit o)) = _
    rw [h1]
    rfl
  | cons P rest =>
    have hP : GrpValidStep P := hOk P (List.mem_cons_self ..)
    have hRestOk : ∀ Q, Q ∈ rest → GrpValidStep Q := fun Q hQ => hOk Q (List.mem_cons_of_mem P hQ)
    refine ⟨(P :: rest).map (frameMono ctx.toBoundary), ?_,
            frameReachesAux ctx P rest (grpValidStep_allBase hP) hRestOk hit⟩
    intro R hR
    rcases List.mem_map.mp hR with ⟨S, hS, rfl⟩
    exact .frame ctx (hOk S hS)

private def unitToParEmpty (u : GrpColorObj) :
    GrpPortIso (ShapedBnd.unit u) (ShapedBnd.par (ShapedBnd.unit u) ShapedBnd.empty) where
  bij :=
    { toFun := fun _ => .inl .unit
      invFun := fun | .inl _ => .unit | .inr e => PEmpty.elim e
      left_inv := fun _ => rfl
      right_inv := fun | .inl _ => rfl | .inr e => PEmpty.elim e }
  ports := fun _ => rfl

private def parUnitToPair (u v : GrpColorObj) :
    GrpPortIso (ShapedBnd.par (ShapedBnd.unit u) (ShapedBnd.unit v)) (ShapedBnd.pair u v) where
  bij :=
    { toFun := fun | .inl _ => ⟨false⟩ | .inr _ => ⟨true⟩
      invFun := fun | ⟨false⟩ => .inl .unit | ⟨true⟩ => .inr .unit
      left_inv := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl }
  ports := fun | .inl _ => rfl | .inr _ => rfl

private def grpSingleStep (P : Proarrow.{0, 0} GrpTree GrpTree) (hP : GrpValidStep P)
    {b : PolyStmt groupPolyDeduction} (hit : PolyChainReaches P b) : GrpStepDeriv b where
  steps   := [P]
  allOk   := fun R hR => by
    simp only [List.mem_singleton] at hR
    rw [hR]; exact hP
  reaches := hit

/-- Pair two global-point step derivations `∅ ⊢ [u]` and `∅ ⊢ [v]` into `∅ ⊢ (u, v)`. -/
def grpStepPair {u v : GrpColorObj}
    (d₁ : GrpStepDeriv (Boundary.empty, Boundary.unit u))
    (d₂ : GrpStepDeriv (Boundary.empty, Boundary.unit v)) :
    GrpStepDeriv (Boundary.empty, Boundary.pair u v) :=
  let r1 : GrpStepDeriv (Boundary.unit u, parallelBoundary (Boundary.unit u) Boundary.empty) :=
    grpSingleStep
      (grpReindexPro (ShapedBnd.unit u) (ShapedBnd.par (ShapedBnd.unit u) ShapedBnd.empty))
      (.reindex (unitToParEmpty u))
      ⟨PUnit.unit, rfl⟩
  let f2 := grpStepFrame (ShapedBnd.unit u) d₂
  let r2 : GrpStepDeriv (parallelBoundary (Boundary.unit u) (Boundary.unit v), Boundary.pair u v) :=
    grpSingleStep
      (grpReindexPro (ShapedBnd.par (ShapedBnd.unit u) (ShapedBnd.unit v)) (ShapedBnd.pair u v))
      (.reindex (parUnitToPair u v))
      ⟨PUnit.unit, rfl⟩
  grpStepComp d₁ (grpStepComp r1 (grpStepComp f2 r2))

/-- Single-step derivation from any `GrpRule`. -/
def grpRuleStep (r : GrpRule) : GrpStepDeriv r.edge :=
  grpSingleStep grpBasePro .base ⟨r, rfl⟩

/-- Derive `t₂ ≡ₙ t₁` from `t₁ ≡ₙ t₂`. -/
def grpSymm {n : Nat} {t₁ t₂ : GrpTerm n}
    (d : GrpStepDeriv (eqStmt ⟨n, t₁, t₂⟩)) :
    GrpStepDeriv (eqStmt ⟨n, t₂, t₁⟩) :=
  grpStepComp d (grpRuleStep (.eq_symm n t₁ t₂))

/-- Derive `t₁ ≡ₙ t₃` from `t₁ ≡ₙ t₂` and `t₂ ≡ₙ t₃`. -/
def grpTrans {n : Nat} {t₁ t₂ t₃ : GrpTerm n}
    (d₁ : GrpStepDeriv (eqStmt ⟨n, t₁, t₂⟩))
    (d₂ : GrpStepDeriv (eqStmt ⟨n, t₂, t₃⟩)) :
    GrpStepDeriv (eqStmt ⟨n, t₁, t₃⟩) :=
  grpStepComp (grpStepPair d₁ d₂) (grpRuleStep (.eq_trans n t₁ t₂ t₃))

/-- Derive `a₁ * b₁ ≡ₙ a₂ * b₂` from `a₁ ≡ₙ a₂` and `b₁ ≡ₙ b₂`. -/
def grpCongrMul {n : Nat} {a₁ a₂ b₁ b₂ : GrpTerm n}
    (da : GrpStepDeriv (eqStmt ⟨n, a₁, a₂⟩))
    (db : GrpStepDeriv (eqStmt ⟨n, b₁, b₂⟩)) :
    GrpStepDeriv (eqStmt ⟨n, .mul a₁ b₁, .mul a₂ b₂⟩) :=
  grpStepComp (grpStepPair da db) (grpRuleStep (.congr_mul n a₁ a₂ b₁ b₂))

/-- Derived uniqueness of right inverses inside `EquationalGroupSys`: `a * b ≡ₙ e` implies `a⁻¹ ≡ₙ b`. -/
def grpInvUnique {n : Nat} {a b : GrpTerm n}
    (hProd : GrpStepDeriv (eqStmt ⟨n, .mul a b, .one⟩)) :
    GrpStepDeriv (eqStmt ⟨n, .inv a, b⟩) :=
  let s1 := grpSymm (grpRuleStep (.mul_one n (.inv a)))
  let s2 := grpCongrMul (grpRuleStep (.eq_refl n (.inv a))) (grpSymm hProd)
  let s3 := grpSymm (grpRuleStep (.mul_assoc n (.inv a) a b))
  let s4 := grpCongrMul (grpRuleStep (.inv_mul n a)) (grpRuleStep (.eq_refl n b))
  let s5 := grpRuleStep (.one_mul n b)
  grpTrans s1 (grpTrans s2 (grpTrans s3 (grpTrans s4 s5)))

/-- Positive proof point inhabiting `(x * y)⁻¹ ≡₂ y⁻¹ * x⁻¹` inside `EquationalGroupSys`. -/
def prove_invMul : groupMathSys.Prove invMulGoal :=
  let x := varX
  let y := varY
  let p1 := grpRuleStep (.mul_assoc 2 x y (.mul (.inv y) (.inv x)))
  let q1 := grpSymm (grpRuleStep (.mul_assoc 2 y (.inv y) (.inv x)))
  let q2 := grpCongrMul (grpRuleStep (.mul_inv 2 y)) (grpRuleStep (.eq_refl 2 (.inv x)))
  let q3 := grpRuleStep (.one_mul 2 (.inv x))
  let p2 := grpCongrMul (grpRuleStep (.eq_refl 2 x)) (grpTrans q1 (grpTrans q2 q3))
  let p3 := grpRuleStep (.mul_inv 2 x)
  (grpInvUnique (grpTrans p1 (grpTrans p2 p3))).toProve

/- ## 3. Finite Non-Abelian `S₃` (`Fin 3` Permutation) Model & `VirtualCell` Countermodel -/

/-- The 6 elements of the non-abelian symmetric group `S₃` acting on `Fin 3`. -/
inductive S3 where
  | id
  | s01
  | s12
  | s02
  | c012
  | c021
  deriving Repr, DecidableEq, Inhabited

/-- Faithful permutation action of `S3` on `Fin 3`. -/
def S3.act : S3 → Fin 3 → Fin 3
  | .id,   x => x
  | .s01,  ⟨0, _⟩ => ⟨1, by decide⟩
  | .s01,  ⟨1, _⟩ => ⟨0, by decide⟩
  | .s01,  ⟨2, _⟩ => ⟨2, by decide⟩
  | .s12,  ⟨0, _⟩ => ⟨0, by decide⟩
  | .s12,  ⟨1, _⟩ => ⟨2, by decide⟩
  | .s12,  ⟨2, _⟩ => ⟨1, by decide⟩
  | .s02,  ⟨0, _⟩ => ⟨2, by decide⟩
  | .s02,  ⟨1, _⟩ => ⟨1, by decide⟩
  | .s02,  ⟨2, _⟩ => ⟨0, by decide⟩
  | .c012, ⟨0, _⟩ => ⟨1, by decide⟩
  | .c012, ⟨1, _⟩ => ⟨2, by decide⟩
  | .c012, ⟨2, _⟩ => ⟨0, by decide⟩
  | .c021, ⟨0, _⟩ => ⟨2, by decide⟩
  | .c021, ⟨1, _⟩ => ⟨0, by decide⟩
  | .c021, ⟨2, _⟩ => ⟨1, by decide⟩

/-- Composition product on `S3` (`(a.mul b).act x = a.act (b.act x)`). -/
def S3.mul : S3 → S3 → S3
  | .id,   b     => b
  | a,     .id   => a
  | .s01,  .s01  => .id
  | .s01,  .s12  => .c012
  | .s01,  .s02  => .c021
  | .s01,  .c012 => .s12
  | .s01,  .c021 => .s02
  | .s12,  .s01  => .c021
  | .s12,  .s12  => .id
  | .s12,  .s02  => .c012
  | .s12,  .c012 => .s02
  | .s12,  .c021 => .s01
  | .s02,  .s01  => .c012
  | .s02,  .s12  => .c021
  | .s02,  .s02  => .id
  | .s02,  .c012 => .s01
  | .s02,  .c021 => .s12
  | .c012, .s01  => .s02
  | .c012, .s12  => .s01
  | .c012, .s02  => .s12
  | .c012, .c012 => .c021
  | .c012, .c021 => .id
  | .c021, .s01  => .s12
  | .c021, .s12  => .s02
  | .c021, .s02  => .s01
  | .c021, .c012 => .id
  | .c021, .c021 => .c012

/-- Inverse operation on `S3`. -/
def S3.inv : S3 → S3
  | .id   => .id
  | .s01  => .s01
  | .s12  => .s12
  | .s02  => .s02
  | .c012 => .c021
  | .c021 => .c012

/-- Complete enumeration of all 6 elements of `S3`. -/
def s3All : List S3 := [.id, .s01, .s12, .s02, .c012, .c021]

private theorem mem_s3All (g : S3) : g ∈ s3All := by
  cases g <;> simp [s3All]

private theorem s3_act_injective {a b : S3} (h : ∀ x : Fin 3, a.act x = b.act x) : a = b := by
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  cases a <;> cases b <;> simp [S3.act] at h0 h1 <;> rfl

private theorem s3_act_mul (a b : S3) (x : Fin 3) : (a.mul b).act x = a.act (b.act x) := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => cases a <;> cases b <;> rfl
  | 1, _ => cases a <;> cases b <;> rfl
  | 2, _ => cases a <;> cases b <;> rfl

private theorem s3_mul_assoc (a b c : S3) : (a.mul b).mul c = a.mul (b.mul c) :=
  s3_act_injective fun x => by simp only [s3_act_mul]

private theorem s3_one_mul (a : S3) : S3.id.mul a = a := by cases a <;> rfl
private theorem s3_mul_one (a : S3) : a.mul S3.id = a := by cases a <;> rfl
private theorem s3_inv_mul (a : S3) : a.inv.mul a = S3.id := by cases a <;> rfl
private theorem s3_mul_inv (a : S3) : a.mul a.inv = S3.id := by cases a <;> rfl

/-- Evaluate a `GrpTerm n` inside `S3` under variable assignment `ρ : Fin n → S3`. -/
def evalS3 {n : Nat} (ρ : Fin n → S3) : GrpTerm n → S3
  | .var i   => ρ i
  | .one     => .id
  | .inv t   => (evalS3 ρ t).inv
  | .mul a b => (evalS3 ρ a).mul (evalS3 ρ b)

private theorem evalS3_subst {n m : Nat} (σ : Fin n → GrpTerm m) (τ : Fin m → S3) (t : GrpTerm n) :
    evalS3 τ (t.subst σ) = evalS3 (fun i => evalS3 τ (σ i)) t := by
  induction t with
  | var i => rfl
  | one => rfl
  | inv u ih => dsimp only [GrpTerm.subst, evalS3]; rw [ih]
  | mul a b iha ihb => dsimp only [GrpTerm.subst, evalS3]; rw [iha, ihb]

/-- Total computable universal quantifier over all `Fin n → S3` assignments. -/
def forallS3 : (n : Nat) → ((Fin n → S3) → Bool) → Bool
  | 0, P     => P Fin.elim0
  | n + 1, P => s3All.all fun g => forallS3 n fun ρ => P (Fin.cases g ρ)

private theorem list_all_eq_true_iff {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p = true ↔ ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨hHd, hTl⟩ x (rfl | hMem)
      · exact hHd
      · exact hTl x hMem
    · intro h
      exact ⟨h hd (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩

private theorem forallS3_eq_true_iff :
    ∀ (n : Nat) (P : (Fin n → S3) → Bool),
      forallS3 n P = true ↔ ∀ ρ : Fin n → S3, P ρ = true
  | 0, P => by
    constructor
    · intro h ρ
      have hEq : ρ = Fin.elim0 := funext fun i => Fin.elim0 i
      rw [hEq]; exact h
    · intro h; exact h Fin.elim0
  | n + 1, P => by
    dsimp only [forallS3]
    rw [list_all_eq_true_iff]
    constructor
    · intro h ρ
      have hSub := (forallS3_eq_true_iff n (fun ρ' => P (Fin.cases (ρ 0) ρ'))).mp
        (h (ρ 0) (mem_s3All (ρ 0))) (fun i => ρ i.succ)
      have hRho : Fin.cases (ρ 0) (fun i => ρ i.succ) = ρ :=
        funext fun j => by
          refine Fin.cases rfl (fun _ => rfl) j
      rw [hRho] at hSub
      exact hSub
    · intro h g _
      exact (forallS3_eq_true_iff n (fun ρ' => P (Fin.cases g ρ'))).mpr fun ρ' => h (Fin.cases g ρ')

/-- Total computable `S3` validity test for any formal group equation `e : GrpEq`. -/
def holdsInS3 (e : GrpEq) : Bool :=
  forallS3 e.arity (fun ρ => decide (evalS3 ρ e.lhs = evalS3 ρ e.rhs))

/-- Semantic characterization: `holdsInS3 e = true` iff `e` holds under every `S3` valuation. -/
theorem holdsInS3_eq_true_iff (e : GrpEq) :
    holdsInS3 e = true ↔ ∀ ρ : Fin e.arity → S3, evalS3 ρ e.lhs = evalS3 ρ e.rhs := by
  dsimp only [holdsInS3]
  rw [forallS3_eq_true_iff]
  constructor
  · intro h ρ; exact of_decide_eq_true (h ρ)
  · intro h ρ; exact decide_eq_true (h ρ)

/-- Color-object interpretation into `Bool`: sort `0` is inhabited (`true`), equations map to `holdsInS3`. -/
def evalObjS3 : GrpColorObj → Bool
  | .sort0 => true
  | .eq1 e => holdsInS3 e

/-- Color-preserving semantic interpretation `ColorMap GrpTree BoolTree` via `S3`. -/
def s3ColorMap : ColorMap.{0, 0} GrpTree BoolTree :=
  monoColorMap evalObjS3

/-- Truth-preservation invariant on `Bool`-colored boundaries: if all premises hold, all conclusions hold. -/
def PreservesTruth (b₁ b₂ : Boundary.{0, 0} Bool) : Prop :=
  (∀ i, b₁.2 i = true) → (∀ j, b₂.2 j = true)

private theorem preservesTruth_refl (b : Boundary.{0, 0} Bool) : PreservesTruth b b :=
  fun h => h

private theorem preservesTruth_trans {b₁ b₂ b₃ : Boundary.{0, 0} Bool}
    (h₁ : PreservesTruth b₁ b₂) (h₂ : PreservesTruth b₂ b₃) : PreservesTruth b₁ b₃ :=
  fun h => h₂ (h₁ h)

private theorem preservesTruth_frame (ctx : Boundary.{0, 0} Bool) {b₁ b₂ : Boundary.{0, 0} Bool}
    (h : PreservesTruth b₁ b₂) :
    PreservesTruth (parallelBoundary ctx b₁) (parallelBoundary ctx b₂) := by
  intro hIn j
  cases j with
  | inl i => exact hIn (.inl i)
  | inr k => exact h (fun i => hIn (.inr i)) k

private theorem grpRule_preservesTruth (r : GrpRule) :
    PreservesTruth ((r.shapedEdge.1.map evalObjS3).toBoundary)
                   ((r.shapedEdge.2.map evalObjS3).toBoundary) := by
  cases r with
  | termOne => intro _ _; rfl
  | termInv => intro _ _; rfl
  | termMul => intro _ _; rfl
  | mul_assoc n a b c =>
    intro _ _
    exact (holdsInS3_eq_true_iff _).mpr fun ρ => s3_mul_assoc (evalS3 ρ a) (evalS3 ρ b) (evalS3 ρ c)
  | one_mul n a =>
    intro _ _
    exact (holdsInS3_eq_true_iff _).mpr fun ρ => s3_one_mul (evalS3 ρ a)
  | mul_one n a =>
    intro _ _
    exact (holdsInS3_eq_true_iff _).mpr fun ρ => s3_mul_one (evalS3 ρ a)
  | inv_mul n a =>
    intro _ _
    exact (holdsInS3_eq_true_iff _).mpr fun ρ => s3_inv_mul (evalS3 ρ a)
  | mul_inv n a =>
    intro _ _
    exact (holdsInS3_eq_true_iff _).mpr fun ρ => s3_mul_inv (evalS3 ρ a)
  | eq_refl n t =>
    intro _ _
    exact (holdsInS3_eq_true_iff _).mpr fun _ => rfl
  | eq_symm n t₁ t₂ =>
    intro hIn _
    have h1 := (holdsInS3_eq_true_iff _).mp (hIn PUnit.unit)
    exact (holdsInS3_eq_true_iff _).mpr fun ρ => (h1 ρ).symm
  | eq_trans n t₁ t₂ t₃ =>
    intro hIn _
    have h1 := (holdsInS3_eq_true_iff _).mp (hIn ⟨false⟩)
    have h2 := (holdsInS3_eq_true_iff _).mp (hIn ⟨true⟩)
    exact (holdsInS3_eq_true_iff _).mpr fun ρ => (h1 ρ).trans (h2 ρ)
  | congr_mul n a₁ a₂ b₁ b₂ =>
    intro hIn _
    have ha := (holdsInS3_eq_true_iff _).mp (hIn ⟨false⟩)
    have hb := (holdsInS3_eq_true_iff _).mp (hIn ⟨true⟩)
    exact (holdsInS3_eq_true_iff _).mpr fun ρ => by
      dsimp only [evalS3]; rw [ha ρ, hb ρ]
  | congr_inv n a₁ a₂ =>
    intro hIn _
    have ha := (holdsInS3_eq_true_iff _).mp (hIn PUnit.unit)
    exact (holdsInS3_eq_true_iff _).mpr fun ρ => by
      dsimp only [evalS3]; rw [ha ρ]
  | subst_eq n m σ t₁ t₂ =>
    intro hIn _
    have h1 := (holdsInS3_eq_true_iff _).mp (hIn PUnit.unit)
    exact (holdsInS3_eq_true_iff _).mpr fun τ => by
      rw [evalS3_subst, evalS3_subst]
      exact h1 (fun i => evalS3 τ (σ i))

private theorem grpStep_sound {P : Proarrow.{0, 0} GrpTree GrpTree}
    (hStep : GrpValidStep P) :
    Nonempty (PolyProfunctorMap s3ColorMap.sub s3ColorMap.sub P (safeShapedModel PreservesTruth)) := by
  induction hStep with
  | base =>
    refine ⟨.mk
      (fun r => ⟨(r.shapedEdge.1.map evalObjS3, r.shapedEdge.2.map evalObjS3),
                 grpRule_preservesTruth r⟩)
      (fun r => PolyArrowMap.baseOfEq s3ColorMap.sub s3ColorMap.sub rfl)⟩
  | id =>
    exact ⟨nil_safeShapedModel evalObjS3 PreservesTruth preservesTruth_refl⟩
  | @reindex b₁ b₂ iso =>
    refine ⟨.mk
      (fun _ => ⟨(b₁.map evalObjS3, b₂.map evalObjS3), fun hIn j => by
        have h1 := hIn (iso.bij.symm j)
        dsimp only [ShapedBnd.toBoundary, ShapedBnd.map] at h1 ⊢
        have hP := congrArg evalObjS3 (iso.ports (iso.bij.symm j))
        have hR : iso.bij (iso.bij.symm j) = j := iso.bij.right_inv j
        rw [hR] at hP
        exact hP.symm.trans h1⟩)
      (fun _ => PolyArrowMap.baseOfEq s3ColorMap.sub s3ColorMap.sub rfl)⟩
  | @frame ctx Q _ ih =>
    rcases ih with ⟨pm⟩
    exact ⟨frameMono_safeShapedModel evalObjS3 PreservesTruth preservesTruth_frame ctx pm⟩

private theorem grpEvalAux_sound {rest : ProChain.{0, 0} GrpTree GrpTree}
    (hRest : GrpValidChain rest) :
    ∀ {P : Proarrow.{0, 0} GrpTree GrpTree},
      Nonempty (PolyProfunctorMap s3ColorMap.sub s3ColorMap.sub P (safeShapedModel PreservesTruth)) →
      Nonempty (PolyProfunctorMap s3ColorMap.sub s3ColorMap.sub
        (evalChainAux P rest) (safeShapedModel PreservesTruth)) := by
  induction hRest with
  | nil => intro P hP; exact hP
  | cons hQ _ ih =>
    intro P hP
    rcases hP with ⟨pmP⟩
    rcases ih (grpStep_sound hQ) with ⟨pmRest⟩
    exact ⟨vcomp_safeShapedModel evalObjS3 PreservesTruth preservesTruth_trans pmP pmRest⟩

/-- Soundness `VirtualCell` theorem: every legal derivation chain in `EquationalGroupSys`
    projects along `s3ColorMap` into `safeShapedModel PreservesTruth`. -/
theorem grpValidChain_sound {ch : ProChain.{0, 0} GrpTree GrpTree}
    (hCh : GrpValidChain ch) :
    Nonempty (VirtualCell s3ColorMap s3ColorMap ch (safeShapedModel PreservesTruth)) := by
  cases hCh with
  | nil => exact ⟨nil_safeShapedModel evalObjS3 PreservesTruth preservesTruth_refl⟩
  | cons hP hRest => exact grpEvalAux_sound hRest (grpStep_sound hP)

/-- Witness assignment `(x ↦ (0 1), y ↦ (1 2))` in `S3` falsifying `x * y = y * x`. -/
def nonCommAssign : Fin 2 → S3
  | ⟨0, _⟩ => .s01
  | ⟨1, _⟩ => .s12

/-- Proof that `commEq` evaluates to `false` in `S3`. -/
theorem holdsInS3_commEq_false : holdsInS3 commEq = false := by
  cases h : holdsInS3 commEq with
  | false => rfl
  | true =>
    have hAll := (holdsInS3_eq_true_iff commEq).mp h nonCommAssign
    have hBad : S3.c012 = S3.c021 := hAll
    cases hBad

/-- Countermodel Refutation Theorem: `x * y ≡₂ y * x` is unprovable in `EquationalGroupSys`,
    proven via `refute_by_virtual_countermodel` with the non-abelian `S3` `VirtualCell` countermodel. -/
theorem refute_comm : groupMathSys.Refute commGoal := by
  refine refute_by_virtual_countermodel
    s3ColorMap
    (safeShapedModel PreservesTruth)
    (fun hValid => grpValidChain_sound hValid)
    commGoal
    ?_
  rintro ⟨⟨s, t⟩, hPres⟩ hEq
  have h1 : s.toBoundary = Boundary.map evalObjS3 Boundary.empty := congrArg Prod.fst hEq
  have h2 : t.toBoundary = Boundary.map evalObjS3 (Boundary.unit (.eq1 commEq)) := congrArg Prod.snd hEq
  rw [h1, h2] at hPres
  have hTrue : holdsInS3 commEq = true := hPres (fun i => PEmpty.elim i) PUnit.unit
  have hBad : true = false := hTrue.symm.trans holdsInS3_commEq_false
  exact Bool.noConfusion hBad

end LojitaSys.MathSystem.EquationalGroupSys
