import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaKernel.Kernel
import LojitaSys.MathSystem.Base

namespace LojitaSys.MathSystem.Proofs
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaKernel.Kernel LojitaSys.MathSystem.Base

/- ## 1. Universal Countermodel Refutation via `VirtualCell` -/

/-- Universal Countermodel Refutation Theorem (`VirtualCell` Semantic Elimination):
    Given any color-preserving projection `cm : ColorMap D.tree modelTree` and model invariant
    `safeModel : Proarrow modelTree modelTree` such that every `ValidWiring` chain admits a
    `VirtualCell cm cm ch safeModel`, if the projected target boundary cannot appear in `safeModel`,
    then `D.toMathSystem.Refute b` holds automatically. -/
theorem refute_by_virtual_countermodel.{u, w} {D : PolyDeductionSystem.{u, w}}
    {modelTree : ColorTree.{u, w}}
    (cm : ColorMap D.tree modelTree)
    (safeModel : Proarrow modelTree modelTree)
    (hSound : ∀ {ch}, D.ValidWiring ch → Nonempty (VirtualCell cm cm ch safeModel))
    (b : PolyStmt D)
    (hImpossible : match safeModel with
      | .mk Km hetM => ∀ km : Km, (hetM km).edge ≠ Hyperedge.map cm.mapObj cm.mapObj b) :
    D.toMathSystem.Refute b := by
  intro ⟨ch, hValid, hit⟩
  rcases hSound hValid with ⟨cell⟩
  dsimp only [VirtualCell] at cell
  cases hEv : evalChain ch with
  | mk K het =>
    rw [hEv] at hit cell
    rcases hit with ⟨k, hEdge⟩
    cases safeModel with
    | mk Km hetM =>
      cases cell with
      | mk mapK hetMap =>
        have hMapped := PolyArrowMap.edge_eq (hetMap k)
        have hEq : Hyperedge.map cm.mapObj cm.mapObj b = (hetM (mapK k)).edge := by
          rw [← hEdge]; exact hMapped
        exact hImpossible (mapK k) hEq.symm

/-- Chain-indexed variant of `refute_by_virtual_countermodel`, allowing the target invariant
    `safeModel` to depend on the evaluated chain (matching `LojitaCtx.Oracle.Base`). -/
theorem refute_by_virtual_countermodel_indexed.{u, w} {D : PolyDeductionSystem.{u, w}}
    {modelTree : ColorTree.{u, w}}
    (cm : ColorMap D.tree modelTree)
    (safeModel : ProChain.{u, w} D.tree D.tree → Proarrow modelTree modelTree)
    (hSound : ∀ {ch}, D.ValidWiring ch → Nonempty (VirtualCell cm cm ch (safeModel ch)))
    (b : PolyStmt D)
    (hImpossible : ∀ ch, D.ValidWiring ch →
      match safeModel ch with
      | .mk Km hetM => ∀ km : Km, (hetM km).edge ≠ Hyperedge.map cm.mapObj cm.mapObj b) :
    D.toMathSystem.Refute b := by
  intro ⟨ch, hValid, hit⟩
  rcases hSound hValid with ⟨cell⟩
  have hImp := hImpossible ch hValid
  dsimp only [VirtualCell] at cell
  cases hEv : evalChain ch with
  | mk K het =>
    rw [hEv] at hit cell
    rcases hit with ⟨k, hEdge⟩
    cases hM : safeModel ch with
    | mk Km hetM =>
      rw [hM] at cell hImp
      cases cell with
      | mk mapK hetMap =>
        have hMapped := PolyArrowMap.edge_eq (hetMap k)
        have hEq : Hyperedge.map cm.mapObj cm.mapObj b = (hetM (mapK k)).edge := by
          rw [← hEdge]; exact hMapped
        exact hImp (mapK k) hEq.symm

/- ## 2. Sequential Cut Composition & Internal-Absurdity Consistency Lemma -/

/-- Extract the `isLifted` tag of a `PolyChainReaches` witness inside a `Proarrow`. -/
def proReachesIsLifted.{u, w} {c : ColorTree.{u, w}} {b : Hyperedge.{w, w, w} c.Obj c.Obj} :
    (P : Proarrow.{u, w} c c) → PolyChainReaches P b → Bool
  | .mk _ het => fun ⟨k, _⟩ => (het k).isLifted

/-- Predicate asserting that every arrow in a `Proarrow` is a 1-layer `.base` hyperedge. -/
def ProAllBase.{u, w} {c₁ c₂ : ColorTree.{u, w}} : Proarrow.{u, w} c₁ c₂ → Prop
  | .mk _ het => ∀ k, (het k).isLifted = false

private def HasArrowWith.{u, w} {c₁ c₂ : ColorTree.{u, w}}
    (P : Proarrow.{u, w} c₁ c₂) (flg : Bool)
    (bIn : Boundary.{w, w} c₁.Obj) (bOut : Boundary.{w, w} c₂.Obj) : Type w :=
  match P with
  | .mk K het => { k : K // (het k).isLifted = flg ∧ (het k).edge = (bIn, bOut) }

private theorem composeArrow_props.{u, w}
    {S M T : Type w} {c₁ : S → ColorTree.{u, w}} {c₂ : M → ColorTree.{u, w}} {c₃ : T → ColorTree.{u, w}}
    (a₁ : PolyArrow c₁ c₂) (a₂ : PolyArrow c₂ c₃) (comp : Composable a₁ a₂) :
    (composeArrow a₁ a₂ comp).isLifted = a₁.isLifted ∧
    (composeArrow a₁ a₂ comp).edge = (a₁.edge.1, a₂.edge.2) := by
  cases a₁ with
  | base e₁ =>
    cases a₂ with
    | base e₂ => exact ⟨rfl, rfl⟩
    | lifted _ _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
  | lifted e₁ _ =>
    cases a₂ with
    | base _ => rcases comp with ⟨⟨⟨hKind, _⟩⟩⟩; exact Bool.noConfusion hKind
    | lifted e₂ _ => exact ⟨rfl, rfl⟩

private def vcompHasArrowWith.{u, w} {c₁ c₂ c₃ : ColorTree.{u, w}}
    {P₁ : Proarrow.{u, w} c₁ c₂} {P₂ : Proarrow.{u, w} c₂ c₃}
    {flg : Bool} {b₁ : Boundary.{w, w} c₁.Obj} {b₂ : Boundary.{w, w} c₂.Obj} {b₃ : Boundary.{w, w} c₃.Obj}
    (h₁ : HasArrowWith P₁ flg b₁ b₂) (h₂ : HasArrowWith P₂ flg b₂ b₃) :
    HasArrowWith (vcompProf P₁ P₂) flg b₁ b₃ := by
  cases P₁ with
  | mk K₁ het₁ =>
    cases P₂ with
    | mk K₂ het₂ =>
      rcases h₁ with ⟨k₁, hL₁, hE₁⟩
      rcases h₂ with ⟨k₂, hL₂, hE₂⟩
      have hComp : Composable (het₁ k₁) (het₂ k₂) :=
        ⟨⟨⟨hL₁.trans hL₂.symm, (congrArg Prod.snd hE₁).trans (congrArg Prod.fst hE₂).symm⟩⟩⟩
      refine ⟨⟨k₁, k₂, hComp⟩, ?_, ?_⟩
      · exact (composeArrow_props (het₁ k₁) (het₂ k₂) hComp).1.trans hL₁
      · have hE := (composeArrow_props (het₁ k₁) (het₂ k₂) hComp).2
        rw [hE₁, hE₂] at hE
        exact hE

private theorem companion_id_edge_eq.{u, w} (c : ColorTree.{u, w}) :
    match companion (ColorMap.id c) with
    | .mk K het => ∀ k : K, (het k).edge.1 = (het k).edge.2 := by
  cases c with
  | point val =>
    intro k; rfl
  | color O sub =>
    intro o
    dsimp only [companion, ColorMap.id]
    split <;> rfl

private def evalChainAux_append_hasArrow.{u, w} :
    {c₁ c₂ c₃ c₄ c₅ : ColorTree.{u, w}} →
    (P : Proarrow.{u, w} c₁ c₂) → (rest₁ : ProChain.{u, w} c₂ c₃) →
    (Q : Proarrow.{u, w} c₃ c₄) → (rest₂ : ProChain.{u, w} c₄ c₅) →
    {flg : Bool} →
    {b₁ : Boundary.{w, w} c₁.Obj} → {b₂ : Boundary.{w, w} c₃.Obj} → {b₃ : Boundary.{w, w} c₅.Obj} →
    HasArrowWith (evalChainAux P rest₁) flg b₁ b₂ →
    HasArrowWith (evalChainAux Q rest₂) flg b₂ b₃ →
    HasArrowWith (evalChainAux P (rest₁.append (.cons Q rest₂))) flg b₁ b₃
  | _, _, _, _, _, _, .nil _, _, _, _, _, _, _, h₁, h₂ =>
    vcompHasArrowWith h₁ h₂
  | _, _, _, _, _, P, .cons R r, Q, rest₂, flg, b₁, b₂, _, h₁, h₂ => by
    dsimp only [ProChain.append, evalChainAux] at h₁ ⊢
    cases P with
    | mk KP hetP =>
      cases hEvR : evalChainAux R r with
      | mk KR hetR =>
        rw [hEvR] at h₁
        rcases h₁ with ⟨⟨kP, kR, comp⟩, hL, hE⟩
        have hProps := composeArrow_props (hetP kP) (hetR kR) comp
        have hLP : (hetP kP).isLifted = flg := hProps.1.symm.trans hL
        have hLR : (hetR kR).isLifted = flg := comp.down.down.1.symm.trans hLP
        have hMidEq : (hetP kP).edge.2 = (hetR kR).edge.1 := comp.down.down.2
        have hInEq : (hetP kP).edge.1 = b₁ := (congrArg Prod.fst hProps.2).symm.trans (congrArg Prod.fst hE)
        have hOutEq : (hetR kR).edge.2 = b₂ := (congrArg Prod.snd hProps.2).symm.trans (congrArg Prod.snd hE)
        have hRecR : HasArrowWith (evalChainAux R r) flg (hetP kP).edge.2 b₂ := by
          rw [hEvR]
          exact ⟨kR, hLR, Prod.ext hMidEq.symm hOutEq⟩
        have hTail := evalChainAux_append_hasArrow R r Q rest₂ hRecR h₂
        have hHead : HasArrowWith (PolyProfunctor.mk KP hetP) flg b₁ (hetP kP).edge.2 :=
          ⟨kP, hLP, Prod.ext hInEq rfl⟩
        exact vcompHasArrowWith hHead hTail

private def hasArrowWithOfReaches.{u, w} {c : ColorTree.{u, w}}
    {b₁ b₂ : Boundary.{w, w} c.Obj} (P : Proarrow.{u, w} c c)
    (hit : PolyChainReaches P (b₁, b₂)) :
    HasArrowWith P (proReachesIsLifted P hit) b₁ b₂ := by
  cases P with
  | mk K het =>
    rcases hit with ⟨k, hE⟩
    exact ⟨k, rfl, hE⟩

/-- Sequential cut composition of two `PolyDerivation`s sharing an intermediate boundary `bMid`
    and agreeing on their `isLifted` layer flag. -/
def PolyDerivation.comp.{u, w} {D : PolyDeductionSystem.{u, w}}
    {bIn bMid bOut : Boundary.{w, w} D.tree.Obj}
    (d₁ : D.toMathSystem.Prove (bIn, bMid))
    (d₂ : D.toMathSystem.Prove (bMid, bOut))
    (hSameKind : proReachesIsLifted (evalChain d₁.chain) d₁.hit =
                 proReachesIsLifted (evalChain d₂.chain) d₂.hit) :
    D.toMathSystem.Prove (bIn, bOut) := by
  rcases d₁ with ⟨ch₁, hV₁, hit₁⟩
  rcases d₂ with ⟨ch₂, hV₂, hit₂⟩
  cases ch₁ with
  | nil _ =>
    have hCompEq := companion_id_edge_eq D.tree
    dsimp only [evalChain] at hit₁ hSameKind
    cases hId : companion (ColorMap.id D.tree) with
    | mk K het =>
      rw [hId] at hit₁ hCompEq
      rcases hit₁ with ⟨k, hEdge⟩
      have hBM : bIn = bMid :=
        (congrArg Prod.fst hEdge).symm.trans ((hCompEq k).trans (congrArg Prod.snd hEdge))
      subst hBM
      exact ⟨ch₂, hV₂, hit₂⟩
  | cons P rest₁ =>
    cases ch₂ with
    | nil _ =>
      have hCompEq := companion_id_edge_eq D.tree
      dsimp only [evalChain] at hit₂ hSameKind
      cases hId : companion (ColorMap.id D.tree) with
      | mk K het =>
        rw [hId] at hit₂ hCompEq
        rcases hit₂ with ⟨k, hEdge⟩
        have hMO : bMid = bOut :=
          (congrArg Prod.fst hEdge).symm.trans ((hCompEq k).trans (congrArg Prod.snd hEdge))
        subst hMO
        exact ⟨.cons P rest₁, hV₁, hit₁⟩
    | cons Q rest₂ =>
      have hValid : D.ValidWiring ((ProChain.cons P rest₁).append (.cons Q rest₂)) :=
        D.valid_append hV₁ hV₂
      dsimp only [evalChain] at hit₁ hit₂ hSameKind
      have h₁ := hasArrowWithOfReaches (evalChainAux P rest₁) hit₁
      have h₂raw := hasArrowWithOfReaches (evalChainAux Q rest₂) hit₂
      have h₂ : HasArrowWith (evalChainAux Q rest₂) (proReachesIsLifted (evalChainAux P rest₁) hit₁) bMid bOut :=
        hSameKind ▸ h₂raw
      have hRes := evalChainAux_append_hasArrow P rest₁ Q rest₂ h₁ h₂
      refine ⟨(ProChain.cons P rest₁).append (.cons Q rest₂), hValid, ?_⟩
      dsimp only [ProChain.append, evalChain]
      cases hEv : evalChainAux P (rest₁.append (.cons Q rest₂)) with
      | mk K het =>
        rw [hEv] at hRes
        exact ⟨hRes.1, hRes.2.2⟩

/-- Internal-Absurdity Consistency Cut Lemma:
    If `D` is consistent (`Refute (∅, [bot])`) and derives absurdity from `q` (`Prove ([q], [bot])`)
    with uniform arrow layer tag, then `D` refutes `q` (`Refute (∅, [q])`). -/
theorem refute_by_internal_absurdity.{u, w} {D : PolyDeductionSystem.{u, w}}
    (q bot : D.tree.Obj)
    (hConsistent : D.toMathSystem.Refute (Boundary.empty, Boundary.unit bot))
    (dAbsurd : D.toMathSystem.Prove (Boundary.unit q, Boundary.unit bot))
    (hUniform : ∀ (d : D.toMathSystem.Prove (Boundary.empty, Boundary.unit q)),
      proReachesIsLifted (evalChain d.chain) d.hit =
      proReachesIsLifted (evalChain dAbsurd.chain) dAbsurd.hit) :
    D.toMathSystem.Refute (Boundary.empty, Boundary.unit q) :=
  fun d => hConsistent (PolyDerivation.comp d dAbsurd (hUniform d))

private theorem proReachesIsLifted_of_allBase.{u, w} {c : ColorTree.{u, w}}
    {b : Hyperedge.{w, w, w} c.Obj c.Obj} :
    (P : Proarrow.{u, w} c c) → ProAllBase P → (hit : PolyChainReaches P b) →
    proReachesIsLifted P hit = false
  | .mk _ _ => fun hB ⟨k, _⟩ => hB k

/-- Specialized internal-absurdity cut lemma for 1-layer `.base` `PolyDeductionSystem`s,
    automatically discharging arrow-layer uniformity. -/
theorem refute_by_internal_absurdity_base.{u, w} {D : PolyDeductionSystem.{u, w}}
    (hBase : ∀ {ch}, D.ValidWiring ch → ProAllBase (evalChain ch))
    (q bot : D.tree.Obj)
    (hConsistent : D.toMathSystem.Refute (Boundary.empty, Boundary.unit bot))
    (dAbsurd : D.toMathSystem.Prove (Boundary.unit q, Boundary.unit bot)) :
    D.toMathSystem.Refute (Boundary.empty, Boundary.unit q) :=
  refute_by_internal_absurdity q bot hConsistent dAbsurd fun d =>
    (proReachesIsLifted_of_allBase (evalChain d.chain) (hBase d.isValid) d.hit).trans
      (proReachesIsLifted_of_allBase (evalChain dAbsurd.chain) (hBase dAbsurd.isValid) dAbsurd.hit).symm

/- ## 3. Functorial Transport of `Prove` / `Refute` & `Task` Bridge -/

/-- Covariant transport of proof points along a `MathSystemHom`. -/
def MathSystemHom.mapProve.{u₁, v₁, u₂, v₂}
    {M₁ : MathSystem.{u₁, v₁}} {M₂ : MathSystem.{u₂, v₂}}
    (h : MathSystemHom M₁ M₂) (s : M₁.Stmt) (w : M₁.Prove s) : M₂.Prove (h.mapStmt s) :=
  h.mapPoint s w

/-- Contravariant transport of refutations along a `MathSystemHom`:
    refuting `h.mapStmt s` in `M₂` immediately refutes `s` in `M₁`. -/
theorem MathSystemHom.pullbackRefute.{u₁, v₁, u₂, v₂}
    {M₁ : MathSystem.{u₁, v₁}} {M₂ : MathSystem.{u₂, v₂}}
    (h : MathSystemHom M₁ M₂) (s : M₁.Stmt) (r : M₂.Refute (h.mapStmt s)) : M₁.Refute s :=
  fun w => r (h.mapPoint s w)

theorem MathSystemHom.id_comp.{u₁, v₁, u₂, v₂}
    {M₁ : MathSystem.{u₁, v₁}} {M₂ : MathSystem.{u₂, v₂}}
    (h : MathSystemHom M₁ M₂) : (MathSystemHom.id M₂).comp h = h :=
  rfl

theorem MathSystemHom.comp_id.{u₁, v₁, u₂, v₂}
    {M₁ : MathSystem.{u₁, v₁}} {M₂ : MathSystem.{u₂, v₂}}
    (h : MathSystemHom M₁ M₂) : h.comp (MathSystemHom.id M₁) = h :=
  rfl

theorem MathSystemHom.comp_assoc.{u₁, v₁, u₂, v₂, u₃, v₃, u₄, v₄}
    {M₁ : MathSystem.{u₁, v₁}} {M₂ : MathSystem.{u₂, v₂}}
    {M₃ : MathSystem.{u₃, v₃}} {M₄ : MathSystem.{u₄, v₄}}
    (h₃ : MathSystemHom M₃ M₄) (h₂ : MathSystemHom M₂ M₃) (h₁ : MathSystemHom M₁ M₂) :
    (h₃.comp h₂).comp h₁ = h₃.comp (h₂.comp h₁) :=
  rfl

theorem MathSystemHom.mapProve_comp.{u₁, v₁, u₂, v₂, u₃, v₃}
    {M₁ : MathSystem.{u₁, v₁}} {M₂ : MathSystem.{u₂, v₂}} {M₃ : MathSystem.{u₃, v₃}}
    (g : MathSystemHom M₂ M₃) (f : MathSystemHom M₁ M₂) (s : M₁.Stmt) (w : M₁.Prove s) :
    MathSystemHom.mapProve (g.comp f) s w =
      MathSystemHom.mapProve g (f.mapStmt s) (MathSystemHom.mapProve f s w) :=
  rfl

theorem MathSystemHom.pullbackRefute_comp.{u₁, v₁, u₂, v₂, u₃, v₃}
    {M₁ : MathSystem.{u₁, v₁}} {M₂ : MathSystem.{u₂, v₂}} {M₃ : MathSystem.{u₃, v₃}}
    (g : MathSystemHom M₂ M₃) (f : MathSystemHom M₁ M₂) (s : M₁.Stmt)
    (r : M₃.Refute (g.mapStmt (f.mapStmt s))) :
    MathSystemHom.pullbackRefute (g.comp f) s r =
      MathSystemHom.pullbackRefute f s (MathSystemHom.pullbackRefute g (f.mapStmt s) r) :=
  rfl

theorem pullback_refute_iff.{u₁, u₂, v} (M : MathSystem.{u₂, v}) {S' : Type u₁}
    (f : S' → M.Stmt) (s : S') :
    (M.pullback f).Refute s ↔ M.Refute (f s) :=
  Iff.rfl

theorem restrict_refute_of_base.{u, v} (M : MathSystem.{u, v})
    (P : (s : M.Stmt) → M.Points s → Prop) (s : M.Stmt)
    (r : M.Refute s) : (M.restrict P).Refute s :=
  MathSystemHom.pullbackRefute (M.restrictHom P) s r

theorem prod_refute_left.{u₁, v₁, u₂, v₂}
    (M₁ : MathSystem.{u₁, v₁}) (M₂ : MathSystem.{u₂, v₂})
    (s₁ : M₁.Stmt) (s₂ : M₂.Stmt) (r : M₁.Refute s₁) :
    (M₁.prod M₂).Refute (s₁, s₂) :=
  MathSystemHom.pullbackRefute (M₁.prodFst M₂) (s₁, s₂) r

theorem prod_refute_right.{u₁, v₁, u₂, v₂}
    (M₁ : MathSystem.{u₁, v₁}) (M₂ : MathSystem.{u₂, v₂})
    (s₁ : M₁.Stmt) (s₂ : M₂.Stmt) (r : M₂.Refute s₂) :
    (M₁.prod M₂).Refute (s₁, s₂) :=
  MathSystemHom.pullbackRefute (M₁.prodSnd M₂) (s₁, s₂) r

theorem indexed_refute_iff.{ι, u, v} {I : Type ι} (fam : I → MathSystem.{u, v})
    (i : I) (s : (fam i).Stmt) :
    (MathSystem.indexed I fam).Refute ⟨i, s⟩ ↔ (fam i).Refute s :=
  Iff.rfl

/-- Bridge from a `MathSystem` proof point to a `LojitaKernel.Kernel.Sol` of `M.toTask s`. -/
def toTask_sol_of_prove.{v} (M : MathSystem.{v, v}) (s : M.Stmt) (w : M.Prove s) :
    Sol.{v} (M.toTask s) :=
  ⟨w, trivial, trivial⟩

/-- Inverse bridge extracting a `MathSystem` proof point from `Sol (M.toTask s)`. -/
def prove_of_toTask_sol.{v} (M : MathSystem.{v, v}) (s : M.Stmt) (sol : Sol.{v} (M.toTask s)) :
    M.Prove s :=
  sol.1

/-- Equivalence between `taskMathSystem.Refute (M.toTask s)` and `M.Refute s`. -/
theorem toTask_refute_iff.{v} (M : MathSystem.{v, v}) (s : M.Stmt) :
    taskMathSystem.Refute (M.toTask s) ↔ M.Refute s :=
  ⟨fun r w => r (toTask_sol_of_prove M s w), fun r sol => r sol.1⟩

/-- Every `MathSystem` proof induces a realized `LojitaKernel.Kernel.solvePro` sequent. -/
theorem toTask_solvePro_realizes.{v} (M : MathSystem.{v, v}) (s : M.Stmt) (w : M.Prove s) :
    Realizes (solvePro (M.toTask s) (toTask_sol_of_prove M s w))
      Boundary.empty (Boundary.unit (M.toTask s)) (fun _ _ => .up (toTask_sol_of_prove M s w)) :=
  realizes_seqPro _ _ _

/-- Every `MathSystem` refutation induces a realized `LojitaKernel.Kernel.refutePro` sequent. -/
theorem toTask_refutePro_realizes.{v} (M : MathSystem.{v, v}) (s : M.Stmt) (r : M.Refute s) :
    Realizes
      (refutePro (Boundary.unit (M.toTask s)) (fun γ => r (γ .unit).down.1))
      (Boundary.unit (M.toTask s)) (Boundary.unit Task.bot)
      (fun γ _ => False.elim (r (γ .unit).down.1)) :=
  realizes_seqPro _ _ _

/- ## 4. Reusable `Type 0` Shaped-Boundary Model Toolkit (`safeShapedModel`) -/

/-- Algebraic universe-0 index shapes covering all standard `Core.lean` & `Oracle.Base` boundaries. -/
inductive BShape where
  | empty
  | unit
  | pair
  | list (n : Nat)
  | sum (s₁ s₂ : BShape)
  deriving Repr, DecidableEq, Inhabited

/-- Concrete `Type 0` index carrier for a `BShape`. -/
def BShape.Idx : BShape → Type 0
  | .empty => PEmpty
  | .unit => PUnit
  | .pair => ULift Bool
  | .list n => ULift (Fin n)
  | .sum s₁ s₂ => s₁.Idx ⊕ s₂.Idx

/-- Universe-0 shaped boundary over `X : Type 0`. -/
structure ShapedBnd (X : Type 0) : Type 0 where
  shape : BShape
  label : shape.Idx → X

def ShapedBnd.toBoundary {X : Type 0} (sb : ShapedBnd X) : Boundary.{0, 0} X :=
  ⟨sb.shape.Idx, sb.label⟩

def ShapedBnd.empty {X : Type 0} : ShapedBnd X :=
  ⟨.empty, PEmpty.elim⟩

def ShapedBnd.unit {X : Type 0} (x : X) : ShapedBnd X :=
  ⟨.unit, fun _ => x⟩

def ShapedBnd.pair {X : Type 0} (x y : X) : ShapedBnd X :=
  ⟨.pair, fun b => if b.down then y else x⟩

def ShapedBnd.ofList {X : Type 0} (xs : List X) : ShapedBnd X :=
  ⟨.list xs.length, fun i => xs[i.down]⟩

def ShapedBnd.par {X : Type 0} (b₁ b₂ : ShapedBnd X) : ShapedBnd X :=
  ⟨.sum b₁.shape b₂.shape, Sum.elim b₁.label b₂.label⟩

def ShapedBnd.map {X Y : Type 0} (f : X → Y) (sb : ShapedBnd X) : ShapedBnd Y :=
  ⟨sb.shape, fun i => f (sb.label i)⟩

/-- Construct a `ColorMap` between two 1-layer mono `ColorTree.{0, 0}`s from an object function. -/
def monoColorMap {O₁ O₂ : Type 0} (f : O₁ → O₂) :
    ColorMap.{0, 0} (ColorTree.mono O₁ _root_.id) (ColorTree.mono O₂ _root_.id) :=
  .color f (fun o => .point o (f o))

/-- Fixed `Proarrow.{0, 0}` on a mono model tree consisting of all shaped boundaries satisfying `Inv`. -/
def safeShapedModel {M : Type 0}
    (Inv : Boundary.{0, 0} M → Boundary.{0, 0} M → Prop) :
    Proarrow.{0, 0} (ColorTree.mono M _root_.id) (ColorTree.mono M _root_.id) :=
  .mk { p : ShapedBnd M × ShapedBnd M // Inv p.1.toBoundary p.2.toBoundary }
    (fun ⟨⟨s, t⟩, _⟩ => .base (s.toBoundary, t.toBoundary))

/-- Reflexivity yields the identity `VirtualCell` into `safeShapedModel Inv`. -/
def nil_safeShapedModel {O M : Type 0} (f : O → M)
    (Inv : Boundary.{0, 0} M → Boundary.{0, 0} M → Prop)
    (hRefl : ∀ b, Inv b b) :
    VirtualCell (monoColorMap f) (monoColorMap f)
      (.nil (ColorTree.mono O _root_.id)) (safeShapedModel Inv) :=
  .mk
    (fun o => ⟨(ShapedBnd.unit (f o), ShapedBnd.unit (f o)), hRefl _⟩)
    (fun o => .base (monoColorMap f).sub (monoColorMap f).sub (Hyperedge.unary o o))

private theorem polyArrowMap_isLifted_eq.{u, w}
    {S₁ S₂ T₁ T₂ : Type w}
    {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
    {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))}
    {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
    {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂} :
    PolyArrowMap cmIn cmOut a₁ a₂ → a₁.isLifted = a₂.isLifted
  | .base _ _ _ => rfl
  | .lifted _ _ _ _ => rfl

private def arrowCompSafe {O M : Type 0} (f : O → M)
    (Inv : Boundary.{0, 0} M → Boundary.{0, 0} M → Prop)
    (hTrans : ∀ {b₁ b₂ b₃}, Inv b₁ b₂ → Inv b₂ b₃ → Inv b₁ b₃)
    {a₁ a₂ : PolyArrow (ColorTree.mono O _root_.id).subColor (ColorTree.mono O _root_.id).subColor}
    {p₁ p₂ : { p : ShapedBnd M × ShapedBnd M // Inv p.1.toBoundary p.2.toBoundary }}
    (am₁ : PolyArrowMap (monoColorMap f).sub (monoColorMap f).sub a₁
      (.base (p₁.1.1.toBoundary, p₁.1.2.toBoundary)))
    (am₂ : PolyArrowMap (monoColorMap f).sub (monoColorMap f).sub a₂
      (.base (p₂.1.1.toBoundary, p₂.1.2.toBoundary)))
    (comp : Composable a₁ a₂) :
    (pOut : { p : ShapedBnd M × ShapedBnd M // Inv p.1.toBoundary p.2.toBoundary }) ×
      PolyArrowMap (monoColorMap f).sub (monoColorMap f).sub (composeArrow a₁ a₂ comp)
        (.base (pOut.1.1.toBoundary, pOut.1.2.toBoundary)) := by
  cases a₁ with
  | lifted _ _ => exact Bool.noConfusion (polyArrowMap_isLifted_eq am₁)
  | base e₁ =>
    cases a₂ with
    | lifted _ _ => exact Bool.noConfusion (polyArrowMap_isLifted_eq am₂)
    | base e₂ =>
      rcases e₁ with ⟨in₁, mid₁⟩
      rcases e₂ with ⟨mid₂, out₂⟩
      rcases p₁ with ⟨⟨s₁, m₁⟩, hInv₁⟩
      rcases p₂ with ⟨⟨m₂, t₂⟩, hInv₂⟩
      have hEdge₁ := PolyArrowMap.edge_eq am₁
      have hEdge₂ := PolyArrowMap.edge_eq am₂
      have hMid : mid₁ = mid₂ := comp.down.down.2
      have hInEq : Boundary.map f in₁ = s₁.toBoundary := congrArg Prod.fst hEdge₁
      have hM₁Eq : Boundary.map f mid₁ = m₁.toBoundary := congrArg Prod.snd hEdge₁
      have hM₂Eq : Boundary.map f mid₂ = m₂.toBoundary := congrArg Prod.fst hEdge₂
      have hOutEq : Boundary.map f out₂ = t₂.toBoundary := congrArg Prod.snd hEdge₂
      have hMEq : m₁.toBoundary = m₂.toBoundary :=
        hM₁Eq.symm.trans ((congrArg (Boundary.map f) hMid).trans hM₂Eq)
      have hInvOut : Inv s₁.toBoundary t₂.toBoundary :=
        hTrans hInv₁ (hMEq ▸ hInv₂)
      exact ⟨⟨(s₁, t₂), hInvOut⟩,
        PolyArrowMap.baseOfEq (monoColorMap f).sub (monoColorMap f).sub (Prod.ext hInEq hOutEq)⟩

/-- Transitive `Inv` lifts virtual composition `vcompProf` into `safeShapedModel Inv`. -/
def vcomp_safeShapedModel {O M : Type 0} (f : O → M)
    (Inv : Boundary.{0, 0} M → Boundary.{0, 0} M → Prop)
    (hTrans : ∀ {b₁ b₂ b₃}, Inv b₁ b₂ → Inv b₂ b₃ → Inv b₁ b₃)
    {P₁ P₂ : Proarrow.{0, 0} (ColorTree.mono O _root_.id) (ColorTree.mono O _root_.id)}
    (pm₁ : PolyProfunctorMap (monoColorMap f).sub (monoColorMap f).sub P₁ (safeShapedModel Inv))
    (pm₂ : PolyProfunctorMap (monoColorMap f).sub (monoColorMap f).sub P₂ (safeShapedModel Inv)) :
    PolyProfunctorMap (monoColorMap f).sub (monoColorMap f).sub (vcompProf P₁ P₂) (safeShapedModel Inv) := by
  cases P₁ with
  | mk K₁ het₁ =>
    cases P₂ with
    | mk K₂ het₂ =>
      cases pm₁ with
      | mk mapK₁ hetM₁ =>
        cases pm₂ with
        | mk mapK₂ hetM₂ =>
          exact .mk
            (fun ⟨k₁, k₂, comp⟩ => (arrowCompSafe f Inv hTrans (hetM₁ k₁) (hetM₂ k₂) comp).1)
            (fun ⟨k₁, k₂, comp⟩ => (arrowCompSafe f Inv hTrans (hetM₁ k₁) (hetM₂ k₂) comp).2)

/-- Lifting step-wise `safeShapedModel` soundness to any `ProChain` via `evalChainAux`. -/
def evalChainAux_safeShapedModel {O M : Type 0} (f : O → M)
    (Inv : Boundary.{0, 0} M → Boundary.{0, 0} M → Prop)
    (hTrans : ∀ {b₁ b₂ b₃}, Inv b₁ b₂ → Inv b₂ b₃ → Inv b₁ b₃)
    (P : Proarrow.{0, 0} (ColorTree.mono O _root_.id) (ColorTree.mono O _root_.id))
    (rest : ProChain.{0, 0} (ColorTree.mono O _root_.id) (ColorTree.mono O _root_.id))
    (hP : PolyProfunctorMap (monoColorMap f).sub (monoColorMap f).sub P (safeShapedModel Inv))
    (hRest : ∀ {Q : Proarrow.{0, 0} (ColorTree.mono O _root_.id) (ColorTree.mono O _root_.id)},
      PolyProfunctorMap (monoColorMap f).sub (monoColorMap f).sub Q (safeShapedModel Inv) →
      Nonempty (PolyProfunctorMap (monoColorMap f).sub (monoColorMap f).sub (evalChainAux Q rest) (safeShapedModel Inv))) :
    Nonempty (PolyProfunctorMap (monoColorMap f).sub (monoColorMap f).sub (evalChainAux P rest) (safeShapedModel Inv)) :=
  hRest hP

/-- General 1-layer left-framing combinator over any mono `ColorTree.{0, 0}`. -/
def frameMono {O : Type 0} (ctx : Boundary.{0, 0} O) :
    Proarrow.{0, 0} (ColorTree.mono O _root_.id) (ColorTree.mono O _root_.id) →
    Proarrow.{0, 0} (ColorTree.mono O _root_.id) (ColorTree.mono O _root_.id)
  | .mk K het =>
    .mk K (fun k => .base (parallelBoundary ctx (het k).edge.1, parallelBoundary ctx (het k).edge.2))

/-- Lifting `safeShapedModel` across `frameMono` for any shaped context `ctx` whenever `Inv` is frame-closed. -/
def frameMono_safeShapedModel {O M : Type 0} (f : O → M)
    (Inv : Boundary.{0, 0} M → Boundary.{0, 0} M → Prop)
    (hFrame : ∀ (ctxM : Boundary.{0, 0} M) {b₁ b₂}, Inv b₁ b₂ →
      Inv (parallelBoundary ctxM b₁) (parallelBoundary ctxM b₂))
    (ctx : ShapedBnd O)
    {P : Proarrow.{0, 0} (ColorTree.mono O _root_.id) (ColorTree.mono O _root_.id)}
    (pm : PolyProfunctorMap (monoColorMap f).sub (monoColorMap f).sub P (safeShapedModel Inv)) :
    PolyProfunctorMap (monoColorMap f).sub (monoColorMap f).sub
      (frameMono ctx.toBoundary P) (safeShapedModel Inv) := by
  cases P with
  | mk K het =>
    cases pm with
    | mk mapK hetM =>
      refine .mk
        (fun k =>
          let p := mapK k
          ⟨(ShapedBnd.par (ctx.map f) p.1.1, ShapedBnd.par (ctx.map f) p.1.2),
           hFrame (ctx.map f).toBoundary p.2⟩)
        (fun k => ?_)
      have hE := PolyArrowMap.edge_eq (hetM k)
      have h1 : Boundary.map f (het k).edge.1 = (mapK k).1.1.toBoundary := congrArg Prod.fst hE
      have h2 : Boundary.map f (het k).edge.2 = (mapK k).1.2.toBoundary := congrArg Prod.snd hE
      have hPar1 : Boundary.map f (parallelBoundary ctx.toBoundary (het k).edge.1) =
          (ShapedBnd.par (ctx.map f) (mapK k).1.1).toBoundary := by
        cases hB : (het k).edge.1 with
        | mk I g =>
          rw [hB] at h1
          dsimp only [parallelBoundary, Boundary.map, ShapedBnd.par, ShapedBnd.map, ShapedBnd.toBoundary] at h1 ⊢
          cases hM1 : (mapK k).1.1 with
          | mk sh lbl =>
            rw [hM1] at h1
            dsimp only [ShapedBnd.toBoundary] at h1
            injection h1 with hI hFun
            subst hI
            have hFun' := eq_of_heq hFun
            refine Sigma.ext rfl (heq_of_eq (funext fun x => ?_))
            cases x with
            | inl i => rfl
            | inr j => exact congrFun hFun' j
      have hPar2 : Boundary.map f (parallelBoundary ctx.toBoundary (het k).edge.2) =
          (ShapedBnd.par (ctx.map f) (mapK k).1.2).toBoundary := by
        cases hB : (het k).edge.2 with
        | mk I g =>
          rw [hB] at h2
          dsimp only [parallelBoundary, Boundary.map, ShapedBnd.par, ShapedBnd.map, ShapedBnd.toBoundary] at h2 ⊢
          cases hM2 : (mapK k).1.2 with
          | mk sh lbl =>
            rw [hM2] at h2
            dsimp only [ShapedBnd.toBoundary] at h2
            injection h2 with hI hFun
            subst hI
            have hFun' := eq_of_heq hFun
            refine Sigma.ext rfl (heq_of_eq (funext fun x => ?_))
            cases x with
            | inl i => rfl
            | inr j => exact congrFun hFun' j
      exact PolyArrowMap.baseOfEq (monoColorMap f).sub (monoColorMap f).sub (Prod.ext hPar1 hPar2)

end LojitaSys.MathSystem.Proofs
