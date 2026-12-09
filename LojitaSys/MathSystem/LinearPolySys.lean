import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaKernel.Kernel
import LojitaSys.MathSystem.Base
import LojitaSys.MathSystem.Proofs

namespace LojitaSys.MathSystem.LinearPolySys
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaKernel.Kernel
open LojitaSys.MathSystem.Base LojitaSys.MathSystem.Proofs

/- ## 1. Multiplicative Linear Implicational Formulas & Polycategory (No Contraction) -/

/-- Multiplicative linear implicational formulas (`atom` and linear implication `lolli`, written `A ⊸ B`). -/
inductive LinFormula where
  | atom  (id : Nat)
  | lolli (dom cod : LinFormula)
  deriving Repr, DecidableEq, Inhabited

/-- Canonical atomic proposition `p`. -/
def atomP : LinFormula := .atom 0

/-- Canonical atomic proposition `q`. -/
def atomQ : LinFormula := .atom 1

/-- Canonical atomic proposition `r`. -/
def atomR : LinFormula := .atom 2

/-- Contraction-requiring classical tautology `((p ⊸ (p ⊸ q)) ⊸ (p ⊸ q))`,
    syntactically well-formed in `LinearPolySys` yet unprovable without contraction. -/
def contractionFormula : LinFormula :=
  .lolli (.lolli atomP (.lolli atomP atomQ)) (.lolli atomP atomQ)

/-- Generator rules of Multiplicative Linear Implicational Logic (BCI + Linear Modus Ponens,
    omitting contraction `a → (a, a)` and weakening `a → ()`). -/
inductive LinRule where
  | eval  (a b : LinFormula)
  | combI (a : LinFormula)
  | combB (a b c : LinFormula)
  | combC (a b c : LinFormula)
  deriving Repr, DecidableEq, Inhabited

/-- Source/target shaped boundaries for each linear generator rule. -/
def LinRule.shapedEdge : LinRule → ShapedBnd LinFormula × ShapedBnd LinFormula
  | .eval a b =>
      (ShapedBnd.pair a (.lolli a b), ShapedBnd.unit b)
  | .combI a =>
      (ShapedBnd.empty, ShapedBnd.unit (.lolli a a))
  | .combB a b c =>
      (ShapedBnd.empty,
       ShapedBnd.unit (.lolli (.lolli b c) (.lolli (.lolli a b) (.lolli a c))))
  | .combC a b c =>
      (ShapedBnd.empty,
       ShapedBnd.unit (.lolli (.lolli a (.lolli b c)) (.lolli b (.lolli a c))))

/-- Underlying `Hyperedge` boundary of a linear generator rule. -/
def LinRule.edge (r : LinRule) : Hyperedge.{0, 0, 0} LinFormula LinFormula :=
  let p := r.shapedEdge
  (p.1.toBoundary, p.2.toBoundary)

/-- 1-layer mono color tree of linear implicational formulas. -/
abbrev LinTree : ColorTree.{0, 0} :=
  ColorTree.mono LinFormula _root_.id

/-- Generator `ColoredPolycategory` for multiplicative linear implicational logic. -/
def LinPolyBase : ColoredPolycategory.{0, 0} LinTree :=
  ColoredPolycategory.ofType LinFormula LinRule LinRule.edge

/-- Proarrow collecting all atomic linear deduction generators. -/
def linBasePro : Proarrow.{0, 0} LinTree LinTree :=
  .mk LinRule (fun r => .base r.edge)

/-- Color-preserving port bijection between shaped linear boundaries (exchange & reassociation only;
    no contraction or weakening). -/
structure LinPortIso (b₁ b₂ : ShapedBnd LinFormula) where
  bij   : Bij b₁.shape.Idx b₂.shape.Idx
  ports : ∀ i, b₁.label i = b₂.label (bij i)

/-- Single-arrow reindexing proarrow between shaped linear boundaries. -/
def linReindexPro (b₁ b₂ : ShapedBnd LinFormula) : Proarrow.{0, 0} LinTree LinTree :=
  .mk PUnit (fun _ => .base (b₁.toBoundary, b₂.toBoundary))

/-- Legal single wiring steps of `LinearPolySys`: generator, identity, shaped exchange, and shaped framing. -/
inductive LinValidStep : Proarrow.{0, 0} LinTree LinTree → Prop where
  | base    : LinValidStep linBasePro
  | id      : LinValidStep (companion (ColorMap.id LinTree))
  | reindex {b₁ b₂ : ShapedBnd LinFormula} (iso : LinPortIso b₁ b₂) :
      LinValidStep (linReindexPro b₁ b₂)
  | frame   (ctx : ShapedBnd LinFormula) {P : Proarrow.{0, 0} LinTree LinTree} :
      LinValidStep P → LinValidStep (frameMono ctx.toBoundary P)

/-- Legal derivation chains in `LinearPolySys` (closed under `nil` and `append`). -/
inductive LinValidChain : ProChain.{0, 0} LinTree LinTree → Prop where
  | nil  : LinValidChain (.nil LinTree)
  | cons {P : Proarrow.{0, 0} LinTree LinTree} {rest : ProChain.{0, 0} LinTree LinTree} :
      LinValidStep P → LinValidChain rest → LinValidChain (.cons P rest)

private theorem linValidChain_append {c₁ c₂ : ProChain.{0, 0} LinTree LinTree}
    (h₁ : LinValidChain c₁) (h₂ : LinValidChain c₂) :
    LinValidChain (c₁.append c₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hP _ ih => exact .cons hP ih

/-- Deeply-embedded Multiplicative Linear Implicational `PolyDeductionSystem`. -/
def linearPolyDeduction : PolyDeductionSystem.{0, 0} where
  tree         := LinTree
  generators   := LinPolyBase
  ValidWiring  := LinValidChain
  valid_nil    := .nil
  valid_append := fun h₁ h₂ => linValidChain_append h₁ h₂

/-- Unified `MathSystem` view of Multiplicative Linear Implicational Logic. -/
def linearPolySys : MathSystem.{1, 1} :=
  linearPolyDeduction.toMathSystem

/- ## 2. Positive Linear Derivations (Global Points & Multi-Step Cut Elimination) -/

/-- Global-point statement for the linear identity theorem `∅ ⊢ [a ⊸ a]`. -/
def idStmt (a : LinFormula) : PolyStmt linearPolyDeduction :=
  linearPolyDeduction.globalStmt (.lolli a a)

/-- Positive proof point for `∅ ⊢ [a ⊸ a]` via `combI`. -/
def prove_id (a : LinFormula) : linearPolySys.Prove (idStmt a) where
  chain   := .single linBasePro
  isValid := .cons .base .nil
  hit     := ⟨.combI a, rfl⟩

/-- Global-point statement for the linear exchange combinator `∅ ⊢ [(a ⊸ b ⊸ c) ⊸ (b ⊸ a ⊸ c)]`. -/
def exchangeStmt (a b c : LinFormula) : PolyStmt linearPolyDeduction :=
  linearPolyDeduction.globalStmt (.lolli (.lolli a (.lolli b c)) (.lolli b (.lolli a c)))

/-- Positive proof point for the linear exchange combinator via `combC`. -/
def prove_exchange (a b c : LinFormula) : linearPolySys.Prove (exchangeStmt a b c) where
  chain   := .single linBasePro
  isValid := .cons .base .nil
  hit     := ⟨.combC a b c, rfl⟩

/-- Multi-premise linear chain statement `((b ⊸ c), (a, a ⊸ b)) ⊢ (c)` demonstrating
    2-step cut elimination via `frameMono`, `LinPortIso` swap, and `evalChain`. -/
def doubleEvalStmt (a b c : LinFormula) : PolyStmt linearPolyDeduction :=
  (parallelBoundary (Boundary.unit (.lolli b c)) (Boundary.pair a (.lolli a b)), Boundary.unit c)

private def swapUnitToPair (x y : LinFormula) :
    LinPortIso (ShapedBnd.par (ShapedBnd.unit x) (ShapedBnd.unit y)) (ShapedBnd.pair y x) where
  bij :=
    { toFun     := fun | .inl _ => ⟨true⟩ | .inr _ => ⟨false⟩
      invFun    := fun | ⟨true⟩ => .inl .unit | ⟨false⟩ => .inr .unit
      left_inv  := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | ⟨true⟩ => rfl | ⟨false⟩ => rfl }
  ports := fun | .inl _ => rfl | .inr _ => rfl

/-- Positive 3-step cut-eliminated linear derivation of `((b ⊸ c), (a, a ⊸ b)) ⊢ (c)`. -/
def prove_doubleEval (a b c : LinFormula) : linearPolySys.Prove (doubleEvalStmt a b c) :=
  let bc : LinFormula := .lolli b c
  let d1 : linearPolySys.Prove
      (parallelBoundary (Boundary.unit bc) (Boundary.pair a (.lolli a b)),
       parallelBoundary (Boundary.unit bc) (Boundary.unit b)) :=
    { chain   := .single (frameMono (ShapedBnd.unit bc).toBoundary linBasePro)
      isValid := .cons (.frame (ShapedBnd.unit bc) .base) .nil
      hit     := ⟨.eval a b, rfl⟩ }
  let d2 : linearPolySys.Prove
      (parallelBoundary (Boundary.unit bc) (Boundary.unit b),
       Boundary.pair b bc) :=
    { chain   := .single (linReindexPro (ShapedBnd.par (ShapedBnd.unit bc) (ShapedBnd.unit b))
                                        (ShapedBnd.pair b bc))
      isValid := .cons (.reindex (swapUnitToPair bc b)) .nil
      hit     := ⟨PUnit.unit, rfl⟩ }
  let d3 : linearPolySys.Prove (Boundary.pair b bc, Boundary.unit c) :=
    { chain   := .single linBasePro
      isValid := .cons .base .nil
      hit     := ⟨.eval b c, rfl⟩ }
  PolyDerivation.comp d1 (PolyDerivation.comp d2 d3 rfl) rfl

/- ## 3. `Int` Net-Polarity `ColorMap`, Finite Sum Conservation & `VirtualCell` Countermodel -/

/-- Net polarity count of atomic variable `v` in a linear implicational formula. -/
def netPolarity (v : Nat) : LinFormula → Int
  | .atom i    => if i == v then 1 else 0
  | .lolli a b => netPolarity v b - netPolarity v a

/-- Mono color tree over `Int` net-polarity weights. -/
abbrev IntTree : ColorTree.{0, 0} :=
  ColorTree.mono Int _root_.id

/-- Color-preserving projection from linear formulas to net polarity counts of atom `v`. -/
def polarityColorMap (v : Nat) : ColorMap.{0, 0} LinTree IntTree :=
  monoColorMap (netPolarity v)

/-- Recursive sum of an `Int`-valued family indexed by `Fin n`. -/
def finSum : (n : Nat) → (Fin n → Int) → Int
  | 0, _     => 0
  | n + 1, g => finSum n (fun i => g i.castSucc) + g (Fin.last n)

private theorem finSum_congr {n : Nat} {g₁ g₂ : Fin n → Int} (h : ∀ i, g₁ i = g₂ i) :
    finSum n g₁ = finSum n g₂ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

private theorem castSucc_ne_last {k : Nat} (i : Fin k) : i.castSucc ≠ Fin.last k := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castSucc, Fin.val_last] at hv
  have hlt := i.isLt
  omega

private theorem finSum_update (n : Nat) (i₀ : Fin n) (g : Fin n → Int) (v : Int) :
    finSum n (fun i => if i = i₀ then v else g i) + g i₀ = finSum n g + v := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ k ih =>
    dsimp only [finSum]
    by_cases hLast : i₀ = Fin.last k
    · subst hLast
      have hSub :
          finSum k (fun i : Fin k => if i.castSucc = Fin.last k then v else g i.castSucc) =
          finSum k (fun i : Fin k => g i.castSucc) :=
        finSum_congr fun i => by
          have hne := castSucc_ne_last i
          simp [hne]
      rw [hSub]
      simp only [↓reduceIte]
      omega
    · have hLt : i₀.val < k := by
        have hLe := Nat.lt_succ_iff.mp i₀.isLt
        by_cases hEq : i₀.val = k
        · exact False.elim (hLast (Fin.ext hEq))
        · omega
      let i₀' : Fin k := ⟨i₀.val, hLt⟩
      have hCast : i₀'.castSucc = i₀ := Fin.ext rfl
      have hSubEq :
          finSum k (fun i : Fin k => if i.castSucc = i₀ then v else g i.castSucc) =
          finSum k (fun i : Fin k => if i = i₀' then v else g i.castSucc) :=
        finSum_congr fun i => by
          by_cases hi : i = i₀'
          · subst hi; simp [hCast]
          · have hne : i.castSucc ≠ i₀ := by
              intro heq
              have hv := congrArg Fin.val heq
              simp only [Fin.val_castSucc] at hv
              exact hi (Fin.ext hv)
            simp [hi, hne]
      have hNotLast : Fin.last k ≠ i₀ := fun h => hLast h.symm
      rw [hSubEq]
      simp only [hNotLast, ↓reduceIte]
      have hIH := ih i₀' (fun i => g i.castSucc)
      rw [hCast] at hIH
      omega

private def swapFinFun (k : Nat) (a j : Fin (k + 1)) : Fin (k + 1) :=
  if j = a then Fin.last k else if j = Fin.last k then a else j

private theorem swapFinFun_invol (k : Nat) (a j : Fin (k + 1)) :
    swapFinFun k a (swapFinFun k a j) = j := by
  dsimp only [swapFinFun]
  by_cases hja : j = a
  · subst hja
    simp only [↓reduceIte]
    by_cases hal : j = Fin.last k
    · simp [hal]
    · have hne : Fin.last k ≠ j := fun h => hal h.symm
      simp [hne]
  · simp only [hja, ↓reduceIte]
    by_cases hjl : j = Fin.last k
    · subst hjl; simp
    · simp [hja, hjl]

private def swapFin (k : Nat) (a : Fin (k + 1)) : Bij (Fin (k + 1)) (Fin (k + 1)) where
  toFun     := swapFinFun k a
  invFun    := swapFinFun k a
  left_inv  := swapFinFun_invol k a
  right_inv := swapFinFun_invol k a

private theorem finSum_swap (k : Nat) (a : Fin (k + 1)) (g : Fin (k + 1) → Int) :
    finSum (k + 1) (fun j => g (swapFinFun k a j)) = finSum (k + 1) g := by
  by_cases hal : a = Fin.last k
  · subst hal
    exact finSum_congr fun j => by
      dsimp only [swapFinFun]
      by_cases hj : j = Fin.last k
      · subst hj; simp
      · simp [hj]
  · have hLt : a.val < k := by
      have hLe := Nat.lt_succ_iff.mp a.isLt
      by_cases hEq : a.val = k
      · exact False.elim (hal (Fin.ext hEq))
      · omega
    let a' : Fin k := ⟨a.val, hLt⟩
    have hCast : a'.castSucc = a := Fin.ext rfl
    dsimp only [finSum]
    have hLastVal : swapFinFun k a (Fin.last k) = a := by
      dsimp only [swapFinFun]
      have hne : Fin.last k ≠ a := fun h => hal h.symm
      simp [hne]
    rw [hLastVal]
    have hSub :
        finSum k (fun i : Fin k => g (swapFinFun k a i.castSucc)) =
        finSum k (fun i : Fin k => if i = a' then g (Fin.last k) else g i.castSucc) :=
      finSum_congr fun i => by
        dsimp only [swapFinFun]
        by_cases hi : i = a'
        · subst hi; simp [hCast]
        · have hne1 : i.castSucc ≠ a := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_castSucc] at hv
            exact hi (Fin.ext hv)
          have hne2 : i.castSucc ≠ Fin.last k := castSucc_ne_last i
          simp [hi, hne1, hne2]
    rw [hSub, ← hCast]
    exact finSum_update k a' (fun i => g i.castSucc) (g (Fin.last k))

private def restrictFinBij {n k : Nat} (e : Bij (Fin (n + 1)) (Fin (k + 1)))
    (hFix : e (Fin.last n) = Fin.last k) : Bij (Fin n) (Fin k) :=
  let toF (i : Fin n) : Fin k :=
    ⟨(e i.castSucc).val, by
      have hLt := (e i.castSucc).isLt
      by_cases hEq : (e i.castSucc).val = k
      · have hE : e i.castSucc = Fin.last k := Fin.ext hEq
        exact False.elim (castSucc_ne_last i (e.injective (hE.trans hFix.symm)))
      · omega⟩
  let invF (j : Fin k) : Fin n :=
    ⟨(e.invFun j.castSucc).val, by
      have hLt := (e.invFun j.castSucc).isLt
      by_cases hEq : (e.invFun j.castSucc).val = n
      · have hE : e.invFun j.castSucc = Fin.last n := Fin.ext hEq
        have hBad : j.castSucc = Fin.last k := by
          have h1 := e.right_inv j.castSucc
          rw [hE] at h1
          exact h1.symm.trans hFix
        exact False.elim (castSucc_ne_last j hBad)
      · omega⟩
  { toFun := toF
    invFun := invF
    left_inv := fun i => Fin.ext (by
      have h1 : (toF i).castSucc = e i.castSucc := Fin.ext rfl
      change (e.invFun (toF i).castSucc).val = i.val
      rw [h1, e.left_inv]
      rfl)
    right_inv := fun j => Fin.ext (by
      have h1 : (invF j).castSucc = e.invFun j.castSucc := Fin.ext rfl
      change (e (invF j).castSucc).val = j.val
      rw [h1, e.right_inv]
      rfl) }

/-- Permutation invariance of `finSum` across arbitrary bijections `Bij (Fin n) (Fin m)`. -/
theorem finSum_bij : ∀ {n m : Nat} (e : Bij (Fin n) (Fin m)) (g : Fin m → Int),
    finSum n (fun i => g (e i)) = finSum m g
  | 0, 0, _, _ => rfl
  | 0, k + 1, e, _ => Fin.elim0 (e.invFun ⟨0, Nat.zero_lt_succ k⟩)
  | n + 1, 0, e, _ => Fin.elim0 (e ⟨0, Nat.zero_lt_succ n⟩)
  | n + 1, k + 1, e, g => by
    let j₀ := e (Fin.last n)
    let e' := e.trans (swapFin k j₀)
    have hFix : e' (Fin.last n) = Fin.last k := by
      change swapFinFun k j₀ j₀ = Fin.last k
      simp [swapFinFun]
    let eSub := restrictFinBij e' hFix
    let g' : Fin (k + 1) → Int := fun j => g (swapFinFun k j₀ j)
    have hEq1 : finSum (n + 1) (fun i => g (e i)) = finSum (n + 1) (fun i => g' (e' i)) :=
      finSum_congr fun i => by
        dsimp only [g', e', Bij.trans, swapFin]
        rw [swapFinFun_invol]
    rw [hEq1]
    dsimp only [finSum]
    have hSub :
        finSum n (fun i => g' (e' i.castSucc)) =
        finSum n (fun i => g' (eSub i).castSucc) :=
      finSum_congr fun i => by
        have hC : (eSub i).castSucc = e' i.castSucc := Fin.ext rfl
        rw [hC]
    rw [hSub, finSum_bij eSub (fun j => g' j.castSucc), hFix]
    exact finSum_swap k j₀ g

/-- Boundary `b : Boundary.{0, 0} Int` has total weight `z : Int` via some finite enumeration. -/
def HasBndSum (b : Boundary.{0, 0} Int) (z : Int) : Prop :=
  ∃ (n : Nat) (e : Bij b.1 (Fin n)), finSum n (fun i => b.2 (e.invFun i)) = z

/-- Uniqueness of the net polarity sum of any `Boundary.{0, 0} Int`. -/
theorem hasBndSum_unique {b : Boundary.{0, 0} Int} {z₁ z₂ : Int}
    (h₁ : HasBndSum b z₁) (h₂ : HasBndSum b z₂) : z₁ = z₂ := by
  rcases h₁ with ⟨n₁, e₁, rfl⟩
  rcases h₂ with ⟨n₂, e₂, rfl⟩
  let e := e₁.symm.trans e₂
  have hEq :
      finSum n₁ (fun i => b.2 (e₁.invFun i)) =
      finSum n₁ (fun i => b.2 (e₂.invFun (e i))) :=
    finSum_congr fun i => by
      dsimp only [e, Bij.trans, Bij.symm]
      rw [e₂.left_inv]
  rw [hEq]
  exact finSum_bij e (fun j => b.2 (e₂.invFun j))

private def finSumSplit (n m : Nat) : Bij (Fin n ⊕ Fin m) (Fin (n + m)) where
  toFun
    | .inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩
    | .inr j => ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩
  invFun := fun k =>
    if h : k.val < n then .inl ⟨k.val, h⟩
    else .inr ⟨k.val - n, by omega⟩
  left_inv
    | .inl i => by simp [i.isLt]
    | .inr j => by
      have hNot : ¬(n + j.val < n) := by omega
      simp [hNot]
  right_inv := fun k => by
    by_cases h : k.val < n
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext
      change n + (k.val - n) = k.val
      omega

private theorem finSum_add_split (n m : Nat) (f : Fin n → Int) (g : Fin m → Int) :
    finSum (n + m) (fun k => Sum.elim f g ((finSumSplit n m).invFun k)) =
    finSum n f + finSum m g := by
  induction m with
  | zero =>
    change finSum n (fun k => Sum.elim f g ((finSumSplit n 0).invFun k)) = finSum n f + 0
    have hEq : finSum n (fun k => Sum.elim f g ((finSumSplit n 0).invFun k)) = finSum n f :=
      finSum_congr fun k => by
        dsimp only [finSumSplit]
        simp [k.isLt]
    rw [hEq]
    omega
  | succ m ih =>
    change finSum (n + m) (fun k => Sum.elim f g ((finSumSplit n (m + 1)).invFun k.castSucc)) +
           Sum.elim f g ((finSumSplit n (m + 1)).invFun (Fin.last (n + m))) =
           finSum n f + (finSum m (fun i => g i.castSucc) + g (Fin.last m))
    have hSub :
        finSum (n + m) (fun k => Sum.elim f g ((finSumSplit n (m + 1)).invFun k.castSucc)) =
        finSum (n + m) (fun k => Sum.elim f (fun j => g j.castSucc) ((finSumSplit n m).invFun k)) :=
      finSum_congr fun k => by
        dsimp only [finSumSplit]
        by_cases h : k.val < n
        · simp [Fin.val_castSucc, h]
        · simp only [Fin.val_castSucc, h, ↓reduceDIte, Sum.elim_inr]
          exact congrArg g (Fin.ext (by simp [Fin.val_castSucc]))
    have hLast :
        Sum.elim f g ((finSumSplit n (m + 1)).invFun (Fin.last (n + m))) = g (Fin.last m) := by
      dsimp only [finSumSplit]
      have hNot : ¬((Fin.last (n + m)).val < n) := by
        simp only [Fin.val_last]; omega
      simp only [hNot, ↓reduceDIte, Sum.elim_inr]
      exact congrArg g (Fin.ext (by simp only [Fin.val_last]; omega))
    rw [hSub, hLast, ih (fun j => g j.castSucc)]
    omega

private theorem hasBndSum_par {b₁ b₂ : Boundary.{0, 0} Int} {z₁ z₂ : Int}
    (h₁ : HasBndSum b₁ z₁) (h₂ : HasBndSum b₂ z₂) :
    HasBndSum (parallelBoundary b₁ b₂) (z₁ + z₂) := by
  rcases h₁ with ⟨n₁, e₁, rfl⟩
  rcases h₂ with ⟨n₂, e₂, rfl⟩
  refine ⟨n₁ + n₂, (Bij.sumCongr e₁ e₂).trans (finSumSplit n₁ n₂), ?_⟩
  have hEq :
      finSum (n₁ + n₂) (fun k =>
        (parallelBoundary b₁ b₂).2 (((Bij.sumCongr e₁ e₂).trans (finSumSplit n₁ n₂)).invFun k)) =
      finSum (n₁ + n₂) (fun k =>
        Sum.elim (fun i => b₁.2 (e₁.invFun i)) (fun j => b₂.2 (e₂.invFun j)) ((finSumSplit n₁ n₂).invFun k)) :=
    finSum_congr fun k => by
      dsimp only [Bij.trans, Bij.sumCongr, parallelBoundary]
      cases (finSumSplit n₁ n₂).invFun k <;> rfl
  rw [hEq]
  exact finSum_add_split n₁ n₂ (fun i => b₁.2 (e₁.invFun i)) (fun j => b₂.2 (e₂.invFun j))

private theorem hasBndSum_empty_iff (z : Int) : HasBndSum Boundary.empty z ↔ z = 0 := by
  constructor
  · rintro ⟨n, e, rfl⟩
    cases n with
    | zero => rfl
    | succ k => exact PEmpty.elim (e.invFun ⟨0, Nat.zero_lt_succ k⟩)
  · rintro rfl
    exact ⟨0, { toFun := PEmpty.elim, invFun := Fin.elim0,
                left_inv := fun a => PEmpty.elim a, right_inv := fun b => Fin.elim0 b }, rfl⟩

private theorem hasBndSum_unit_iff (x z : Int) : HasBndSum (Boundary.unit x) z ↔ z = x := by
  constructor
  · rintro ⟨n, e, rfl⟩
    cases n with
    | zero => exact Fin.elim0 (e PUnit.unit)
    | succ k =>
      cases k with
      | zero =>
        dsimp only [finSum, Boundary.unit]
        omega
      | succ k' =>
        have hEq : e.invFun ⟨0, Nat.zero_lt_succ _⟩ = e.invFun ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩ :=
          rfl
        have hBad : (0 : Nat) = 1 := congrArg Fin.val (e.symm.injective hEq)
        exact False.elim (Nat.noConfusion hBad)
  · rintro rfl
    refine ⟨1, { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩, invFun := fun _ => PUnit.unit,
                 left_inv := fun _ => rfl, right_inv := fun j => Fin.ext (by omega) }, ?_⟩
    dsimp only [finSum, Boundary.unit]
    omega

private theorem hasBndSum_pair (x y : Int) : HasBndSum (Boundary.pair x y) (x + y) := by
  let e : Bij (ULift Bool) (Fin 2) :=
    { toFun := fun | ⟨false⟩ => ⟨0, by decide⟩ | ⟨true⟩ => ⟨1, by decide⟩
      invFun := fun | ⟨0, _⟩ => ⟨false⟩ | ⟨1, _⟩ => ⟨true⟩
      left_inv := fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl
      right_inv := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
  refine ⟨2, e, ?_⟩
  change (0 + x) + y = x + y
  omega

private theorem hasBndSum_shaped : ∀ (sb : ShapedBnd Int), ∃ z : Int, HasBndSum sb.toBoundary z
  | ⟨.empty, _⟩ =>
      ⟨0, ⟨0, { toFun := PEmpty.elim, invFun := Fin.elim0,
                left_inv := fun a => PEmpty.elim a, right_inv := fun b => Fin.elim0 b }, rfl⟩⟩
  | ⟨.unit, f⟩ => ⟨f PUnit.unit, (hasBndSum_unit_iff (f PUnit.unit) (f PUnit.unit)).mpr rfl⟩
  | ⟨.pair, f⟩ =>
      ⟨f ⟨false⟩ + f ⟨true⟩, by
        have h := hasBndSum_pair (f ⟨false⟩) (f ⟨true⟩)
        have hEq : Boundary.pair (f ⟨false⟩) (f ⟨true⟩) = ({ shape := BShape.pair, label := f } : ShapedBnd Int).toBoundary := by
          refine Sigma.ext rfl (heq_of_eq (funext fun b => ?_))
          cases b with | up bv => cases bv <;> rfl
        exact hEq ▸ h⟩
  | ⟨.list n, f⟩ =>
      ⟨finSum n (fun i => f ⟨i⟩),
       ⟨n, { toFun := fun u => u.down, invFun := ULift.up, left_inv := fun _ => rfl, right_inv := fun _ => rfl }, rfl⟩⟩
  | ⟨.sum s₁ s₂, f⟩ =>
      let ⟨z₁, h₁⟩ := hasBndSum_shaped ⟨s₁, fun i => f (.inl i)⟩
      let ⟨z₂, h₂⟩ := hasBndSum_shaped ⟨s₂, fun j => f (.inr j)⟩
      ⟨z₁ + z₂, by
        have hP := hasBndSum_par h₁ h₂
        have hEq : parallelBoundary ({ shape := s₁, label := fun i => f (.inl i) } : ShapedBnd Int).toBoundary
                                    ({ shape := s₂, label := fun j => f (.inr j) } : ShapedBnd Int).toBoundary =
            ({ shape := BShape.sum s₁ s₂, label := f } : ShapedBnd Int).toBoundary := by
          refine Sigma.ext rfl (heq_of_eq (funext fun x => ?_))
          cases x <;> rfl
        exact hEq ▸ hP⟩

/-- Net-polarity conservation relation between input and output `Int`-weighted boundaries. -/
def SameNetPolarity (b₁ b₂ : Boundary.{0, 0} Int) : Prop :=
  ∃ z : Int, HasBndSum b₁ z ∧ HasBndSum b₂ z

private theorem sameNetPolarity_trans {b₁ b₂ b₃ : Boundary.{0, 0} Int}
    (h₁ : SameNetPolarity b₁ b₂) (h₂ : SameNetPolarity b₂ b₃) : SameNetPolarity b₁ b₃ := by
  rcases h₁ with ⟨z₁, ha₁, hb₁⟩
  rcases h₂ with ⟨z₂, hb₂, hc₂⟩
  have hz : z₁ = z₂ := hasBndSum_unique hb₁ hb₂
  subst hz
  exact ⟨z₁, ha₁, hc₂⟩

private theorem shapedEmpty_map_eq (f : LinFormula → Int) :
    (ShapedBnd.empty.map f).toBoundary = (Boundary.empty : Boundary.{0, 0} Int) :=
  Sigma.ext rfl (heq_of_eq (funext fun (x : PEmpty) => PEmpty.elim x))

private theorem shapedUnit_map_eq (f : LinFormula → Int) (x : LinFormula) :
    ((ShapedBnd.unit x).map f).toBoundary = Boundary.unit (f x) :=
  rfl

private theorem linRule_conservesPolarity (v : Nat) (r : LinRule) :
    SameNetPolarity ((r.shapedEdge.1.map (netPolarity v)).toBoundary)
                    ((r.shapedEdge.2.map (netPolarity v)).toBoundary) := by
  cases r with
  | eval a b =>
    dsimp only [LinRule.shapedEdge]
    rw [shapedUnit_map_eq]
    refine ⟨netPolarity v b, ?_, (hasBndSum_unit_iff _ _).mpr rfl⟩
    have hP := hasBndSum_pair (netPolarity v a) (netPolarity v (.lolli a b))
    have hSum : netPolarity v a + netPolarity v (.lolli a b) = netPolarity v b := by
      let pa := netPolarity v a
      let pb := netPolarity v b
      change pa + (pb - pa) = pb
      omega
    rw [hSum] at hP
    have hEq : Boundary.pair (netPolarity v a) (netPolarity v (.lolli a b)) =
        ((ShapedBnd.pair a (.lolli a b)).map (netPolarity v)).toBoundary := by
      refine Sigma.ext rfl (heq_of_eq (funext fun x => ?_))
      cases x with | up bv => cases bv <;> rfl
    exact hEq ▸ hP
  | combI a =>
    dsimp only [LinRule.shapedEdge]
    rw [shapedEmpty_map_eq, shapedUnit_map_eq]
    refine ⟨0, (hasBndSum_empty_iff 0).mpr rfl, (hasBndSum_unit_iff _ _).mpr ?_⟩
    let pa := netPolarity v a
    change (0 : Int) = pa - pa
    omega
  | combB a b c =>
    dsimp only [LinRule.shapedEdge]
    rw [shapedEmpty_map_eq, shapedUnit_map_eq]
    refine ⟨0, (hasBndSum_empty_iff 0).mpr rfl, (hasBndSum_unit_iff _ _).mpr ?_⟩
    let pa := netPolarity v a
    let pb := netPolarity v b
    let pc := netPolarity v c
    change (0 : Int) = ((pc - pa) - (pb - pa)) - (pc - pb)
    omega
  | combC a b c =>
    dsimp only [LinRule.shapedEdge]
    rw [shapedEmpty_map_eq, shapedUnit_map_eq]
    refine ⟨0, (hasBndSum_empty_iff 0).mpr rfl, (hasBndSum_unit_iff _ _).mpr ?_⟩
    let pa := netPolarity v a
    let pb := netPolarity v b
    let pc := netPolarity v c
    change (0 : Int) = ((pc - pa) - pb) - ((pc - pb) - pa)
    omega

private theorem linStep_sound (v : Nat) {P : Proarrow.{0, 0} LinTree LinTree}
    (hStep : LinValidStep P) :
    Nonempty (PolyProfunctorMap (polarityColorMap v).sub (polarityColorMap v).sub
      P (safeShapedModel SameNetPolarity)) := by
  induction hStep with
  | base =>
    refine ⟨.mk
      (fun r => ⟨(r.shapedEdge.1.map (netPolarity v), r.shapedEdge.2.map (netPolarity v)),
                 linRule_conservesPolarity v r⟩)
      (fun r => PolyArrowMap.baseOfEq (polarityColorMap v).sub (polarityColorMap v).sub rfl)⟩
  | id =>
    refine ⟨.mk
      (fun f => ⟨(ShapedBnd.unit (netPolarity v f), ShapedBnd.unit (netPolarity v f)),
                 ⟨netPolarity v f, (hasBndSum_unit_iff (netPolarity v f) _).mpr rfl,
                                   (hasBndSum_unit_iff (netPolarity v f) _).mpr rfl⟩⟩)
      (fun f => .base (polarityColorMap v).sub (polarityColorMap v).sub (Hyperedge.unary f f))⟩
  | @reindex b₁ b₂ iso =>
    rcases hasBndSum_shaped (b₁.map (netPolarity v)) with ⟨z, hSum₁⟩
    have hSum₂ : HasBndSum (b₂.map (netPolarity v)).toBoundary z := by
      rcases hSum₁ with ⟨n, e, rfl⟩
      refine ⟨n, iso.bij.symm.trans e, ?_⟩
      exact finSum_congr fun i => by
        dsimp only [Bij.trans, Bij.symm, ShapedBnd.map, ShapedBnd.toBoundary]
        exact congrArg (netPolarity v) (iso.ports (e.invFun i)).symm
    refine ⟨.mk
      (fun _ => ⟨(b₁.map (netPolarity v), b₂.map (netPolarity v)), ⟨z, hSum₁, hSum₂⟩⟩)
      (fun _ => PolyArrowMap.baseOfEq (polarityColorMap v).sub (polarityColorMap v).sub rfl)⟩
  | @frame ctx Q _ ih =>
    rcases ih with ⟨pm⟩
    rcases hasBndSum_shaped (ctx.map (netPolarity v)) with ⟨zCtx, hCtx⟩
    cases Q with
    | mk K het =>
      cases pm with
      | mk mapK hetM =>
        refine ⟨.mk
          (fun k =>
            let p := mapK k
            ⟨(ShapedBnd.par (ctx.map (netPolarity v)) p.1.1, ShapedBnd.par (ctx.map (netPolarity v)) p.1.2),
             by
               rcases p.2 with ⟨zP, hP1, hP2⟩
               exact ⟨zCtx + zP, hasBndSum_par hCtx hP1, hasBndSum_par hCtx hP2⟩⟩)
          (fun k => ?_)⟩
        have hE := PolyArrowMap.edge_eq (hetM k)
        have h1 : Boundary.map (netPolarity v) (het k).edge.1 = (mapK k).1.1.toBoundary := congrArg Prod.fst hE
        have h2 : Boundary.map (netPolarity v) (het k).edge.2 = (mapK k).1.2.toBoundary := congrArg Prod.snd hE
        have hPar1 : Boundary.map (netPolarity v) (parallelBoundary ctx.toBoundary (het k).edge.1) =
            (ShapedBnd.par (ctx.map (netPolarity v)) (mapK k).1.1).toBoundary := by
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
        have hPar2 : Boundary.map (netPolarity v) (parallelBoundary ctx.toBoundary (het k).edge.2) =
            (ShapedBnd.par (ctx.map (netPolarity v)) (mapK k).1.2).toBoundary := by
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
        exact PolyArrowMap.baseOfEq (polarityColorMap v).sub (polarityColorMap v).sub (Prod.ext hPar1 hPar2)

private theorem linEvalAux_sound (v : Nat) {rest : ProChain.{0, 0} LinTree LinTree}
    (hRest : LinValidChain rest) :
    ∀ {P : Proarrow.{0, 0} LinTree LinTree},
      Nonempty (PolyProfunctorMap (polarityColorMap v).sub (polarityColorMap v).sub
        P (safeShapedModel SameNetPolarity)) →
      Nonempty (PolyProfunctorMap (polarityColorMap v).sub (polarityColorMap v).sub
        (evalChainAux P rest) (safeShapedModel SameNetPolarity)) := by
  induction hRest with
  | nil => intro P hP; exact hP
  | cons hQ _ ih =>
    intro P hP
    rcases hP with ⟨pmP⟩
    rcases ih (linStep_sound v hQ) with ⟨pmRest⟩
    exact ⟨vcomp_safeShapedModel (netPolarity v) SameNetPolarity sameNetPolarity_trans pmP pmRest⟩

/-- Soundness `VirtualCell` theorem: every legal derivation chain in `LinearPolySys`
    projects along `polarityColorMap v` into `safeShapedModel SameNetPolarity`. -/
theorem linValidChain_sound (v : Nat) {ch : ProChain.{0, 0} LinTree LinTree}
    (hCh : LinValidChain ch) :
    Nonempty (VirtualCell (polarityColorMap v) (polarityColorMap v) ch (safeShapedModel SameNetPolarity)) := by
  cases hCh with
  | nil => exact linStep_sound v .id
  | cons hP hRest => exact linEvalAux_sound v hRest (linStep_sound v hP)

/-- Global-point statement for the contraction-requiring tautology `∅ ⊢ [((p ⊸ p ⊸ q) ⊸ (p ⊸ q))]`. -/
def contractionGoal : PolyStmt linearPolyDeduction :=
  linearPolyDeduction.globalStmt contractionFormula

/-- Countermodel Refutation Theorem: `((p ⊸ p ⊸ q) ⊸ (p ⊸ q))` is unprovable in `LinearPolySys`,
    proven via `refute_by_virtual_countermodel` with the `Int` net-polarity countermodel on atom `p`. -/
theorem refute_contraction :
    linearPolySys.Refute contractionGoal := by
  refine refute_by_virtual_countermodel
    (polarityColorMap 0)
    (safeShapedModel SameNetPolarity)
    (fun hValid => linValidChain_sound 0 hValid)
    contractionGoal
    ?_
  rintro ⟨⟨s, t⟩, hSame⟩ hEq
  have h1 : s.toBoundary = Boundary.map (netPolarity 0) Boundary.empty := congrArg Prod.fst hEq
  have h2 : t.toBoundary = Boundary.map (netPolarity 0) (Boundary.unit contractionFormula) := congrArg Prod.snd hEq
  rw [h1, h2] at hSame
  rcases hSame with ⟨z, hzIn, hzOut⟩
  have hEmptyEq : Boundary.map (netPolarity 0) Boundary.empty = (Boundary.empty : Boundary.{0, 0} Int) :=
    Sigma.ext rfl (heq_of_eq (funext fun (x : PEmpty) => PEmpty.elim x))
  have hUnitEq : Boundary.map (netPolarity 0) (Boundary.unit contractionFormula) = Boundary.unit (1 : Int) :=
    rfl
  rw [hEmptyEq] at hzIn
  rw [hUnitEq] at hzOut
  have h0 : z = 0 := (hasBndSum_empty_iff z).mp hzIn
  have h1z : z = 1 := (hasBndSum_unit_iff 1 z).mp hzOut
  omega

end LojitaSys.MathSystem.LinearPolySys
