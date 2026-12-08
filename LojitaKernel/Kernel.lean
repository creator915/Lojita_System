import LojitaCtx.ColoredPolycategory

/-
# Lojita System Kernel（`LojitaKernel.Kernel`）
1. 证明 = 可计算世界中的开发（`Sol P`），证伪 = 归谬（`Γ ⊢ [⊥]`）；
2. 相继式 `Γ ⊢ Δ` 即二层颜色树 `TaskTree` 上的 `.lifted` 虚箭头 `SeqPro`，切消即 `Equipment.evalChain`；
3. Kernel 仅锁逻辑合法性，并发竞速、抢占清理、局部服务与验章由 `Ownership.Prog` 与 `lojita-kerneld` 承担。
-/

namespace LojitaKernel.Kernel
open LojitaCtx.ColoredPolycategory

/-- 开发任务：候选程序空间 `Carrier`（如 `BundledColorFunctor` 或 `Ownership.Prog`）、世界判准 `Adm` 与规约 `Spec`。 -/
structure Task.{v} : Type (v + 1) where
  Carrier : Type v
  Adm     : Carrier → Prop
  Spec    : Carrier → Prop

abbrev Sol.{v} (P : Task.{v}) : Type v := { x : P.Carrier // P.Adm x ∧ P.Spec x }
abbrev Verdict.{v} (Q : Task.{v}) : Type v := Sol Q ⊕ ULift.{v} (PLift (Sol Q → False))
def Task.bot.{v} : Task.{v} := ⟨PEmpty.{v + 1}, PEmpty.elim, PEmpty.elim⟩

/-- 二层颜色树 `TaskTree`：外层对象为任务 `Task`，内层纤维为合法解 `Sol P`。 -/
abbrev TaskTree.{v} : ColorTree.{v + 1, v + 1} :=
  .color Task.{v} (fun P => ColorTree.mono (ULift.{v + 1} (Sol P)) id)

abbrev Frontier.{v} := Boundary.{v + 1, v + 1} Task.{v}
abbrev Val.{v} (Γ : Frontier.{v}) : Type (v + 1) := (i : Γ.1) → ULift.{v + 1} (Sol (Γ.2 i))
abbrev SeqPro.{v} := Proarrow.{v + 1, v + 1} TaskTree.{v} TaskTree.{v}
abbrev SeqChain.{v} := ProChain.{v + 1, v + 1} TaskTree.{v} TaskTree.{v}

def parFrontier.{v} (Γ₁ Γ₂ : Frontier.{v}) : Frontier.{v} := ⟨Γ₁.1 ⊕ Γ₂.1, Sum.elim Γ₁.2 Γ₂.2⟩
def valEdge.{v} (Γ : Frontier.{v}) (γ : Val Γ) :
    Boundary.{v + 1, v + 1} (FiberObj TaskTree.{v}.subColor Γ) := ⟨Γ.1, fun i => ⟨i, γ i⟩⟩

/-- 相继式 `Γ ⊢ Δ` 的纤维 `PolyProfunctor`、虚箭头 `SeqPro` 与 `ColoredPolycategory.lift` 打包。 -/
def seqProf.{v} (Γ Δ : Frontier.{v}) (f : Val Γ → Val Δ) :
    PolyProfunctor (fiberColor TaskTree.{v}.subColor Γ) (fiberColor TaskTree.{v}.subColor Δ) :=
  .mk (Val Γ) (fun γ => .base (valEdge Γ γ, valEdge Δ (f γ)))

def seqPro.{v} (Γ Δ : Frontier.{v}) (f : Val Γ → Val Δ) : SeqPro.{v} :=
  .mk PUnit (fun _ => .lifted (Γ, Δ) (seqProf Γ Δ f))

def taskCat.{v} (A : Type (v + 1)) (edge : A → Hyperedge.{v + 1, v + 1, v + 1} Task.{v} Task.{v})
    (step : (a : A) → Val (edge a).1 → Val (edge a).2) : ColoredPolycategory.{v + 1, v + 1} TaskTree.{v} :=
  (ColoredPolycategory.ofType Task.{v} A edge).lift
    { subColor  := fun P => ColorTree.mono (ULift.{v + 1} (Sol P)) id
      objCat    := fun P => ColoredPolycategory.ofType (ULift.{v + 1} (Sol P)) PEmpty PEmpty.elim
      L         := fun _ => PUnit
      arrowProf := fun a _ => seqProf (edge a).1 (edge a).2 (step a) }

/- ## 虚装备切消与一致性（`Realizes` / `vcompProf` / `evalChain`） -/

def ArrowRealizes.{v} (Γ Δ : Frontier.{v}) (f : Val Γ → Val Δ) :
    PolyArrow TaskTree.{v}.subColor TaskTree.{v}.subColor → Prop
  | .base _ => False
  | .lifted (Γ', Δ') (.mk M h) =>
      ∃ (hΓ : Γ' = Γ) (hΔ : Δ' = Δ), ∀ γ : Val Γ',
        ∃ m : M, (h m).isLifted = false ∧ (h m).edge = (valEdge Γ' γ, valEdge Δ' (hΔ.symm ▸ f (hΓ ▸ γ)))

def Realizes.{v} (P : SeqPro.{v}) (Γ Δ : Frontier.{v}) (f : Val Γ → Val Δ) : Prop :=
  match P with | .mk _ het => ∃ k, ArrowRealizes Γ Δ f (het k)

theorem realizes_seqPro.{v} (Γ Δ : Frontier.{v}) (f : Val Γ → Val Δ) :
    Realizes (seqPro Γ Δ f) Γ Δ f := ⟨PUnit.unit, rfl, rfl, fun γ => ⟨γ, rfl, rfl⟩⟩

theorem realizes_nil.{v} (P : Task.{v}) :
    Realizes (evalChain (.nil TaskTree.{v})) (Boundary.unit P) (Boundary.unit P) id :=
  ⟨P, rfl, rfl, fun γ => ⟨γ .unit, rfl, rfl⟩⟩

private theorem baseComp.{v} {S M T : Type (v + 1)}
    {c₁ : S → ColorTree.{v + 1, v + 1}} {c₂ : M → ColorTree.{v + 1, v + 1}} {c₃ : T → ColorTree.{v + 1, v + 1}}
    {a₁ : PolyArrow c₁ c₂} {a₂ : PolyArrow c₂ c₃} (c : Composable a₁ a₂)
    (hb₁ : a₁.isLifted = false) (hb₂ : a₂.isLifted = false) :
    (composeArrow a₁ a₂ c).isLifted = false ∧ (composeArrow a₁ a₂ c).edge = (a₁.edge.1, a₂.edge.2) := by
  cases a₁ with
  | base _ => cases a₂ with | base _ => exact ⟨rfl, rfl⟩ | lifted _ _ => exact Bool.noConfusion hb₂
  | lifted _ _ => exact Bool.noConfusion hb₁

private theorem arrowRealizes_comp.{v}
    {a₁ a₂ : PolyArrow TaskTree.{v}.subColor TaskTree.{v}.subColor}
    {Γ M Δ : Frontier.{v}} {f₁ : Val Γ → Val M} {f₂ : Val M → Val Δ}
    (h₁ : ArrowRealizes Γ M f₁ a₁) (h₂ : ArrowRealizes M Δ f₂ a₂) :
    ∃ c : Composable a₁ a₂, ArrowRealizes Γ Δ (fun γ => f₂ (f₁ γ)) (composeArrow a₁ a₂ c) := by
  cases a₁ with
  | base _ => exact False.elim h₁
  | lifted e₁ prof₁ => cases a₂ with
    | base _ => exact False.elim h₂
    | lifted e₂ prof₂ =>
      rcases e₁ with ⟨Γ₁, M₁⟩; rcases e₂ with ⟨M₂, Δ₂⟩
      cases prof₁ with | mk _ h₁' => cases prof₂ with | mk _ h₂' =>
      rcases h₁ with ⟨rfl, rfl, hr₁⟩; rcases h₂ with ⟨rfl, rfl, hr₂⟩
      refine ⟨⟨⟨⟨rfl, rfl⟩⟩⟩, rfl, rfl, fun γ => ?_⟩
      rcases hr₁ γ with ⟨i₁, hb₁, hi₁⟩; rcases hr₂ (f₁ γ) with ⟨i₂, hb₂, hi₂⟩
      let c : Composable (h₁' i₁) (h₂' i₂) :=
        ⟨⟨⟨hb₁.trans hb₂.symm, (congrArg Prod.snd hi₁).trans (congrArg Prod.fst hi₂).symm⟩⟩⟩
      exact ⟨⟨i₁, i₂, c⟩, (baseComp c hb₁ hb₂).1,
        (baseComp c hb₁ hb₂).2.trans
          ((congrArg (·, (h₂' i₂).edge.2) (congrArg Prod.fst hi₁)).trans
           (congrArg (valEdge Γ₁ γ, ·) (congrArg Prod.snd hi₂)))⟩

/-- **切消主定理（`vcompProf` / `evalChain`）**：统一正向组装、前提消除与反驳传播。 -/
theorem realizes_vcomp.{v} {P₁ P₂ : SeqPro.{v}} {Γ M Δ : Frontier.{v}}
    {f₁ : Val Γ → Val M} {f₂ : Val M → Val Δ}
    (h₁ : Realizes P₁ Γ M f₁) (h₂ : Realizes P₂ M Δ f₂) :
    Realizes (vcompProf P₁ P₂) Γ Δ (fun γ => f₂ (f₁ γ)) := by
  cases P₁ with | mk _ het₁ => cases P₂ with | mk _ het₂ =>
  rcases h₁ with ⟨k₁, hr₁⟩; rcases h₂ with ⟨k₂, hr₂⟩
  rcases arrowRealizes_comp hr₁ hr₂ with ⟨c, hrc⟩; exact ⟨⟨k₁, k₂, c⟩, hrc⟩

theorem realizes_cons.{v} {P Q : SeqPro.{v}} {rest : SeqChain.{v}}
    {Γ M Δ : Frontier.{v}} {f : Val Γ → Val M} {g : Val M → Val Δ}
    (h₁ : Realizes P Γ M f) (h₂ : Realizes (evalChain (.cons Q rest)) M Δ g) :
    Realizes (evalChain (.cons P (.cons Q rest))) Γ Δ (fun γ => g (f γ)) :=
  realizes_vcomp h₁ h₂

/-- **一致性主定理**：不可能对同一任务同时存在闭合解（`∅ ⊢ [Q]`）与反驳（`[Q] ⊢ [⊥]`）。 -/
theorem soundness.{v} {P₁ P₂ : SeqPro.{v}} {Q : Task.{v}}
    {f : Val Boundary.empty → Val (Boundary.unit Q)} {g : Val (Boundary.unit Q) → Val (Boundary.unit Task.bot)}
    (hSolve : Realizes P₁ Boundary.empty (Boundary.unit Q) f)
    (hRefute : Realizes P₂ (Boundary.unit Q) (Boundary.unit Task.bot) g) : False :=
  have _ := realizes_vcomp hSolve hRefute
  PEmpty.elim (g (f (fun i => PEmpty.elim i)) PUnit.unit).down.1

/- ## Dialectica（解/反驳/耦合切口）、结构与旁路、`Lift` 与 `Transport` -/

def solvePro.{v} (Q : Task.{v}) (w : Sol Q) : SeqPro.{v} :=
  seqPro Boundary.empty (Boundary.unit Q) (fun _ _ => .up w)
def refutePro.{v} (Γ : Frontier.{v}) (h : Val Γ → False) : SeqPro.{v} :=
  seqPro Γ (Boundary.unit Task.bot) (fun γ _ => False.elim (h γ))
def reindexPro.{v} {Γ Δ : Frontier.{v}} (r : Δ.1 → Γ.1) (h : ∀ j, Γ.2 (r j) = Δ.2 j) : SeqPro.{v} :=
  seqPro Γ Δ (fun γ j => h j ▸ γ (r j))
def parPro.{v} {Γ₁ Γ₂ Δ₁ Δ₂ : Frontier.{v}} (f₁ : Val Γ₁ → Val Δ₁) (f₂ : Val Γ₂ → Val Δ₂) : SeqPro.{v} :=
  seqPro (parFrontier Γ₁ Γ₂) (parFrontier Δ₁ Δ₂) fun γ => fun
    | .inl i => f₁ (fun a => γ (.inl a)) i | .inr j => f₂ (fun b => γ (.inr b)) j
def transportPro.{v} (P Q : Task.{v}) (t : P.Carrier → Q.Carrier)
    (hAdm : ∀ x, P.Adm x → Q.Adm (t x)) (hSpec : ∀ x, P.Adm x → P.Spec x → Q.Spec (t x)) : SeqPro.{v} :=
  seqPro (Boundary.unit P) (Boundary.unit Q)
    (fun γ _ => .up ⟨t (γ .unit).down.1, hAdm _ (γ .unit).down.2.1, hSpec _ (γ .unit).down.2.1 (γ .unit).down.2.2⟩)

def Coupled.{v} {I : Type v} (sub : I → Task.{v}) (Q : Task.{v})
    (assemble : ((i : I) → (sub i).Carrier) → Q.Carrier) : Task.{v} :=
  ⟨(i : I) → (sub i).Carrier, fun cs => ∀ i, (sub i).Adm (cs i),
    fun cs => (∀ i, (sub i).Spec (cs i)) ∧ Q.Spec (assemble cs)⟩

def coupledPro.{v} {I : Type v} (sub : I → Task.{v}) (Q : Task.{v})
    (assemble : ((i : I) → (sub i).Carrier) → Q.Carrier)
    (hAdm : ∀ cs, (∀ i, (sub i).Adm (cs i)) → Q.Adm (assemble cs)) : SeqPro.{v} :=
  transportPro (Coupled sub Q assemble) Q assemble hAdm (fun _ _ h => h.2)

def liftTask.{u, w} {cE₁ cE₂ cB₁ cB₂ : ColorTree.{u, w}}
    {E₁ : ColoredPolycategory.{u, w} cE₁} {E₂ : ColoredPolycategory.{u, w} cE₂}
    {B₁ : ColoredPolycategory.{u, w} cB₁} {B₂ : ColoredPolycategory.{u, w} cB₂}
    (Adm : BundledColorFunctor E₁ E₂ → Prop)
    (p₁ : BundledColorFunctor E₁ B₁) (p₂ : BundledColorFunctor E₂ B₂)
    (f : BundledColorFunctor B₁ B₂) : Task.{max (u + 1) (w + 1)} :=
  ⟨BundledColorFunctor E₁ E₂, Adm, fun g => Nonempty (FunctorSquareCommutes g.functor f.functor p₁.functor p₂.functor)⟩

end LojitaKernel.Kernel
