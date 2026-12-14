import LojitaCtx.ColoredPolycategory

/-
# Lojita System Kernel（`LojitaKernel.Kernel`）
1. 证明 = 可计算世界中的开发（`Sol P`），证伪 = 归谬（`Γ ⊢ [⊥]`）；
2. 相继式 `Γ ⊢ Δ` 即二层颜色树 `TaskTree` 上的 `.lifted` 虚箭头 `SeqPro`，切消即 `Equipment.evalChain`；
3. 双核心构造机制（目标均为求出嵌套保色复函子 `BundledColorFunctor`）：
   - 机制 1（`liftTask`）：总体框架清晰、细节复杂 —— 先立底层蓝图，再提升为高层嵌套保色复函子；
   - 机制 2（`Atlas` / `StackCompat` / `glueFunctor` / `descentTask`）：具体情况简单、总体复杂 ——
     先写各具体情况的局部嵌套保色复函子，再经任意阶自适应叠（`ColorTree`）相容性下降为总体函子；
   NixOS 式双机制配方与逐层搬运代数见 `LojitaKernel.Recipe`。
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

/- ## 机制 2：任意阶叠（自适应 `ColorTree`）局部嵌套保色复函子黏合与下降 -/

/-- 局部碎片图册：各具体情况的有色复范畴 `patch i`（支持任意异构嵌套 `ColorTree`）及跨片重叠多箭头 `overlap`。 -/
structure Atlas.{u, w} (I : Type w) : Type (max (u + 1) (w + 1)) where
  sub     : I → ColorTree.{u, w}
  patch   : (i : I) → ColoredPolycategory.{u, w} (sub i)
  Overlap : Type w
  overlap : Overlap → PolyArrow sub sub

def Atlas.toCat.{u, w} {I : Type w} (A : Atlas.{u, w} I) :
    ColoredPolycategory.{u, w} (.color I A.sub) :=
  .color A.patch A.Overlap A.overlap

def Atlas.ofCat.{u, w} {I : Type w} {sub : I → ColorTree.{u, w}}
    (E : ColoredPolycategory.{u, w} (.color I sub)) : Atlas.{u, w} I :=
  ⟨sub, E.subFiber, E.ArrowIdx, E.arrowAt⟩

def envelopeArrow.{u, w} {cD : ColorTree.{u, w}} (coh : Proarrow.{u, w} cD cD) :
    PolyArrow (fun (_ : PUnit.{w + 1}) => cD) (fun (_ : PUnit.{w + 1}) => cD) :=
  .lifted (Hyperedge.unary PUnit.unit PUnit.unit)
    (pushProf (fun x => ⟨PUnit.unit, x⟩) (fun y => ⟨PUnit.unit, y⟩) coh)

/-- 靶范畴包络：以虚箭头 `coh`（默认取严格保色恒等对角 `companion id`，亦可取高阶内部同构）承载跨片输出一致性。 -/
def codomainEnvelope.{u, w} {cD : ColorTree.{u, w}} (D : ColoredPolycategory.{u, w} cD)
    (coh : Proarrow.{u, w} cD cD := companion (ColorMap.id cD)) :
    ColoredPolycategory.{u, w} (.color PUnit.{w + 1} (fun _ => cD)) :=
  .color (fun _ => D) PUnit.{w + 1} (fun _ => envelopeArrow coh)

/-- 任意阶叠相容性条件（阶数随局部 `ColorTree` 深度自适应，落到 `.point` 即收束为 0-层等式；
    且仅依赖各片 `ColorMap`，与片内箭头实现 `ColorFunctor` 完全解耦，天然支持 Early Cutoff）。 -/
abbrev StackCompatOn.{u, w} {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (coh : Proarrow.{u, w} cD cD)
    (cms : (i : I) → ColorMap (A.sub i) cD) : Type (max (u + 1) (w + 1)) :=
  (a : A.Overlap) →
    PolyArrowMap (f := fun _ => PUnit.unit) (g := fun _ => PUnit.unit)
      cms cms (A.overlap a) (envelopeArrow coh)

abbrev StackCompat.{u, w} {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (D : ColoredPolycategory.{u, w} cD)
    (coh : Proarrow.{u, w} cD cD := companion (ColorMap.id cD))
    (fs : (i : I) → BundledColorFunctor (A.patch i) D) : Type (max (u + 1) (w + 1)) :=
  StackCompatOn A coh (fun i => (fs i).colorMap)

/-- 局部嵌套保色复函子族 + 任意阶叠相容见证打包。 -/
structure DescentDatum.{u, w} {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (D : ColoredPolycategory.{u, w} cD)
    (coh : Proarrow.{u, w} cD cD := companion (ColorMap.id cD)) :
    Type (max (u + 1) (w + 1)) where
  patches : (i : I) → BundledColorFunctor (A.patch i) D
  compat  : StackCompat A D coh patches

/-- 正向黏合：将相容的局部嵌套保色复函子族黏合为单一嵌套保色复函子。 -/
def glueFunctor.{u, w} {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (D : ColoredPolycategory.{u, w} cD)
    (coh : Proarrow.{u, w} cD cD := companion (ColorMap.id cD))
    (d : DescentDatum A D coh) :
    BundledColorFunctor A.toCat (codomainEnvelope D coh) :=
  ⟨.color (fun _ => PUnit.unit) (fun i => (d.patches i).colorMap),
   .color (fun i => (d.patches i).functor) (fun _ => PUnit.unit) d.compat⟩

private theorem polycat_color_inj.{u, w} {O : Type w} {sub : O → ColorTree.{u, w}}
    {fib₁ fib₂ : (o : O) → ColoredPolycategory.{u, w} (sub o)}
    {A₁ A₂ : Type w} {arr₁ : A₁ → PolyArrow sub sub} {arr₂ : A₂ → PolyArrow sub sub}
    (h : ColoredPolycategory.color fib₁ A₁ arr₁ = ColoredPolycategory.color fib₂ A₂ arr₂) :
    fib₁ = fib₂ ∧ A₁ = A₂ ∧ HEq arr₁ arr₂ := by
  have hFib : fib₁ = fib₂ := congrArg ColoredPolycategory.subFiber h
  have hPair : (⟨A₁, arr₁⟩ : (X : Type w) × (X → PolyArrow sub sub)) = ⟨A₂, arr₂⟩ :=
    congrArg (fun E : ColoredPolycategory (.color O sub) =>
      (⟨E.ArrowIdx, E.arrowAt⟩ : (X : Type w) × (X → PolyArrow sub sub))) h
  injection hPair with hA hArr
  exact ⟨hFib, hA, hArr⟩

private def unglueAux.{u, w} {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (D : ColoredPolycategory.{u, w} cD) (coh : Proarrow.{u, w} cD cD)
    {c₁ c₂ : ColorTree.{u, w}} {cm : ColorMap c₁ c₂}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    (fn : ColorFunctor cm E₁ E₂)
    (hC₁ : c₁ = .color I A.sub) (hC₂ : c₂ = .color PUnit.{w + 1} (fun _ => cD))
    (hE₁ : HEq E₁ A.toCat) (hE₂ : HEq E₂ (codomainEnvelope D coh)) :
    DescentDatum A D coh :=
  match c₁, c₂, cm, E₁, E₂, fn with
  | _, _, _, _, _, .point _ _ => Bool.noConfusion (congrArg ColorTree.isColor hC₁)
  | _, _, _, _, _, .color fibF _ arrM =>
      let ⟨hO₁, hSub₁⟩ := ColorTree.color_inj hC₁
      let ⟨hO₂, hSub₂⟩ := ColorTree.color_inj hC₂
      by
        cases hO₁; cases eq_of_heq hSub₁
        cases hO₂; cases eq_of_heq hSub₂
        rcases polycat_color_inj (eq_of_heq hE₁) with ⟨hFib₁, hA₁, hArr₁⟩
        rcases polycat_color_inj (eq_of_heq hE₂) with ⟨hFib₂, hA₂, hArr₂⟩
        cases hFib₁; cases hA₁; cases eq_of_heq hArr₁
        cases hFib₂; cases hA₂; cases eq_of_heq hArr₂
        exact ⟨fun i => ⟨_, fibF i⟩, arrM⟩

/-- 反向拆解：从图册上的单一嵌套保色复函子无损提取各局部函子与重叠相容见证。 -/
def unglueFunctor.{u, w} {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (D : ColoredPolycategory.{u, w} cD)
    (coh : Proarrow.{u, w} cD cD := companion (ColorMap.id cD))
    (G : BundledColorFunctor A.toCat (codomainEnvelope D coh)) :
    DescentDatum A D coh :=
  unglueAux A D coh G.functor rfl rfl HEq.rfl HEq.rfl

theorem unglue_glue.{u, w} {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (D : ColoredPolycategory.{u, w} cD)
    (coh : Proarrow.{u, w} cD cD) (d : DescentDatum A D coh) :
    unglueFunctor A D coh (glueFunctor A D coh d) = d :=
  rfl

private theorem glue_unglueAux.{u, w} {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (D : ColoredPolycategory.{u, w} cD) (coh : Proarrow.{u, w} cD cD)
    {c₁ c₂ : ColorTree.{u, w}} {cm : ColorMap c₁ c₂}
    {E₁ : ColoredPolycategory.{u, w} c₁} {E₂ : ColoredPolycategory.{u, w} c₂}
    (fn : ColorFunctor cm E₁ E₂)
    (hC₁ : c₁ = .color I A.sub) (hC₂ : c₂ = .color PUnit.{w + 1} (fun _ => cD))
    (hE₁ : HEq E₁ A.toCat) (hE₂ : HEq E₂ (codomainEnvelope D coh)) :
    HEq (glueFunctor A D coh (unglueAux A D coh fn hC₁ hC₂ hE₁ hE₂))
        (⟨cm, fn⟩ : BundledColorFunctor E₁ E₂) := by
  cases fn with
  | point _ _ => exact Bool.noConfusion (congrArg ColorTree.isColor hC₁)
  | color fibF mapA arrM =>
    obtain ⟨hO₁, hSub₁⟩ := ColorTree.color_inj hC₁
    obtain ⟨hO₂, hSub₂⟩ := ColorTree.color_inj hC₂
    cases hO₁; cases eq_of_heq hSub₁
    cases hO₂; cases eq_of_heq hSub₂
    rcases polycat_color_inj (eq_of_heq hE₁) with ⟨hFib₁, hA₁, hArr₁⟩
    rcases polycat_color_inj (eq_of_heq hE₂) with ⟨hFib₂, hA₂, hArr₂⟩
    cases hFib₁; cases hA₁; cases eq_of_heq hArr₁
    cases hFib₂; cases hA₂; cases eq_of_heq hArr₂
    exact HEq.rfl

theorem glue_unglue.{u, w} {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (D : ColoredPolycategory.{u, w} cD)
    (coh : Proarrow.{u, w} cD cD)
    (G : BundledColorFunctor A.toCat (codomainEnvelope D coh)) :
    glueFunctor A D coh (unglueFunctor A D coh G) = G := by
  cases G with
  | mk cm fn => exact eq_of_heq (glue_unglueAux A D coh fn rfl rfl HEq.rfl HEq.rfl)

/-- 有效下降覆盖：将图册上的相容局部函子族下降为总体空间上的嵌套保色复函子 `E → DOut`。 -/
structure DescentCover.{u, w} {I : Type w} {cD cE cDOut : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (D : ColoredPolycategory.{u, w} cD) (coh : Proarrow.{u, w} cD cD)
    (E : ColoredPolycategory.{u, w} cE) (DOut : ColoredPolycategory.{u, w} cDOut) :
    Type (max (u + 1) (w + 1)) where
  descend : DescentDatum A D coh → BundledColorFunctor E DOut

/-- 规范无压平下降覆盖（故意不压平奇点结构，保留完整多层 `ColorTree` 骨架）。 -/
def DescentCover.unflattened.{u, w} {I : Type w} {cD : ColorTree.{u, w}}
    (A : Atlas.{u, w} I) (D : ColoredPolycategory.{u, w} cD)
    (coh : Proarrow.{u, w} cD cD := companion (ColorMap.id cD)) :
    DescentCover A D coh A.toCat (codomainEnvelope D coh) :=
  ⟨glueFunctor A D coh⟩

/- ## 相继式任务向机制 2（任意阶叠下降与跨片反驳）的拓展 -/

/-- 总体函子任务缩写。 -/
def functorTask.{u, w} {c₁ c₂ : ColorTree.{u, w}}
    (E₁ : ColoredPolycategory.{u, w} c₁) (E₂ : ColoredPolycategory.{u, w} c₂)
    (Adm : BundledColorFunctor E₁ E₂ → Prop)
    (Spec : BundledColorFunctor E₁ E₂ → Prop) : Task.{max (u + 1) (w + 1)} :=
  ⟨BundledColorFunctor E₁ E₂, Adm, Spec⟩

/-- 给定已求出的各局部情况函子 `fs` 后，单独核验/构造重叠相容性的胶水任务。 -/
def glueTask.{u, w} {I : Type w} {cD cE cDOut : ColorTree.{u, w}}
    {A : Atlas.{u, w} I} {D : ColoredPolycategory.{u, w} cD} {coh : Proarrow.{u, w} cD cD}
    {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
    (cover : DescentCover A D coh E DOut)
    (globalTask : Task.{max (u + 1) (w + 1)})
    (hCarrier : globalTask.Carrier = BundledColorFunctor E DOut)
    (fs : (i : I) → BundledColorFunctor (A.patch i) D) : Task.{max (u + 1) (w + 1)} :=
  ⟨StackCompat A D coh fs,
   fun c => globalTask.Adm (hCarrier.symm ▸ cover.descend ⟨fs, c⟩),
   fun c => globalTask.Spec (hCarrier.symm ▸ cover.descend ⟨fs, c⟩)⟩

def gluePro.{u, w} {I : Type w} {cD cE cDOut : ColorTree.{u, w}}
    {A : Atlas.{u, w} I} {D : ColoredPolycategory.{u, w} cD} {coh : Proarrow.{u, w} cD cD}
    {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
    (cover : DescentCover A D coh E DOut)
    (globalTask : Task.{max (u + 1) (w + 1)})
    (hCarrier : globalTask.Carrier = BundledColorFunctor E DOut)
    (fs : (i : I) → BundledColorFunctor (A.patch i) D) : SeqPro.{max (u + 1) (w + 1)} :=
  transportPro (glueTask cover globalTask hCarrier fs) globalTask
    (fun c => hCarrier.symm ▸ cover.descend ⟨fs, c⟩)
    (fun _ h => h) (fun _ _ h => h)

/-- 从 `.lifted` 多箭头态射无损投影出纤维层 `PolyProfunctorMap`（兼容 `-DgenCtorIdx=false`，供任意阶叠冲突反驳逐层消解）。 -/
def unliftArrowMap.{u, w} {S₁ S₂ T₁ T₂ : Type w}
    {inC₁ : S₁ → ColorTree.{u, w}} {inC₂ : S₂ → ColorTree.{u, w}}
    {outC₁ : T₁ → ColorTree.{u, w}} {outC₂ : T₂ → ColorTree.{u, w}}
    {f : S₁ → S₂} {g : T₁ → T₂}
    {cmIn : (x : S₁) → ColorMap (inC₁ x) (inC₂ (f x))}
    {cmOut : (y : T₁) → ColorMap (outC₁ y) (outC₂ (g y))}
    {e₁ : Hyperedge.{w, w, w} S₁ T₁}
    {P₁ : PolyProfunctor (fiberColor inC₁ e₁.1) (fiberColor outC₁ e₁.2)}
    {P₂ : PolyProfunctor (fiberColor inC₂ (Boundary.map f e₁.1)) (fiberColor outC₂ (Boundary.map g e₁.2))}
    {a₁ : PolyArrow inC₁ outC₁} {a₂ : PolyArrow inC₂ outC₂}
    (am : PolyArrowMap cmIn cmOut a₁ a₂)
    (h₁ : PolyArrow.lifted e₁ P₁ = a₁)
    (h₂ : PolyArrow.lifted (Hyperedge.map f g e₁) P₂ = a₂) :
    PolyProfunctorMap (fiberColorMap cmIn e₁.1) (fiberColorMap cmOut e₁.2) P₁ P₂ := by
  cases am with
  | base _ _ _ => exact Bool.noConfusion (congrArg PolyArrow.isLifted h₁)
  | lifted _ _ _ pm =>
    obtain ⟨hE₁, hP₁⟩ := PolyArrow.lifted_inj h₁; subst hE₁; cases eq_of_heq hP₁
    obtain ⟨_, hP₂⟩ := PolyArrow.lifted_inj h₂; cases eq_of_heq hP₂
    exact pm

/-- 跨片冲突反驳相继式（Dialectica `[glueTask] ⊢ [⊥]`）：局部函子把重叠区的同一输入当成了不同输入。 -/
def refuteGluePro.{u, w} {I : Type w} {cD cE cDOut : ColorTree.{u, w}}
    {A : Atlas.{u, w} I} {D : ColoredPolycategory.{u, w} cD} {coh : Proarrow.{u, w} cD cD}
    {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
    (cover : DescentCover A D coh E DOut)
    (globalTask : Task.{max (u + 1) (w + 1)})
    (hCarrier : globalTask.Carrier = BundledColorFunctor E DOut)
    (fs : (i : I) → BundledColorFunctor (A.patch i) D)
    (hConflict : StackCompat A D coh fs → False) : SeqPro.{max (u + 1) (w + 1)} :=
  refutePro (Boundary.unit (glueTask cover globalTask hCarrier fs))
    (fun γ => hConflict (γ PUnit.unit).down.1)

/-- 完整下降任务：由各局部情况任务 `localTasks i` + 任意阶叠相容见证直接下降至总体函子任务。 -/
def descentTask.{u, w} {I : Type w} {cD cE cDOut : ColorTree.{u, w}}
    {A : Atlas.{u, w} I} {D : ColoredPolycategory.{u, w} cD} {coh : Proarrow.{u, w} cD cD}
    {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
    (cover : DescentCover A D coh E DOut)
    (localAdm : (i : I) → BundledColorFunctor (A.patch i) D → Prop)
    (localSpec : (i : I) → BundledColorFunctor (A.patch i) D → Prop)
    (globalSpec : BundledColorFunctor E DOut → Prop) : Task.{max (u + 1) (w + 1)} :=
  ⟨DescentDatum A D coh,
   fun d => ∀ i, localAdm i (d.patches i),
   fun d => (∀ i, localSpec i (d.patches i)) ∧ globalSpec (cover.descend d)⟩

def descentPro.{u, w} {I : Type w} {cD cE cDOut : ColorTree.{u, w}}
    {A : Atlas.{u, w} I} {D : ColoredPolycategory.{u, w} cD} {coh : Proarrow.{u, w} cD cD}
    {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
    (cover : DescentCover A D coh E DOut)
    (localAdm : (i : I) → BundledColorFunctor (A.patch i) D → Prop)
    (localSpec : (i : I) → BundledColorFunctor (A.patch i) D → Prop)
    (globalAdm : BundledColorFunctor E DOut → Prop)
    (globalSpec : BundledColorFunctor E DOut → Prop)
    (hAdm : ∀ d : DescentDatum A D coh, (∀ i, localAdm i (d.patches i)) → globalAdm (cover.descend d)) :
    SeqPro.{max (u + 1) (w + 1)} :=
  transportPro
    (descentTask cover localAdm localSpec globalSpec)
    (functorTask E DOut globalAdm globalSpec)
    cover.descend hAdm (fun _ _ h => h.2)

def patchFrontier.{u, w} {I : Type w}
    (localTasks : I → Task.{max (u + 1) (w + 1)}) : Frontier.{max (u + 1) (w + 1)} :=
  ⟨ULift.{max (u + 2) (w + 2)} I, fun i => localTasks i.down⟩

/-- 并行多前提汇合下降相继式（`patchFrontier localTasks ⊢ [globalTask]`）：
    当各局部任务规约已锁定重叠边界契约（从而由各局部解可构造 `StackCompat`）时，并行局部解直接切消合成总体解。 -/
def fanInDescentPro.{u, w} {I : Type w}
    {cD cE cDOut : ColorTree.{u, w}}
    {A : Atlas.{u, w} I} {D : ColoredPolycategory.{u, w} cD} {coh : Proarrow.{u, w} cD cD}
    {E : ColoredPolycategory.{u, w} cE} {DOut : ColoredPolycategory.{u, w} cDOut}
    (localTasks : I → Task.{max (u + 1) (w + 1)})
    (extract : (i : I) → Sol (localTasks i) → BundledColorFunctor (A.patch i) D)
    (cover : DescentCover A D coh E DOut)
    (globalAdm : BundledColorFunctor E DOut → Prop)
    (globalSpec : BundledColorFunctor E DOut → Prop)
    (mkCompat : (γ : Val (patchFrontier.{u, w} localTasks)) →
      StackCompat A D coh (fun i => extract i (γ (.up i)).down))
    (hAdm : ∀ γ : Val (patchFrontier.{u, w} localTasks),
      globalAdm (cover.descend ⟨fun i => extract i (γ (.up i)).down, mkCompat γ⟩))
    (hSpec : ∀ γ : Val (patchFrontier.{u, w} localTasks),
      globalSpec (cover.descend ⟨fun i => extract i (γ (.up i)).down, mkCompat γ⟩)) :
    SeqPro.{max (u + 1) (w + 1)} :=
  seqPro (patchFrontier.{u, w} localTasks) (Boundary.unit (functorTask E DOut globalAdm globalSpec))
    (fun γ _ => .up ⟨cover.descend ⟨fun i => extract i (γ (.up i)).down, mkCompat γ⟩, hAdm γ, hSpec γ⟩)

end LojitaKernel.Kernel
