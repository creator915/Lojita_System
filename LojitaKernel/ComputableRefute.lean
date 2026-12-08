import Mathlib.Computability.Halting
import LojitaCtx.ColoredPolycategory

namespace LojitaKernel.ComputableRefute

open LojitaCtx.ColoredPolycategory

/-
# 可计算世界的反驳（`LojitaKernel.ComputableRefute`）

拿着规约（源/目标有色复范畴 `S, T` 与定律 `Laws`），证明不存在可计算的保色函子满足 `Laws`：
`∀ F : BundledColorFunctor S T, IsComputableFunctor F → Laws F → False`。

- 一阶可编码类型 `[Primcodable α] [Primcodable β]`：直接复用 Mathlib 现成的 `Computable`（自带 Rice / 停机不可判定）；
- 高阶无穷序列输入 `(Nat → Bool) → β`（离散输出）：停机检查只看有限前缀（连续模）。
-/

/-- 任意类型对 `(α, β)` 上的“可计算函数”前提。 -/
@[class] structure ComputableFun (α β : Type) where
  IsComp : (α → β) → Prop

/-- 一阶可编码类型直接复用 Mathlib 现成的 `Computable`。 -/
@[instance 100] def instComputableFunPrimcodable
    (α β : Type) [Primcodable α] [Primcodable β] : ComputableFun α β where
  IsComp := Computable

/-- 离散输出标记：停机时一次吐出完整离散值，故对无穷序列输入必满足有限连续模。 -/
@[class] structure DiscreteOut (β : Type) : Prop where
@[instance] def instDiscreteOutBool : DiscreteOut Bool := ⟨⟩
@[instance] def instDiscreteOutNat : DiscreteOut Nat := ⟨⟩

/-- 高阶无穷序列输入 `(Nat → Bool) → β` 的有限检查前提（连续模）。 -/
@[instance] def instComputableFunSeq (β : Type) [DiscreteOut β] : ComputableFun (Nat → Bool) β where
  IsComp f :=
    ∀ g : Nat → Bool, ∃ M : Nat, ∀ g' : Nat → Bool, (∀ n < M, g' n = g n) → f g' = f g

/-- 透传 `ColorTree.color` / `ColorTree.mono` 的顶层对象类型，使类型类合成直接命中 `ComputableFun O₁ O₂`。 -/
@[instance] def instComputableFunColor.{u} {O₁ O₂ : Type}
    {sub₁ : O₁ → ColorTree.{u, 0}} {sub₂ : O₂ → ColorTree.{u, 0}}
    [inst : ComputableFun O₁ O₂] :
    ComputableFun (ColorTree.color O₁ sub₁).Obj (ColorTree.color O₂ sub₂).Obj :=
  inst

@[instance] def instComputableFunMono.{u} {α₁ α₂ : Type u} {O₁ O₂ : Type}
    {pt₁ : O₁ → α₁} {pt₂ : O₂ → α₂}
    [inst : ComputableFun O₁ O₂] :
    ComputableFun (ColorTree.mono O₁ pt₁).Obj (ColorTree.mono O₂ pt₂).Obj :=
  inst

/-- 保色函子的可计算前提：其对象映射 `F.colorMap.mapObj` 为可计算函数。 -/
def IsComputableFunctor.{u} {c₁ c₂ : ColorTree.{u, 0}}
    {S : ColoredPolycategory.{u, 0} c₁} {T : ColoredPolycategory.{u, 0} c₂}
    [inst : ComputableFun c₁.Obj c₂.Obj]
    (F : BundledColorFunctor S T) : Prop :=
  inst.IsComp F.colorMap.mapObj

/-- 可计算世界的反驳命题：假设存在满足规约 `Laws` 的可计算保色函子，推出 `False`。 -/
abbrev RefuteComputable.{u} {c₁ c₂ : ColorTree.{u, 0}}
    {S : ColoredPolycategory.{u, 0} c₁} {T : ColoredPolycategory.{u, 0} c₂}
    [ComputableFun c₁.Obj c₂.Obj]
    (Laws : BundledColorFunctor S T → Prop) : Prop :=
  ∀ F : BundledColorFunctor S T, IsComputableFunctor F → Laws F → False

/- ## 示例：直接从前提 `IsComputableFunctor F` 导出 `False` -/

/-- 例 1（一阶，复用 Mathlib `halting_problem`）：反驳停机判定函子规约。 -/
theorem refute_halting (n : Nat) :
    RefuteComputable
      (S := ColoredPolycategory.ofType Nat.Partrec.Code PEmpty PEmpty.elim)
      (T := ColoredPolycategory.ofType Bool PEmpty PEmpty.elim)
      (fun F => ∀ c, F.colorMap.mapObj c = true ↔ (Nat.Partrec.Code.eval c n).Dom) := by
  intro F hComp hLaws
  exact ComputablePred.halting_problem n
    (ComputablePred.computable_iff.2 ⟨F.colorMap.mapObj, hComp, funext fun c => propext (hLaws c).symm⟩)

/-- 例 2（一阶，复用 Mathlib `rice`）：反驳任意非平凡程序语义判定函子规约。 -/
theorem refute_rice (C : Set (Nat →. Nat)) {f g : Nat →. Nat}
    (hf : Nat.Partrec f) (hg : Nat.Partrec g) (hfC : f ∈ C) (hgC : g ∉ C) :
    RefuteComputable
      (S := ColoredPolycategory.ofType Nat.Partrec.Code PEmpty PEmpty.elim)
      (T := ColoredPolycategory.ofType Bool PEmpty PEmpty.elim)
      (fun F => ∀ c, F.colorMap.mapObj c = true ↔ Nat.Partrec.Code.eval c ∈ C) := by
  intro F hComp hLaws
  exact hgC (ComputablePred.rice C
    (ComputablePred.computable_iff.2 ⟨F.colorMap.mapObj, hComp, funext fun c => propext (hLaws c).symm⟩)
    hf hg hfC)

/-- 例 3（高阶无穷序列输入，有限连续模）：反驳“判断无穷序列是否全为 `false`”函子规约。 -/
theorem refute_all_false :
    RefuteComputable
      (S := ColoredPolycategory.ofType (Nat → Bool) PEmpty PEmpty.elim)
      (T := ColoredPolycategory.ofType Bool PEmpty PEmpty.elim)
      (fun F => ∀ g, F.colorMap.mapObj g = true ↔ ∀ n : Nat, g n = false) := by
  intro F hCont hLaws
  let zero : Nat → Bool := fun _ => false
  rcases hCont zero with ⟨M, hMod⟩
  let spike : Nat → Bool := fun n => if n = M then true else false
  have hEq : F.colorMap.mapObj spike = F.colorMap.mapObj zero :=
    hMod spike (fun n hn => by simp [spike, zero, Nat.ne_of_lt hn])
  have hBad := ((hLaws spike).mp (hEq.trans ((hLaws zero).mpr (fun _ => rfl)))) M
  simp [spike] at hBad

end LojitaKernel.ComputableRefute
