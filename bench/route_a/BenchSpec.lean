import LojitaKernel.Kernel

namespace LojitaBench.RouteA.Spec
open LojitaCtx.ColoredPolycategory LojitaKernel.Kernel

/-
# Route A Mini-Benchmark 规约（CLEVER / VERINA 风格 + Dialectica 反驳 + Transport）
零第三方库依赖，全部用 `LojitaKernel.Kernel.Task` 形式化建模，直接交 `lojita-kerneld` 验章。
-/

/-- 严格递增（去重且有序）谓词。 -/
def StrictlySorted : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlySorted (b :: rest)

/-- 非递减（已排序输入前提）谓词。 -/
def NonDecreasing : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ NonDecreasing (b :: rest)

/-- A1：对已排序整数列表去重，保持元素成员关系且严格递增。 -/
def taskDedupSorted : Task.{0} :=
  ⟨List Int → List Int,
   fun _ => True,
   fun f => ∀ xs, NonDecreasing xs →
     StrictlySorted (f xs) ∧ (∀ x, x ∈ f xs ↔ x ∈ xs)⟩

/-- A4（Transport 演化目标）：在 A1 基础上同时返回去重后的精确长度。 -/
def taskDedupSortedWithLen : Task.{0} :=
  ⟨List Int → List Int × Nat,
   fun _ => True,
   fun g => ∀ xs, NonDecreasing xs →
     StrictlySorted (g xs).1 ∧ (∀ x, x ∈ (g xs).1 ↔ x ∈ xs) ∧ (g xs).2 = (g xs).1.length⟩

/-- 平衡括号归纳规约（仅关注 `'('` 与 `')'`，其余字符忽略或要求全为括号）。 -/
inductive Balanced : List Char → Prop where
  | nil  : Balanced []
  | wrap : Balanced s → Balanced ('(' :: s ++ [')'])
  | seq  : Balanced s₁ → Balanced s₂ → Balanced (s₁ ++ s₂)

/-- A2：判断仅含 `'('` 与 `')'` 的字符列表是否满足 `Balanced` 规约。 -/
def taskBalancedParens : Task.{0} :=
  ⟨List Char → Bool,
   fun _ => True,
   fun f => ∀ s, (∀ c ∈ s, c = '(' ∨ c = ')') → (f s = true ↔ Balanced s)⟩

/-- A3（故意不可满足耦合规约，用于正反 `race` + 反驳短路实测）：
    要求对所有整数列表既返回严格递增列表，又保证长度永远等于原列表长度（对 `[0, 0]` 矛盾）。 -/
def taskImpossibleDedup : Task.{0} :=
  ⟨List Int → List Int,
   fun _ => True,
   fun f => ∀ xs, NonDecreasing xs →
     StrictlySorted (f xs) ∧ (∀ x, x ∈ f xs ↔ x ∈ xs) ∧ (f xs).length = xs.length⟩

end LojitaBench.RouteA.Spec
