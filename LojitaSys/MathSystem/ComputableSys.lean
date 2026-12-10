import Mathlib.Computability.Halting
import LojitaCtx.ColoredPolycategory
import LojitaKernel.Kernel
import LojitaKernel.ComputableRefute
import LojitaSys.MathSystem.Base
import LojitaSys.MathSystem.Proofs

namespace LojitaSys.MathSystem.ComputableSys
open LojitaCtx.ColoredPolycategory LojitaKernel.Kernel LojitaKernel.ComputableRefute
open LojitaSys.MathSystem.Base LojitaSys.MathSystem.Proofs

/- ## 1. Pluggable Computable Subcategory `MathSystem` -/

/-- A specification statement in the computable subcategory:
    two colored polycategories `S`, `T`, a `ComputableFun` notion on their object sets,
    and a behavioral law predicate `Laws` over tight `BundledColorFunctor S T`. -/
structure ComputableGoal.{u} : Type (u + 2) where
  c₁   : ColorTree.{u, 0}
  c₂   : ColorTree.{u, 0}
  S    : ColoredPolycategory.{u, 0} c₁
  T    : ColoredPolycategory.{u, 0} c₂
  inst : ComputableFun c₁.Obj c₂.Obj
  Laws : BundledColorFunctor S T → Prop

/-- Lower a `ComputableGoal` to a `LojitaKernel.Kernel.Task` whose admissibility is `IsComputableFunctor`. -/
def ComputableGoal.toTask.{u} (g : ComputableGoal.{u}) : Task.{u + 1} where
  Carrier := BundledColorFunctor g.S g.T
  Adm     := @IsComputableFunctor.{u} g.c₁ g.c₂ g.S g.T g.inst
  Spec    := g.Laws

/-- Canonical pluggable `MathSystem` for the computable subcategory of Lean 4,
    built via `MathSystem.pullback` from `taskMathSystem`. -/
def computableSys.{u} : MathSystem.{u + 2, u + 1} :=
  taskMathSystem.{u + 1}.pullback ComputableGoal.toTask.{u}

/-- Universe-0 computable subcategory world (`computableSys0`, wrapping `LojitaKernel.ComputableRefute`):
    - **Statements (`ComputableGoal.{0}`, built via `mkDiscreteGoal`)**: pair source/target colored polycategories `S, T`,
      a `ComputableFun` admissibility structure, and behavioral laws `Laws : BundledColorFunctor S T → Prop`.
    - **Forward synthesis (`computableSys0.Prove g`)**: construct an explicit `BundledColorFunctor` (e.g. via `discreteFunctor`),
      witness `IsComputableFunctor F` (`Primrec` / `Computable` / `Partrec` from `Mathlib.Computability.*`), and prove `g.Laws F`.
    - **Computable refutation (`computableSys0.Refute g`, via `refute_of_refuteComputable`)**:
      Assume arbitrary `F`, `IsComputableFunctor F`, and `g.Laws F` to derive `False` — using Halting / Rice's theorem
      (`refute_haltingGoal`, `refute_riceGoal`) on first-order encodable domains, or the finite-prefix modulus of continuity
      on higher-order stream domains `(Nat → Bool) → β` (extract `⟨M, hMod⟩ ← hCont zero`, perturb at index `M` via
      `spike n := if n = M then true else false`, deduce `F spike = F zero`, and contradict `hLaws`; see `refute_all_false`). -/
def computableSys0 : MathSystem.{2, 1} :=
  computableSys.{0}

/-- Construct a `computableSys.Refute g` proof directly from `LojitaKernel.ComputableRefute.RefuteComputable`. -/
theorem refute_of_refuteComputable.{u} (g : ComputableGoal.{u})
    (h : @RefuteComputable.{u} g.c₁ g.c₂ g.S g.T g.inst g.Laws) :
    computableSys.Refute g :=
  fun ⟨F, hComp, hLaws⟩ => h F hComp hLaws

/-- Extract `RefuteComputable` back from `computableSys.Refute g`. -/
theorem refuteComputable_of_refute.{u} (g : ComputableGoal.{u})
    (h : computableSys.Refute g) :
    @RefuteComputable.{u} g.c₁ g.c₂ g.S g.T g.inst g.Laws :=
  fun F hComp hLaws => h ⟨F, hComp, hLaws⟩

/-- Exact equivalence between `computableSys.Refute` and `LojitaKernel.ComputableRefute.RefuteComputable`. -/
theorem refute_iff_refuteComputable.{u} (g : ComputableGoal.{u}) :
    computableSys.Refute g ↔ @RefuteComputable.{u} g.c₁ g.c₂ g.S g.T g.inst g.Laws :=
  ⟨refuteComputable_of_refute g, refute_of_refuteComputable g⟩

/- ## 2. Discrete Polycategory Builders & Positive Computable Example -/

/-- Build a `ComputableGoal.{0}` over discrete 1-layer `ofType` polycategories on `α` and `β`. -/
def mkDiscreteGoal (α β : Type 0) [inst : ComputableFun α β]
    (Laws : BundledColorFunctor
      (ColoredPolycategory.ofType α PEmpty PEmpty.elim)
      (ColoredPolycategory.ofType β PEmpty PEmpty.elim) → Prop) :
    ComputableGoal.{0} where
  c₁   := ColorTree.mono α _root_.id
  c₂   := ColorTree.mono β _root_.id
  S    := ColoredPolycategory.ofType α PEmpty PEmpty.elim
  T    := ColoredPolycategory.ofType β PEmpty PEmpty.elim
  inst := inst
  Laws := Laws

/-- Lift any plain function `f : α → β` into a tight `BundledColorFunctor` between discrete polycategories. -/
def discreteFunctor {α β : Type 0} (f : α → β) :
    BundledColorFunctor
      (ColoredPolycategory.ofType α PEmpty PEmpty.elim)
      (ColoredPolycategory.ofType β PEmpty PEmpty.elim) where
  colorMap := .color f (fun a => .point a (f a))
  functor  := .color (fun a => .point a (f a)) PEmpty.elim (fun e => PEmpty.elim e)

/-- Example positive computable task: synthesize a computable successor functor `Nat → Nat`. -/
def succGoal : ComputableGoal.{0} :=
  mkDiscreteGoal Nat Nat (fun F => ∀ n : Nat, F.colorMap.mapObj n = n + 1)

/-- Positive proof point inhabiting `succGoal` via Mathlib's `Primrec.succ.to_comp`. -/
def prove_succGoal : computableSys0.Prove succGoal :=
  ⟨discreteFunctor Nat.succ, Primrec.succ.to_comp, fun _ => rfl⟩

/- ## 3. Integrated Computable Refutation Goals (`halting`, `rice`, `all_false`) -/

/-- Halting decider specification on input `n` inside `computableSys0`. -/
def haltingGoal (n : Nat) : ComputableGoal.{0} :=
  mkDiscreteGoal Nat.Partrec.Code Bool
    (fun F => ∀ c, F.colorMap.mapObj c = true ↔ (Nat.Partrec.Code.eval c n).Dom)

/-- Refutation of `haltingGoal n` via `LojitaKernel.ComputableRefute.refute_halting`. -/
theorem refute_haltingGoal (n : Nat) : computableSys0.Refute (haltingGoal n) :=
  refute_of_refuteComputable (haltingGoal n) (refute_halting n)

/-- Rice's theorem semantic predicate decider specification for property `C` inside `computableSys0`. -/
def riceGoal (C : Set (Nat →. Nat)) : ComputableGoal.{0} :=
  mkDiscreteGoal Nat.Partrec.Code Bool
    (fun F => ∀ c, F.colorMap.mapObj c = true ↔ Nat.Partrec.Code.eval c ∈ C)

/-- Refutation of any non-trivial semantic property `riceGoal C` via `LojitaKernel.ComputableRefute.refute_rice`. -/
theorem refute_riceGoal (C : Set (Nat →. Nat)) {f g : Nat →. Nat}
    (hf : Nat.Partrec f) (hg : Nat.Partrec g) (hfC : f ∈ C) (hgC : g ∉ C) :
    computableSys0.Refute (riceGoal C) :=
  refute_of_refuteComputable (riceGoal C) (refute_rice C hf hg hfC hgC)

/-- Higher-order infinite-sequence universality goal (`∀ n, g n = false`) inside `computableSys0`. -/
def allFalseGoal : ComputableGoal.{0} :=
  mkDiscreteGoal (Nat → Bool) Bool
    (fun F => ∀ g, F.colorMap.mapObj g = true ↔ ∀ n : Nat, g n = false)

/-- Refutation of `allFalseGoal` by finite-prefix continuity modulus (`LojitaKernel.ComputableRefute.refute_all_false`). -/
theorem refute_allFalseGoal : computableSys0.Refute allFalseGoal :=
  refute_of_refuteComputable allFalseGoal refute_all_false

end LojitaSys.MathSystem.ComputableSys
