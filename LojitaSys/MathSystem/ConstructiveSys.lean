import LojitaCtx.ColoredPolycategory
import LojitaCtx.Oracle.Base
import LojitaKernel.Kernel
import LojitaSys.MathSystem.Base
import LojitaSys.MathSystem.Proofs

namespace LojitaSys.MathSystem.ConstructiveSys
open LojitaCtx.ColoredPolycategory LojitaCtx.Oracle LojitaKernel.Kernel
open LojitaSys.MathSystem.Base LojitaSys.MathSystem.Proofs

/- ## 1. Standard Constructive Lean 4 `Task` Mathematical System -/

/-- Universe-polymorphic standard constructive Lean 4 `Task` mathematical system:
    statements are `LojitaKernel.Kernel.Task.{v}` specifications and proof points are
    admissible witnesses `Sol.{v} T = { x : T.Carrier // T.Adm x ∧ T.Spec x }`. -/
def constructiveSys.{v} : MathSystem.{v + 1, v} :=
  taskMathSystem.{v}

/-- Universe-0 constructive Lean 4 `Task` & `LojitaKernel` development sequent world (`constructiveSys0`):
    Organizes software development and theorem proving as a 2-layer `ColoredPolycategory` (`TaskTree`):
    outer base colors are `Task.{0}` specifications (`Carrier`, `Adm`, `Spec`) and vertical fibers are valid solutions
    `Points P := Sol P = { x : P.Carrier // P.Adm x ∧ P.Spec x }` (`Task.bot` has carrier `PEmpty`).

    - **Forward construction (`Prove P := Sol P`, via `proveTask` / `proveProp`) & vertical lifting (`LojitaKernel.Kernel.liftTask`)**:
      Inside a forward or lifting sequent (`Γ ⊢ [Q]`), treat premises and `spec/` as given so effort goes directly into
      constructing the computable functor/machine (`BundledColorFunctor`, `PosixMachine`, `Ownership.Prog`, or concrete function)
      together with its behavioral and frame laws (`LojitaCtx.Posix.PolyMeta.nonMutatingClasses_preserve_namespace` / `poly_capsicum_step_frame`).
    - **Negative refutation (`Refute P := Sol P → False`, via `refuteTask`)**:
      Conjoin arbitrary `x : P.Carrier`, `P.Adm x`, `P.Spec x`, and premises to derive `False` — e.g., via `VirtualCell`
      abstract-domain projections (`refute_by_virtual_countermodel`), `PolyArrowMap.edge_eq` non-commuting tight-square counterexamples,
      or finite counterexample instantiations. By `Kernel.soundness` (`evalChain` cut-elimination), `Prove P` and `Refute P` cannot coexist.
    - **Asset reuse (`Transport`)**: Adapt verified witnesses across evolved specs via `mapConstructiveSol` (`LojitaKernel.Kernel.transportPro`)
      or a Morita bimodule square `ProarrowSquareCommutes` + `evalChain`. -/
def constructiveSys0 : MathSystem.{1, 0} :=
  constructiveSys.{0}

/-- Construct a `Task.{v}` with trivial admissibility (`True`) and arbitrary specification `Spec`. -/
def specTask.{v} (Carrier : Type v) (Spec : Carrier → Prop) : Task.{v} where
  Carrier := Carrier
  Adm     := fun _ => True
  Spec    := Spec

/-- Embed any constructive proposition `P : Prop` as a `Task.{0}` statement. -/
def propTask (P : Prop) : Task.{0} where
  Carrier := PLift P
  Adm     := fun _ => True
  Spec    := fun _ => True

/-- Propositional sub-world obtained by pulling `constructiveSys0` back along `propTask`. -/
def propMathSystem : MathSystem.{0, 0} :=
  constructiveSys0.pullback propTask

/-- Construct a `constructiveSys.Prove T` point from a carrier element and its admissibility & spec proofs. -/
def proveTask.{v} {T : Task.{v}} (x : T.Carrier) (hAdm : T.Adm x) (hSpec : T.Spec x) :
    constructiveSys.Prove T :=
  ⟨x, hAdm, hSpec⟩

/-- Construct a `constructiveSys.Refute T` proof by showing no admissible carrier element satisfies `T.Spec`. -/
theorem refuteTask.{v} {T : Task.{v}} (h : ∀ x : T.Carrier, T.Adm x → T.Spec x → False) :
    constructiveSys.Refute T :=
  fun ⟨x, hAdm, hSpec⟩ => h x hAdm hSpec

/-- Prove a `propTask P` statement from a Lean proof `hp : P`. -/
def proveProp {P : Prop} (hp : P) : constructiveSys0.Prove (propTask P) :=
  ⟨⟨hp⟩, trivial, trivial⟩

/-- Refute a `propTask P` statement from `hnp : ¬P`. -/
theorem refuteProp {P : Prop} (hnp : ¬P) : constructiveSys0.Refute (propTask P) :=
  fun ⟨⟨hp⟩, _, _⟩ => hnp hp

/-- Transport a constructive witness across a spec-preserving carrier morphism via `LojitaKernel.Kernel.transportPro`. -/
def mapConstructiveSol.{v} {P Q : Task.{v}} (t : P.Carrier → Q.Carrier)
    (hAdm : ∀ x, P.Adm x → Q.Adm (t x))
    (hSpec : ∀ x, P.Adm x → P.Spec x → Q.Spec (t x))
    (w : constructiveSys.Prove P) : constructiveSys.Prove Q :=
  ⟨t w.1, hAdm w.1 w.2.1, hSpec w.1 w.2.1 w.2.2⟩

/- ## 2. Reference Constructive Tasks, Proof Points, and Refutations -/

/-- Example positive synthesis task: construct a doubling function `Nat → Nat` satisfying `f n = n + n`. -/
def doubleFnTask : Task.{0} :=
  specTask (Nat → Nat) (fun f => (∀ n : Nat, f n = n + n) ∧ f 3 = 6)

/-- Positive proof point inhabiting `doubleFnTask`. -/
def doubleFnWitness : constructiveSys0.Prove doubleFnTask :=
  proveTask (fun n => n * 2) trivial ⟨fun n => Nat.mul_two n, rfl⟩

/-- Example positive proposition task: commutativity of natural number addition. -/
def natAddCommTask : Task.{0} :=
  propTask (∀ a b : Nat, a + b = b + a)

/-- Positive proof point inhabiting `natAddCommTask`. -/
def natAddCommWitness : constructiveSys0.Prove natAddCommTask :=
  proveProp Nat.add_comm

/-- Example unsatisfiable arithmetic task: find `n : Nat` with `n < n`. -/
def strictSelfLtTask : Task.{0} :=
  specTask Nat (fun n => n < n)

/-- Refutation proof showing `strictSelfLtTask` has an empty witness fiber. -/
theorem strictSelfLtRefute : constructiveSys0.Refute strictSelfLtTask :=
  refuteTask (fun n _ hLt => Nat.lt_irrefl n hLt)

/-- Example impossible finite-cardinality synthesis task: construct an injective map `Bool → PUnit`. -/
def injectiveBoolToUnitTask : Task.{0} :=
  specTask (Bool → PUnit) (fun f => ∀ a b : Bool, f a = f b → a = b)

/-- Refutation proof showing no function `Bool → PUnit` is injective. -/
theorem injectiveBoolToUnitRefute : constructiveSys0.Refute injectiveBoolToUnitTask :=
  refuteTask fun f _ hInj => Bool.noConfusion (hInj true false rfl)

end LojitaSys.MathSystem.ConstructiveSys
