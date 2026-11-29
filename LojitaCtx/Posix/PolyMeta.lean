import LojitaCtx.Posix.PolyHandleLaws

namespace LojitaCtx.Posix

/-! ### Whole-Program Class-Scoped Meta-Theorems (`PolyPrefix.InClasses`) -/

/-- Predicate asserting that every operation in a `PolyPrefix` belongs to `Γ`. -/
def PolyPrefix.InClasses {Δ : List Cap} {A : Type} (Γ : List OpClass) : PolyPrefix Δ A → Prop
  | .done _ | .suspended => True
  | .ask (cls := c) _ _ next => c ∈ Γ ∧ ∀ r, InClasses Γ (next r)

/-- Unified 7-Class Capsicum Frame Theorem:
    Any single `PolyOp` whose capability is not `.fsPathCap` preserves `namespaceAt` and
    `ReadOnlyRegularFds` regardless of which of the 7 operation classes it belongs to. -/
theorem poly_capsicum_step_frame {cls : OpClass} (m : Machine) (safe : ReadOnlyRegularFds m)
    (sl : StepSlice) (op : PolyOp cls) (noFs : op.cap ≠ .fsPathCap) :
    let next := (stepOp m sl op).2
    namespaceAt next.kernel.vfs = namespaceAt m.kernel.vfs ∧ ReadOnlyRegularFds next :=
  step_frame m safe sl op.toSys noFs

/-- Non-Mutating Classes Unconditional Namespace Theorem:
    Any multi-step program built out of `[.getAttr, .observe, .release, .await]` unconditionally
    preserves the VFS namespace across arbitrarily long schedules — even when `.fsPathCap ∈ Δ`
    and even when writable regular-file descriptors are held! -/
theorem nonMutatingClasses_preserve_namespace {Δ : List Cap} {A : Type}
    (schedule : List StepSlice) (p : PolyPrefix Δ A) (m : Machine)
    (hp : p.InClasses [.getAttr, .observe, .release, .await]) :
    namespaceAt (runPolyPrefix p m schedule).2.kernel.vfs = namespaceAt m.kernel.vfs := by
  induction schedule generalizing p m with
  | nil => cases p <;> rfl
  | cons sl rest ih =>
    cases p with
    | done _ | suspended => rfl
    | @ask cls op _ next =>
      obtain ⟨hmem, hnext⟩ := hp
      have stepEq : namespaceAt (stepOp m sl op).2.kernel.vfs = namespaceAt m.kernel.vfs := by
        cases cls with
        | getAttr => exact getAttr_preserves_namespace m sl op
        | observe => exact observe_preserves_namespace m sl op
        | release => exact release_preserves_namespace m sl op
        | await => exact await_preserves_namespace m sl op
        | acquire | mutate | setAttr => simp at hmem
      exact (ih (next (stepOp m sl op).1) (stepOp m sl op).2 (hnext _)).trans stepEq

/-- Handle-Preserving Classes Invariance Theorem:
    Any multi-step program built out of `[.getAttr, .setAttr, .observe, .await]` preserves all
    descriptor-to-OFD bindings (`Holds`) bijectively across arbitrarily long schedules! -/
theorem handleStableClasses_preserve_holds {Δ : List Cap} {A : Type}
    (schedule : List StepSlice) (p : PolyPrefix Δ A) (m : Machine)
    (hp : p.InClasses [.getAttr, .setAttr, .observe, .await]) (fd oid : Nat) :
    Holds (runPolyPrefix p m schedule).2 fd oid ↔ Holds m fd oid := by
  induction schedule generalizing p m with
  | nil => cases p <;> exact Iff.rfl
  | cons sl rest ih =>
    cases p with
    | done _ | suspended => exact Iff.rfl
    | @ask cls op _ next =>
      obtain ⟨hmem, hnext⟩ := hp
      have stepIff : Holds (stepOp m sl op).2 fd oid ↔ Holds m fd oid := by
        cases cls with
        | getAttr => exact getAttr_preserves_holds m sl op fd oid
        | setAttr => exact setAttr_preserves_holds m sl op fd oid
        | observe => exact observe_preserves_holds m sl op fd oid
        | await => exact await_preserves_holds m sl op fd oid
        | acquire | release | mutate => simp at hmem
      exact (ih (next (stepOp m sl op).1) (stepOp m sl op).2 (hnext _)).trans stepIff

/-- Pure Query Sub-Language Theorem:
    Any multi-step program built exclusively out of `.getAttr` projections leaves an accounted
    machine state (`m.account = m`) bit-for-bit invariant across any schedule. -/
theorem onlyGetAttr_preserves_accounted_machine {Δ : List Cap} {A : Type}
    (schedule : List StepSlice) (p : PolyPrefix Δ A) (m : Machine)
    (hacc : m.account = m) (hp : p.InClasses [.getAttr]) :
    (runPolyPrefix p m schedule).2 = m := by
  induction schedule generalizing p m with
  | nil => cases p <;> rfl
  | cons sl rest ih =>
    cases p with
    | done _ | suspended => rfl
    | @ask cls op _ next =>
      obtain ⟨hmem, hnext⟩ := hp
      cases cls with
      | getAttr =>
        have hstep := getAttr_accounted_state m hacc sl op
        simp only [runPolyPrefix]
        rw [hstep]
        exact ih (next (stepOp m sl op).1) m hacc (hnext _)
      | _ => simp at hmem

/-- Control-Plane Determinism Theorem:
    Any multi-step program built exclusively out of `[.getAttr, .setAttr]` produces the exact
    same outcome and state on any two schedules of equal length (`s₁.length = s₂.length`),
    proving complete immunity to `EINTR` and partial byte counts. -/
theorem controlPlane_slice_independent {Δ : List Cap} {A : Type}
    (s₁ s₂ : List StepSlice) (hlen : s₁.length = s₂.length)
    (p : PolyPrefix Δ A) (m : Machine) (hp : p.InClasses [.getAttr, .setAttr]) :
    runPolyPrefix p m s₁ = runPolyPrefix p m s₂ := by
  induction s₁ generalizing s₂ p m with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons _ _ => cases hlen
  | cons a₁ r₁ ih =>
    cases s₂ with
    | nil => cases hlen
    | cons a₂ r₂ =>
      cases p with
      | done _ | suspended => rfl
      | @ask cls op _ next =>
        obtain ⟨hmem, hnext⟩ := hp
        have eqStep : stepOp m a₁ op = stepOp m a₂ op := by
          cases cls with
          | getAttr => exact getAttr_slice_independent m a₁ a₂ op
          | setAttr => exact setAttr_slice_independent m a₁ a₂ op
          | _ => simp at hmem
        simp only [runPolyPrefix, eqStep]
        exact ih r₂ (Nat.succ.inj hlen) (next (stepOp m a₂ op).1) (stepOp m a₂ op).2 (hnext _)

end LojitaCtx.Posix
