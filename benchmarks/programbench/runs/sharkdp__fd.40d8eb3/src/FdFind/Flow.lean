import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace FdFind.Flow
open LojitaCtx.Posix

abbrev M (S A : Type) := PosixMachine CoreCaps S A

def ret (x : A) : M Unit A := PosixMachine.ofFree (.pure x)
def liftF (f : FreeSys CoreCaps A) : M Unit A := PosixMachine.ofFree f

-- Keep the selected continuation in the loop state: composing a traversal
-- with a sort or a compiled pattern does not re-create it at every syscall.
def thenM (m : M S A) (k : A → M T B) : M (S ⊕ M T B) B :=
  ⟨.inl m.init, fun
    | .inl s => do
      match ← m.step s with
      | .inl s' => return .inl (.inl s')
      | .inr a => return .inl (.inr (k a))
    | .inr n => do
      match ← n.step n.init with
      | .inl t => return .inl (.inr { n with init := t })
      | .inr b => return .inr b⟩

def choice (m : M S A ⊕ M T A) : M (S ⊕ T) A :=
  match m with
  | .inl n => ⟨.inl n.init, fun s => do
      match ← n.step (match s with | .inl v => v | _ => n.init) with
      | .inl v => return .inl (.inl v)
      | .inr a => return .inr a⟩
  | .inr n => ⟨.inr n.init, fun s => do
      match ← n.step (match s with | .inr v => v | _ => n.init) with
      | .inl v => return .inl (.inr v)
      | .inr a => return .inr a⟩

def doneOr (s : A ⊕ M S A) : M (Unit ⊕ S) A :=
  choice (match s with | .inl a => .inl (ret a) | .inr n => .inr n)

def iterate (init : U) (body : U → M S (U ⊕ A)) : M (M S (U ⊕ A)) A :=
  ⟨body init, fun n => do
    match ← n.step n.init with
    | .inl s' => return .inl { n with init := s' }
    | .inr (.inl u) => return .inl (body u)
    | .inr (.inr a) => return .inr a⟩

end FdFind.Flow
