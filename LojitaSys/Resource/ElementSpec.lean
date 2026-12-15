import LojitaSys.Cache.Spec

namespace LojitaSys.Resource.ElementSpec
open LojitaSys.Cache.Spec

/-
# Zero-Magic-Number Physical Quota & Nix Eviction Primitives (`LojitaSys.Resource.ElementSpec`)

Contains ONLY irreducible leaf values lifted into `Ownership.Base.OwnBase` (`BudgetLift.lean`)
and `LojitaSys.Cache.RecipeCache` — zero orphan telemetry/blueprint/action structs, zero magic numbers:
- `BudgetVec`: 4 physical OS cgroup quantities (`memBytes`, `cpuUsPer100ms`, `pids`, `diskBytes`);
- `EvictCandidate` / `EvictStrategy`: dependent-typed leaf eviction preserving `CaStore.Closed`.
-/

/-- Additive physical compute quota vector (all fields `Nat`, zero hardcoded defaults). -/
structure BudgetVec where
  memBytes      : Nat := 0
  cpuUsPer100ms : Nat := 0
  pids          : Nat := 0
  diskBytes     : Nat := 0
  deriving Repr, DecidableEq, Inhabited

def BudgetVec.zero : BudgetVec := {}

def BudgetVec.add (a b : BudgetVec) : BudgetVec where
  memBytes      := a.memBytes + b.memBytes
  cpuUsPer100ms := a.cpuUsPer100ms + b.cpuUsPer100ms
  pids          := a.pids + b.pids
  diskBytes     := a.diskBytes + b.diskBytes

def BudgetVec.le (a b : BudgetVec) : Prop :=
  a.memBytes ≤ b.memBytes ∧
  a.cpuUsPer100ms ≤ b.cpuUsPer100ms ∧
  a.pids ≤ b.pids ∧
  a.diskBytes ≤ b.diskBytes

def BudgetVec.leB (a b : BudgetVec) : Bool :=
  decide (a.memBytes ≤ b.memBytes) &&
  decide (a.cpuUsPer100ms ≤ b.cpuUsPer100ms) &&
  decide (a.pids ≤ b.pids) &&
  decide (a.diskBytes ≤ b.diskBytes)

/-- Checked linear split: carves `want` out of `parent`, returning `(want, remainder)`
    iff `want ≤ parent` componentwise. Never over-allocates. -/
def BudgetVec.admitSplit (parent want : BudgetVec) : Option (BudgetVec × BudgetVec) :=
  if want.leB parent then
    some (want, {
      memBytes      := parent.memBytes - want.memBytes
      cpuUsPer100ms := parent.cpuUsPer100ms - want.cpuUsPer100ms
      pids          := parent.pids - want.pids
      diskBytes     := parent.diskBytes - want.diskBytes
    })
  else
    none

def BudgetVec.sum : List BudgetVec → BudgetVec
  | []      => BudgetVec.zero
  | b :: bs => b.add (BudgetVec.sum bs)

/-- Checked linear partition of `parent` across an arbitrary list of child demands. -/
def BudgetVec.admitAllocList (parent : BudgetVec) :
    List BudgetVec → Option (List BudgetVec × BudgetVec)
  | [] => some ([], parent)
  | w :: ws =>
    match parent.admitSplit w with
    | none => none
    | some (alloc, rem) =>
      match rem.admitAllocList ws with
      | none => none
      | some (restAllocs, finalRem) => some (alloc :: restAllocs, finalRem)

/-- Eviction candidate carrying its Nix closure safety proof (`hasReferrer = false ∧ ¬pinned`). -/
abbrev EvictCandidate {α : Type} (s : CaStore α) : Type :=
  { k : ContentKey //
    s.hasReferrer k = false ∧
    (match s.get? k with | some e => e.pinned = false | none => False) }

/-- Externally supplied (human or AI) cache eviction strategy function.
    The dependent return type statically guarantees `CaStore.Closed` for ANY policy logic. -/
abbrev EvictStrategy (α : Type) : Type :=
  (s : CaStore α) → Option (EvictCandidate s)

def applyEvictStrategy {α : Type} (strat : EvictStrategy α) (s : CaStore α) :
    Option (ContentKey × CaStore α) :=
  match strat s with
  | none => none
  | some ⟨k, _⟩ => some (k, { s with entries := eraseKey k s.entries })

end LojitaSys.Resource.ElementSpec
