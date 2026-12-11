import Ag.RegexBase
namespace Ag.RegexMachine
open Ag.RegexBase

inductive Inst where
  | accept
  | consume (f : Flags) (s : CSet) (k : Nat)
  | guard (f : Flags) (a : Anchor) (k : Nat)
  | fork (left right : Nat)
  | save (slot k : Nat)
  deriving Inhabited

abbrev Code := Array Inst
abbrev Fragment := Nat × Code

def emit (c : Code) (op : Inst) : Fragment := (c.size, c.push op)

def split (greedy : Bool) (body exitPc : Nat) : Inst :=
  if greedy then .fork body exitPc else .fork exitPc body

def repeatFn {α : Type} (step : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => repeatFn step n (step x)

-- Keep code generation bounded even for nested counted repetitions of empty groups.
def buildLimit := 160000
def work : Rx → Nat
  | .cat l r | .alt l r => min (buildLimit+1) (1 + work l + work r)
  | .capture _ r => min (buildLimit+1) (2 + work r)
  | .rep lo hi _ r => min (buildLimit+1) (2 + (hi.getD (max 1 lo)) * (1 + work r))
  | _ => 1

-- Lower right-to-left; all exits from a fragment point to its supplied continuation.
def lower : Rx → Nat → Code → Fragment
  | .eps, k, c => (k,c)
  | .charSet f s, k, c => emit c (.consume f s k)
  | .guard f a, k, c => emit c (.guard f a k)
  | .cat l r, k, c =>
      let (j, c) := lower r k c
      lower l j c
  | .alt l r, k, c =>
      let (a, c) := lower l k c
      let (b, c) := lower r k c
      emit c (.fork a b)
  | .capture i r, k, c =>
      let (b, c) := emit c (.save (2*i+1) k)
      let (a, c) := lower r b c
      emit c (.save (2*i) a)
  | .rep lo hi g r, k, c =>
      let mandatory := fun (p : Fragment) => lower r p.1 p.2
      match hi with
      | some n =>
          let optional := fun (p : Fragment) =>
            let (a,c) := lower r p.1 p.2
            emit c (split g a k)
          repeatFn mandatory lo (repeatFn optional (n-lo) (k,c))
      | none =>
          let j := c.size
          let (a,c) := lower r j (c.push .accept)
          let c := c.setIfInBounds j (split g a k)
          -- Separate the initial choice from the loop choice: on a nullable body
          -- an empty first iteration can still record participating captures.
          if lo == 0 then emit c (split g a k)
          else repeatFn mandatory (lo-1) (a,c)

structure Machine where
  code : Code
  start : Nat
  names : Array String

def build? (p : Parsed) : Option Machine :=
  if work p.tree > buildLimit then none else
    let (entry,code) := lower p.tree 0 #[.accept]
    some ⟨code,entry,p.names⟩

abbrev Saves := Array (Option Nat)
structure Thread where
  pc : Nat
  saves : Saves

structure Wave where
  todoNext : List Thread
  best : Option Saves
  visited : Array Nat

-- A depth-first epsilon closure, in branch priority order. Once a PC has
-- been seen at this position, later visits have exactly the same possible
-- futures and cannot beat the first visit. Each new PC pushes at most two
-- epsilon successors, hence the bound on pops supplied by 'search'.
def walk (code : Code) (prev ch : Option Char) (pos : Nat) (prior : Option Saves) :
    Nat → List Thread → List Thread → Array Nat → Wave
  | 0, _, acc, seen | _, [], acc, seen => ⟨acc.reverse,prior,seen⟩
  | fuel+1, t :: rest, acc, seen =>
    if seen[t.pc]? == some (pos+1) then walk code prev ch pos prior fuel rest acc seen else
    let seen := seen.setIfInBounds t.pc (pos+1)
    match code[t.pc]? with
    | none => walk code prev ch pos prior fuel rest acc seen
    | some .accept => ⟨acc.reverse,some t.saves,seen⟩
    | some (.save slot k) =>
        walk code prev ch pos prior fuel
          (⟨k,t.saves.setIfInBounds slot (some pos)⟩ :: rest) acc seen
    | some (.fork a b) =>
        walk code prev ch pos prior fuel (⟨a,t.saves⟩ :: ⟨b,t.saves⟩ :: rest) acc seen
    | some (.guard f a k) =>
        let rest := if a.test f prev ch then ⟨k,t.saves⟩ :: rest else rest
        walk code prev ch pos prior fuel rest acc seen
    | some (.consume f s k) =>
        let acc := if ch.any (fun c => s.test f c.toNat) then ⟨k,t.saves⟩ :: acc else acc
        walk code prev ch pos prior fuel rest acc seen

-- An accept becomes a fallback while earlier/higher-priority consuming
-- threads continue. New unanchored starts rank below all existing threads.
def search (m : Machine) (emptySaves : Saves) (input : Array Char) :
    Nat → Nat → List Thread → Option Saves → Array Nat → Option Saves
  | 0, _, _, best, _ => best
  | fuel+1, pos, threads, best, seen =>
      let ts := if best.isSome then threads else threads ++ [⟨m.start,emptySaves⟩]
      let prev := if pos == 0 then none else input[pos-1]?
      let w := walk m.code prev input[pos]? pos best (ts.length + 2*m.code.size + 1) ts [] seen
      if w.todoNext.isEmpty && w.best.isSome then w.best else
        search m emptySaves input fuel (pos+1) w.todoNext w.best w.visited

def run (m : Machine) (s : String) : Option (Array (Option String)) := do
  let input := s.toList.toArray
  let saves ← search m (Array.replicate (2*m.names.size) none) input (input.size+1) 0 [] none
    (Array.replicate m.code.size 0)
  return (Array.range m.names.size).map fun i => do
    let a ← saves[2*i]?.join
    let b ← saves[2*i+1]?.join
    return String.ofList (input.extract a b).toList

end Ag.RegexMachine
