import Surgeon.RegexCode
namespace Surgeon.RegexVM
open Surgeon.RegexCode

-- (instruction, starting scalar offset), always in leftmost/branch priority.
private abbrev Thread (α : Type) := Nat × α

private structure Frontier (α : Type) where
  nextRev : List (Thread α)
  hit : Option α
  marks : Array Nat

-- Follow both arms of every split, preferred arm first. Marking each PC
-- once per input boundary cuts epsilon cycles and merges equivalent suffixes.
-- A success discards all remaining (lower priority) paths, not nextRev.
private def drain {α : Type} (code : Array Inst) (l r : Option Char) (ticket : Nat) :
    Nat → List (Thread α) → List (Thread α) → Array Nat → Frontier α
  | 0, _, out, marks => ⟨out, none, marks⟩
  | _+1, [], out, marks => ⟨out, none, marks⟩
  | n+1, (pc, start) :: more, out, marks =>
    if marks.getD pc ticket == ticket then drain code l r ticket n more out marks else
      let marks := marks.setIfInBounds pc ticket
      match code[pc]? with
      | some .accept => ⟨out, some start, marks⟩
      | some (.split a b) => drain code l r ticket n ((a, start) :: (b, start) :: more) out marks
      | some (.check t k) =>
        let work := if t l r then (k, start) :: more else more
        drain code l r ticket n work out marks
      | some (.eat p k) =>
        let out := if r.any p then (k, start) :: out else out
        drain code l r ticket n more out marks
      | _ => drain code l r ticket n more out marks

private def before (xs : Array Char) (i : Nat) : Option Char :=
  if i == 0 then none else xs[i-1]?

private def existsLoop (p : Program) (xs : Array Char) :
    Nat → Nat → List (Thread Unit) → Array Nat → Bool
  | 0, _, _, _ => false
  | n+1, i, roots, marks =>
    let r := xs[i]?
    let f := drain p.code (before xs i) r (i+1) (3*p.code.size+2) roots [] marks
    if f.hit.isSome then true else if r.isNone then false else
      let next := f.nextRev.foldl (fun acc th => th :: acc) [(p.entry, ())]
      existsLoop p xs n (i+1) next f.marks

def isMatch (p : Program) (s : String) : Bool :=
  let xs := s.toList.toArray
  existsLoop p xs (xs.size+1) 0 [(p.entry, ())] (Array.replicate p.code.size 0)

private abbrev History := List (Nat × Nat)

-- The prefix of whole matches to retain if this path wins. Histories share
-- immutable tails; we create at most one new span cell per scalar boundary.
private structure Candidate where
  start : Nat
  history : History

-- A single pass, including across greedy fallbacks. At i, first run paths
-- which have consumed at least one scalar. Their first success cuts all
-- lower-priority paths and offers a provisional nonempty match to restart
-- from. Higher-priority consuming transitions stay at the head next time.
-- Then run a *fresh* start at i, with the chosen prefix history. It either
-- consumes (with lower priority), or skips this scalar with that history.
-- On a fresh empty success, record it unless it abuts the provisional match,
-- discard remaining paths of this start, and still advance one scalar.
private def allLoop (p : Program) (xs : Array Char) :
    Nat → Nat → List (Thread Candidate) → History → Array Nat → History
  | 0, _, _, h, _ => h
  | n+1, i, roots, h, marks =>
    let l := before xs i
    let r := xs[i]?
    let t := 2*i+1
    -- At most 2*|code| incoming roots (one set from each prior drain),
    -- plus at most two pushes per previously unvisited PC in this drain.
    let active := drain p.code l r t (4*p.code.size+2) roots [] marks
    let allowEmpty := active.hit.isNone
    let h := match active.hit with
      | some path => (path.start, i) :: path.history
      | none => h
    -- Separate visited ticket: a fresh empty success and a carried nonempty
    -- success have different progress rules even when their PC is identical.
    let fresh := drain p.code l r (t+1) (2*p.code.size+2)
      [(p.entry, Candidate.mk i h)] active.nextRev active.marks
    let h := if allowEmpty && fresh.hit.isSome then (i, i) :: h else h
    if r.isNone then h else allLoop p xs n (i+1) fresh.nextRev.reverse h fresh.marks

def findAll (p : Program) (s : String) : List String :=
  let xs := s.toList.toArray
  let h := allLoop p xs (xs.size+1) 0 [] [] (Array.replicate p.code.size 0)
  h.foldl (fun out (a,b) => String.ofList (xs.extract a b).toList :: out) []

end Surgeon.RegexVM
