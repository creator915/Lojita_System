import Rnr.RxBase
namespace Rnr.RxMachine

open Rnr.RxBase

-- Thompson instructions with ordered branches. The high-priority arm is
-- visited first. Two threads at the same pc and input offset have the same
-- possible suffixes, so only the first one's capture registers survive.
inductive Inst where
  | accept
  | eat (p : Pred) (next : Nat)
  | look (k : Look) (f : Flags) (next : Nat)
  | save (reg next : Nat)
  | split (first second : Nat)
  deriving Inhabited

abbrev Code := Array Inst
abbrev Emit := StateM Code

def emit (x : Inst) : Emit Nat := do
  let a ← get
  set (a.push x)
  return a.size

def branch (first : Bool) (body exitPC : Nat) : Inst :=
  if first then .split body exitPC else .split exitPC body

def sizeError := "Compiled regex exceeds size limit of 10485760 bytes."

def emptyOnly : Expr → Bool
  | .empty | .look _ _ => true
  | .cap _ x => emptyOnly x
  | .rep x _ hi _ => hi == some 0 || emptyOnly x
  | .seq a b | .alt a b => emptyOnly a && emptyOnly b
  | _ => false

def flatRep (x : Expr) (lo : Nat) (hi : Option Nat) : Nat × Option Nat :=
  if emptyOnly x then (min 1 lo, some (min 1 (hi.getD 1))) else (lo,hi)

def sizeBound : Expr → Nat
  | .empty => 0
  | .atom _ w => w
  | .look _ _ => 4
  | .cap _ x => 8 + sizeBound x
  | .seq a b => sizeBound a + sizeBound b
  | .alt a b => 8 + sizeBound a + sizeBound b
  | .rep x lo hi _ =>
    let (lo,hi) := flatRep x lo hi
    let cost := sizeBound x
    match hi with
    | some n => min 10485760 (n*cost + 8*(n-lo))
    | none => min 10485760 ((max 1 lo)*cost + if lo == 0 then 16 else 8)

def lower : Expr → Nat → Emit Nat
  | .empty, k => pure k
  | .atom p _, k => emit (.eat p k)
  | .look s f, k => emit (.look s f k)
  | .seq a b, k => do
    let next ← lower b k
    lower a next
  | .alt a b, k => do
    let l ← lower a k
    let r ← lower b k
    emit (.split l r)
  | .cap n v, k => do
    let endPC ← emit (.save (2*n+1) k)
    let body ← lower v endPC
    emit (.save (2*n) body)
  | .rep v low high greedy, k => do
    let (lo,hi) := flatRep v low high
    let mut curr := k
    let mut needed := lo
    match hi with
    | none =>
      let fork ← emit .accept
      let body ← lower v fork
      modify (fun a => a.set! fork (branch greedy body k))
      if lo == 0 then curr ← emit (branch greedy body k)
      else
        needed := lo - 1
        curr := body
    | some n =>
      for _ in [:n-lo] do
        let body ← lower v curr
        curr ← emit (branch greedy body k)
    for _ in [:needed] do curr ← lower v curr
    return curr

structure Machine where
  ops : Code
  root : Nat
  groups : Nat
  names : List (String × Nat)

def build (pat : Pattern) : Except String Machine := do
  if sizeBound pat.body + 16 > 1310720 then throw sizeError
  let (root, ops) := (lower pat.body 0).run #[.accept]
  return ⟨ops, root, pat.groups, pat.names⟩

def checkLook (s : Input) (i : Nat) (kind : Look) (f : Flags) : Bool :=
  let prev := if i == 0 then none else s[i-1]?
  let next := s[i]?
  match kind with
  | .start => i == 0
  | .stop => i == s.size
  | .lineStart => i == 0 || prev == some '\n' || (f.crlf && prev == some '\r' && next != some '\n')
  | .lineStop => i == s.size || next == some '\r' && f.crlf ||
      (next == some '\n' && (!f.crlf || prev != some '\r'))
  | _ =>
    let a := prev.any (word f.unicode)
    let b := next.any (word f.unicode)
    match kind with
    | .boundary => a != b
    | .nonboundary => a == b
    | .wordStart => !a && b
    | .wordEnd => a && !b
    | .startHalf => !a
    | .endHalf => !b
    | _ => false

abbrev Tags := Array Nat
abbrev Thread := Nat × Tags

structure Hit where
  lo : Nat
  hi : Nat
  tags : Tags
  deriving Inhabited

-- Epsilon closure at one scalar offset. An accept instruction discards all
-- lower-priority alternatives, but higher-priority consuming threads that
-- already went to 'next' may still improve the match.
def closeStep (m : Machine) (s : Input) (i : Nat) :
    Nat → List Thread → Array Nat → List Thread → Option Tags × List Thread × Array Nat
  | 0, _, seen, next => (none, next.reverse, seen)
  | _+1, [], seen, next => (none, next.reverse, seen)
  | fuel+1, (pc,t) :: todo, seen, next =>
    if seen[pc]?.getD (i+1) == i+1 then closeStep m s i fuel todo seen next
    else
      let seen := seen.set! pc (i+1)
      match m.ops[pc]! with
      | .accept => (some t, next.reverse, seen)
      | .eat p k =>
        let next := if s[i]?.any p then (k,t) :: next else next
        closeStep m s i fuel todo seen next
      | .look k f dest =>
        let todo := if checkLook s i k f then (dest,t) :: todo else todo
        closeStep m s i fuel todo seen next
      | .save k dest =>
        closeStep m s i fuel ((dest,t.set! k i) :: todo) seen next
      | .split l r => closeStep m s i fuel ((l,t) :: (r,t) :: todo) seen next

-- Inject one new starting thread at the *end* of the current frontier
-- while no earlier match has won. This searches all starts in one pass.
def searchAux (m : Machine) (s : Input) (regs : Tags) :
    Nat → Nat → List Thread → Array Nat → Option Hit → Option Hit
  | 0, _, _, _, best => best
  | fuel+1, i, active, marks, best =>
    let todo := if best.isNone then active ++ [(m.root, regs.set! 0 i)] else active
    let (tags, next, marks) := closeStep m s i (todo.length + 2*m.ops.size+1) todo marks []
    let best := match tags with
      | some t => some ⟨t[0]!,i,t⟩
      | none => best
    if next.isEmpty && best.isSome then best else searchAux m s regs fuel (i+1) next marks best

def search (m : Machine) (s : Input) (start : Nat) : Option Hit :=
  let regs := Array.replicate (2*m.groups+2) (s.size+1)
  searchAux m s regs (s.size - start + 1) start [] (Array.replicate m.ops.size 0) none

end Rnr.RxMachine
