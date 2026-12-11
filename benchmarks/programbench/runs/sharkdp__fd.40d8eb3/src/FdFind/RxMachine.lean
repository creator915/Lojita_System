import FdFind.CharSets
namespace FdFind.RxMachine
open FdFind.CharSets

abbrev BoundaryTest := Option Char → Option Char → Bool

inductive Expr where
  | eps
  | eat (p : Pred)
  | guardPos (p : BoundaryTest)
  | seq (a b : Expr)
  | alt (a b : Expr)
  | rep (body : Expr) (lo : Nat) (hi : Option Nat)
  deriving Inhabited

def cat : Expr → Expr → Expr
  | .eps, b => b
  | a, .eps => a
  | a, b => .seq a b

def repeatOf (e : Expr) (lo : Nat) (hi : Option Nat) : Expr :=
  if hi == some 0 then .eps else if lo == 1 && hi == some 1 then e else
  match e with
  | .eps => .eps
  | .rep _ 0 none => e
  | _ => .rep e lo hi

-- Both parsers assemble concatenations right-to-left and keep alternatives separate.
structure Parts where
  atoms : List Expr := []
  branches : List Expr := []
  deriving Inhabited

def Parts.add (p : Parts) (e : Expr) := { p with atoms := e :: p.atoms }
def Parts.finishSeq (p : Parts) := p.atoms.foldl (fun b a => cat a b) .eps
def Parts.branch (p : Parts) : Parts := ⟨[], p.finishSeq :: p.branches⟩
def Parts.finish (p : Parts) : Expr := p.branches.foldl (fun b a => .alt a b) p.finishSeq

def textExpr (sensitive : Bool) (s : String) : Expr :=
  s.toList.foldr (fun c tail => cat (.eat (literal sensitive c)) tail) .eps

inductive Op where
  | accept
  | test (p : BoundaryTest) (dst : Nat)
  | consume (p : Pred) (dst : Nat)
  | fork (left right : Nat)
  deriving Inhabited

structure Machine where
  start : Nat
  code : Array Op

-- The continuation address and the append-only instruction array.
private abbrev Build := Nat × Array Op

private def iter (f : Build → Build) : Nat → Build → Build
  | 0, b => b
  | n+1, b => iter f n (f b)

private def optional (f : Build → Build) (b : Build) : Build :=
  let (i,code) := f b
  (code.size, code.push (.fork i b.1))

private def star (f : Build → Build) (b : Build) : Build :=
  let forkPc := b.2.size
  let (i,code) := f (forkPc,b.2.push .accept)
  (forkPc, code.setIfInBounds forkPc (.fork i b.1))

-- Thompson lowering. Assertions and forks never consume input; each consume advances
-- exactly one scalar. Greed and capture priority do not affect Boolean recognition.
private def emit : Expr → Build → Build
  | .eps => id
  | .eat p => fun (dst,code) => (code.size,code.push (.consume p dst))
  | .guardPos p => fun (dst,code) => (code.size,code.push (.test p dst))
  | .seq a b => fun k => emit a (emit b k)
  | .alt a b => fun (dst,code) =>
    let (i,code) := emit a (dst,code)
    let (j,code) := emit b (dst,code)
    (code.size,code.push (.fork i j))
  | .rep a lo hi => fun k =>
    let f := emit a
    let init := match hi with
      | none => star f k
      | some h => iter (optional f) (h-lo) k
    iter f lo init

private def weight : Expr → Nat
  | .eps | .eat _ | .guardPos _ => 1
  | .seq a b => weight a + weight b
  | .alt a b => weight a + weight b + 1
  | .rep a lo hi =>
    let w := weight a
    match hi with
    | none => w * (lo+1) + 1
    | some h => w * h + (h-lo)

def machine? (e : Expr) : Option Machine :=
  if weight e > 262144 then none else
  let (start,code) := emit e (0,#[.accept])
  some ⟨start,code⟩

-- Worklist epsilon closure at one input boundary. Each visited instruction adds
-- at most two work items, so the bound does not truncate any reachable path.
private def advance (code : Array Op) (before after : Option Char) (whole : Bool)
    (work : List Nat) : Bool × List Nat :=
  visit (work.length + 2*code.size + 1) work (Array.replicate code.size false) []
where
  visit : Nat → List Nat → Array Bool → List Nat → Bool × List Nat
    | 0, _, _, next => (false,next)
    | _+1, [], _, next => (false,next)
    | k+1, pc::more, seen, next =>
      if seen[pc]?.getD true then visit k more seen next else
      let marked := seen.setIfInBounds pc true
      match code[pc]? with
      | some .accept =>
        if !whole || after.isNone then (true,[]) else visit k more marked next
      | some (.fork a b) => visit k (a::b::more) marked next
      | some (.test p i) =>
        visit k (if p before after then i::more else more) marked next
      | some (.consume p i) =>
        visit k more marked (if after.any p then i::next else next)
      | none => visit k more marked next

def Machine.matches (m : Machine) (s : String) (whole : Bool) : Bool :=
  walk s.toList none [m.start]
where
  walk : List Char → Option Char → List Nat → Bool
    | [], prev, work => (advance m.code prev none whole work).1
    | c::cs, prev, work =>
      let (matched,next) := advance m.code prev (some c) whole work
      matched || (if whole && next.isEmpty then false else
        walk cs (some c) (if whole then next else m.start :: next))

end FdFind.RxMachine
