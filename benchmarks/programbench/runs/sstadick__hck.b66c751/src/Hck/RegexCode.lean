import Hck.RegexAst
namespace Hck.RegexCode

open Hck.RegexAst

inductive Inst where
  | accept
  | split (preferred fallback : Nat)
  | test (g : Guard) (next : Nat)
  | read (a : Atom) (next : Nat)
  deriving Inhabited

inductive Plan where
  | general
  | emptyMatch
  | run (a : Atom) (lo : Nat) (hi : Option Nat) (greedy : Bool)
  deriving Inhabited

structure Program where
  start : Nat
  code : Array Inst
  plan : Plan
  deriving Inhabited

def nodeBudget := 250000

def cost : Expr → Nat
  | .eps | .atom _ | .guard _ => 1
  | .cat a b | .alt a b => min (nodeBudget+1) (cost a + cost b + 1)
  | .rep a lo hi _ =>
    min (nodeBudget+1) ((cost a + 1) * (hi.getD (max 1 lo)) + 1)

abbrev Build := Nat × Array Inst

def push (code : Array Inst) (ins : Inst) : Build := (code.size,code.push ins)

def choice (greedy : Bool) (yes no : Nat) : Inst :=
  if greedy then .split yes no else .split no yes

def copies (step : Build → Build) : Nat → Build → Build
  | 0, b => b
  | n+1, b => copies step n (step b)

-- Build backwards from the given continuation. Jump addresses stay fixed as
-- instructions are appended; only the back edge of an unbounded loop is patched.
def assemble : Expr → Nat → Array Inst → Build
  | .eps, k, code => (k, code)
  | .atom a, k, code => push code (.read a k)
  | .guard g, k, code => push code (.test g k)
  | .cat a b, k, code =>
    let (j,c) := assemble b k code
    assemble a j c
  | .alt a b, k, code =>
    let (j,c) := assemble b k code
    let (i,c) := assemble a k c
    push c (.split i j)
  | .rep a lo hi greedy, k, code =>
    let emit := fun (s : Build) => assemble a s.1 s.2
    match hi with
    | some bound =>
      let opts := copies (fun s =>
        let (i,c) := emit s
        push c (choice greedy i k)) (bound-lo) (k,code)
      copies emit lo opts
    | none =>
      -- Use an entry split and a separate loop split for star. In particular,
      -- if the preferred body alternative is empty, its exit beats a later
      -- consuming alternative at the same input offset.
      let loopPC := code.size
      let (body,c) := emit (loopPC,code.push .accept)
      let c := c.setIfInBounds loopPC (choice greedy body k)
      if lo == 0 then push c (choice greedy body k)
      else copies emit (lo-1) (body,c)

def planFor : Expr → Plan
  | .eps => .emptyMatch
  | .atom a => .run a 1 (some 1) true
  | .rep (.atom a) lo hi greedy => .run a lo hi greedy
  | _ => .general

def compileExpr (e : Expr) : Except String Program :=
  if cost e > nodeBudget then .error "Compiled regex exceeds size limit of 10485760 bytes."
  else
    let (start,code) := assemble e 0 #[.accept]
    .ok ⟨start,code,planFor e⟩

end Hck.RegexCode
