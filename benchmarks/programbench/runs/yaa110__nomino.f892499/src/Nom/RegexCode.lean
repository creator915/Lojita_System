import Nom.RegexChar
namespace Nom.RegexCode
open Nom.RegexChar

-- A fork always visits its first target before the second. PCs are resolved at
-- compile time, including the backwards edge of an unbounded repetition.
inductive Inst where
  | accept
  | readChar (v : CSet) (k : Nat)
  | fork (first second : Nat)
  | check (p : Check) (f : Flags) (k : Nat)
  | enter (reg k : Nat)
  | leave (reg k : Nat)
  deriving Inhabited

structure Program where
  code : Array Inst
  entry : Nat
  names : Array (Option String)
  deriving Inhabited

abbrev Emit (α : Type) := StateT (Array Inst) (Except String) α

def replaceAt (a : Array α) (i : Nat) (v : α) : Array α :=
  if h : i < a.size then a.set i v h else a

def sizeError := "Compiled regex exceeds size limit of 10485760 bytes."
def limit := 250000

def alloc (i : Inst) : Emit Nat := do
  let code ← get
  if code.size ≥ limit then throw sizeError
  else
    set (code.push i)
    return code.size

def forkDir (greedy : Bool) (takeIt leaveIt : Nat) : Inst :=
  if greedy then .fork takeIt leaveIt else .fork leaveIt takeIt

def copies (child : Nat → Emit Nat) : Nat → Nat → Emit Nat
  | 0, k => pure k
  | n+1, k => do
    let start ← child k
    if start == k then return k
    else copies child n start

def optionals (child : Nat → Emit Nat) (greedy : Bool) (exitPC : Nat) : Nat → Nat → Emit Nat
  | 0, k => pure k
  | n+1, k => do
    let start ← child k
    if start == k then return k
    else
      let j ← alloc (forkDir greedy start exitPC)
      optionals child greedy exitPC n j

def repetitions (child : Nat → Emit Nat) (lo : Nat) (hi : Option Nat)
    (greedy : Bool) (k : Nat) : Emit Nat := do
  if hi.getD lo > limit then throw sizeError
  match hi with
  | some m =>
    let rest ← optionals child greedy k (m-lo) k
    copies child lo rest
  | none =>
    let post ← alloc .accept
    let body ← child post
    if body == post then return k
    modify fun code => replaceAt code post (forkDir greedy body k)
    if lo == 0 then
      -- Separate entry and loop decisions: even a nullable greedy body gets
      -- its first chance to contribute captures before taking the empty exit.
      alloc (forkDir greedy body k)
    else copies child (lo-1) body

def lower : Rx → Nat → Emit Nat
  | .eps, k => pure k
  | .charSet s, k => alloc (.readChar s k)
  | .look p f, k => alloc (.check p f k)
  | .cat a b, k => do
    let j ← lower b k
    lower a j
  | .alt a b, k => do
    let i ← lower a k
    let j ← lower b k
    alloc (.fork i j)
  | .cap idx a, k => do
    let j ← alloc (.leave idx k)
    let i ← lower a j
    alloc (.enter idx i)
  | .rep lo hi g a, k => repetitions (lower a) lo hi g k

def build (r : Rx) (names : Array (Option String)) : Except String Program := do
  let (entry, code) ← (lower (.cap 0 r) 0).run #[.accept]
  return ⟨code,entry,names⟩

end Nom.RegexCode
