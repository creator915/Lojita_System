import Std.Data.HashMap.Basic
namespace Melody.Types

abbrev Source := Array Char

def peek (s : Source) (i : Nat) : Char := (s[i]?).getD (Char.ofNat 0)

def slice (s : Source) (i j : Nat) : String := String.ofList (s.extract i j).toList

def starts (s : Source) (i : Nat) (t : String) : Bool :=
  t.toList.zipIdx.all fun (c, k) => s[i+k]? == some c

def white (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t'

def span (s : Source) (p : Char → Bool) (i : Nat) : Nat := Id.run do
  let mut k := i
  for _ in [i:s.size] do
    if !(p (peek s k)) then break
    k := k + 1
  return k

def ws (s : Source) (i : Nat) : Nat := span s white i

def blockEnd (s : Source) (i : Nat) : Option Nat := Id.run do
  for j in [i:s.size] do
    if starts s j "*/" then return some (j+2)
  return none

def skip (s : Source) (i : Nat) : Nat := Id.run do
  let mut j := i
  for _ in [0:s.size+1-i] do
    j := ws s j
    if starts s j "/*" then
      match blockEnd s (j+2) with
      | some e => j := e
      | none => break
    else break
  return j

structure Fragment where
  regex : String := ""
  wrap : Bool := false
  error : Option String := none
  quantError : Option String := none
  deriving Inhabited, Repr

inductive AtomScan where
  | hit (f : Fragment) (next : Nat)
  | miss
  | incomplete
  | fault (pos : Nat) (expected : List String)
  deriving Inhabited, Repr

structure Options where
  input : Option String := none
  output : Option String := none
  test : Option String := none
  testFile : Option String := none
  repl : Bool := false
  noColor : Bool := false
  deriving Inhabited, Repr

structure Reply where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  deriving Inhabited, Repr

inductive Cmd where
  | run (opts : Options)
  | finish (msg : Reply)
  deriving Inhabited, Repr

end Melody.Types
