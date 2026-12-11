import Std
namespace Xq.Scan

abbrev Chars := Array Char

def atC (a : Chars) (i : Nat) : Char := a[i]?.getD '\x00'

def slice (a : Chars) (i j : Nat) : String := String.ofList (a.extract i j).toList

def spanLoop (a : Chars) (p : Char → Bool) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i =>
    if p (atC a i) then spanLoop a p n (i+1) else i

def span (a : Chars) (i : Nat) (p : Char → Bool) := spanLoop a p (a.size-i) i

def white (c : Char) := c == ' ' || c == '\t' || c == '\n' || c == '\r'
def space (a : Chars) (i : Nat) := span a i white

def matchChars (a : Chars) : Nat → List Char → Bool
  | _, [] => true
  | i, c :: cs => a[i]? == some c && matchChars a (i+1) cs

def has (a : Chars) (i : Nat) (s : String) := matchChars a i s.toList

def findSeq (a : Chars) (s : String) (i : Nat) : Option Nat :=
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | n+1, k => if has a k s then some k else go n (k+1)
  go (a.size-i) i

def hexVal (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat-48)
  else if c >= 'a' && c <= 'f' then some (c.toNat-87)
  else if c >= 'A' && c <= 'F' then some (c.toNat-55) else none

def hexStr (n : Nat) : String :=
  let digs := "0123456789ABCDEF".toList.toArray
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | f+1, v, acc =>
      let cs := atC digs (v%16) :: acc
      if v < 16 then cs else go f (v/16) cs
  let cs := go 16 n []
  String.ofList (List.replicate (4-cs.length) '0' ++ cs)

end Xq.Scan
