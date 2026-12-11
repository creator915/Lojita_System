import Ag.Types
namespace Ag.RecordJson

open Ag.Types

private def ws (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\r' || c == '\t'

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

private def quad (a b c d : Char) : Option Nat := do
  let a ← hexVal a
  let b ← hexVal b
  let c ← hexVal c
  let d ← hexVal d
  return ((a * 16 + b) * 16 + c) * 16 + d

private def stringTail : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '"' :: rest, acc => some (str acc.reverse, rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest, acc => do
    let h ← quad a b c d
    if 0xd800 ≤ h && h ≤ 0xdbff then
      match rest with
      | '\\' :: 'u' :: e :: f :: g :: i :: tail =>
        let l ← quad e f g i
        if l < 0xdc00 || 0xdfff < l then failure
        stringTail tail (Char.ofNat (0x10000 + (h - 0xd800)*1024 + (l - 0xdc00)) :: acc)
      | _ => none
    else if 0xdc00 ≤ h && h ≤ 0xdfff then none
    else stringTail rest (Char.ofNat h :: acc)
  | '\\' :: q :: rest, acc => do
    let c ← match q with
      | '"' => some '"' | '\\' => some '\\' | '/' => some '/'
      | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12)
      | 'n' => some '\n' | 'r' => some '\r' | 't' => some '\t'
      | _ => none
    stringTail rest (c :: acc)
  | c :: rest, acc =>
    if c.toNat < 0x20 || c == '\\' then none else stringTail rest (c :: acc)

private def isNumberChar (c : Char) : Bool :=
  c.isDigit || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E'

private def validExponent : List Char → Bool
  | [] => true
  | e :: tail =>
    if e != 'e' && e != 'E' then false else
    let ds := match tail with
      | ('+' :: t) | ('-' :: t) => t
      | t => t
    !ds.isEmpty && ds.all Char.isDigit

private def validFraction : List Char → Bool
  | '.' :: d :: rest => d.isDigit && validExponent (rest.dropWhile Char.isDigit)
  | rest => validExponent rest

private def validUnsigned : List Char → Bool
  | [] => false
  | '0' :: tail => validFraction tail
  | d :: tail => d.isDigit && validFraction (tail.dropWhile Char.isDigit)

private def number (cs : List Char) : Option V := do
  if !(validUnsigned (match cs with | '-' :: tail => tail | tail => tail)) then failure
  let s := str cs
  if let some i := s.toInt? then
    if i.natAbs < 2^64 then return .int (clampI64 i)
  let f ← parseFloat? s
  if !f.isFinite then failure
  return V.num f

mutual
  private def value : Nat → List Char → Option (V × List Char)
    | 0, _ => none
    | n+1, cs =>
      match cs.dropWhile ws with
      | '{' :: tail =>
        match tail.dropWhile ws with
        | '}' :: rest => some (.obj [], rest)
        | rest => members n rest []
      | '[' :: tail =>
        match tail.dropWhile ws with
        | ']' :: rest => some (.arr [], rest)
        | rest => elements n rest []
      | '"' :: rest => do
        let (s, r) ← stringTail rest []
        return (.str s, r)
      | 'n' :: 'u' :: 'l' :: 'l' :: rest => some (.null, rest)
      | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: rest => some (.bool false, rest)
      | 't' :: 'r' :: 'u' :: 'e' :: rest => some (.bool true, rest)
      | cs => do
        let v ← number (cs.takeWhile isNumberChar)
        return (v, cs.dropWhile isNumberChar)

  private def members : Nat → List Char → Fields → Option (V × List Char)
    | 0, _, _ => none
    | n+1, cs, acc => do
      let '"' :: tail := cs.dropWhile ws | none
      let (key, afterKey) ← stringTail tail []
      let ':' :: input := afterKey.dropWhile ws | none
      let (v, r) ← value n input
      let acc := setKey acc key v
      match r.dropWhile ws with
      | '}' :: rest => return (.obj acc, rest)
      | ',' :: rest => members n rest acc
      | _ => none

  private def elements : Nat → List Char → List V → Option (V × List Char)
    | 0, _, _ => none
    | n+1, cs, acc => do
      let (v, r) ← value n cs
      match r.dropWhile ws with
      | ']' :: rest => return (.arr (v :: acc).reverse, rest)
      | ',' :: rest => elements n rest (v :: acc)
      | _ => none
end

def decode (s : String) : Option V := do
  let cs := s.toList
  let (v, tail) ← value (2*cs.length + 4) cs
  if !(tail.all ws) then failure
  return v

def extract (s : String) (row : Row) : Except String (Option Row) :=
  match decode s with
  | none => .error ("Expected JSON, found " ++ trimRight s)
  | some (.obj xs) => .ok (some (xs.foldl (fun r kv => r.put kv.1 kv.2) row))
  | some _ => .ok (some row)

end Ag.RecordJson
