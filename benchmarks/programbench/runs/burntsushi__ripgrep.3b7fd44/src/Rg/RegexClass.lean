import Rg.RegexChar
import Rg.RegexAst
import Rg.RegexLex
namespace Rg.RegexClass
open Rg.RegexLex Rg.RegexAst Rg.RegexChar

abbrev CTest := Nat → Bool
structure Item where
  test : CTest
  one : Option Nat := none

private def posixItem : P Item := do
  let p ← atPos
  adv 2
  let neg := (← peek) == '^'
  if neg then adv
  let name ← takeIf Char.isAlpha
  if (← peek) != ':' || (← peek 1) != ']' then
    return ← failAt p 1 "unclosed character class"
  adv 2
  let f := (← get).flags
  let some test := asciiClass name f.icase
    | return ← failAt p ((← atPos)-p) "unrecognized ASCII character class"
  let test := if !f.icase || !f.unicode then test else fun n =>
    test n || (n ≥ 128 && test (foldN true n))
  return ⟨fun n => test n != neg, none⟩

private def element (nested : P Item) : P Item := do
  let p ← atPos
  let c ← peek
  if c == '[' then
    if (← peek 1) == ':' then return ← posixItem
    return ← nested
  let a ← if c == '\\' then escapeAtom else do adv; pure (Atom.lit c.toNat false)
  match a with
  | .lit n _ =>
    note n false
    let f := (← get).flags
    if !f.unicode && n > 255 then return ← failAt p ((← atPos)-p) "Unicode not allowed here"
    return ⟨rangeTest f.unicode f.icase n n, some n⟩
  | .cls t => return ⟨t, none⟩
  | .check _ => failAt p ((← atPos)-p) "invalid escape sequence found in character class"

private def operand (nested : P Item) (openAt : Nat) : P Item := do
  let p ← atPos
  let left ← element nested
  skip
  if (← peek) != '-' || (← peek 1) == '-' then return left
  let saved ← atPos
  adv
  skip
  if (← peek) == ']' || (← eof) then
    modify fun s => { s with pos := saved }
    return left
  let some lo := left.one
    | return ← failAt p (saved-p) "invalid range boundary, must be a literal"
  let j ← atPos
  let right ← element nested
  let some hi := right.one
    | return ← failAt j ((← atPos)-j) "invalid range boundary, must be a literal"
  if hi < lo then
    return ← failAt p ((← atPos)-p) "invalid character class range, the start must be <= the end"
  if ← eof then return ← failAt openAt 1 "unclosed character class"
  let f := (← get).flags
  return ⟨rangeTest f.unicode f.icase lo hi, if lo == hi then some lo else none⟩

private def merge (pending : Option (CTest × Char)) (rev : List Item) : Item :=
  let rhs : Item := match rev with
    | [v] => v
    | _ => ⟨fun n => rev.any (fun v => v.test n), none⟩
  match pending with
  | none => rhs
  | some (lhs, op) => ⟨fun n =>
      if op == '&' then lhs n && rhs.test n
      else if op == '-' then lhs n && !rhs.test n
      else lhs n != rhs.test n, none⟩

private def items (nested : P Item) (p : Nat) (neg : Bool) :
    Nat → Bool → Option (CTest × Char) → List Item → P Item
  | 0, _, _, _ => failAt p 1 "unclosed character class"
  | k+1, first, pend, rev => do
    skip
    if ← eof then return ← failAt p 1 "unclosed character class"
    let c ← peek
    if !first && c == ']' then
      adv
      let v := merge pend rev
      return if neg then ⟨fun n => !v.test n, none⟩ else v
    if !first && (c == '&' || c == '-' || c == '~') && (← peek 1) == c then
      adv 2
      return ← items nested p neg k false (some ((merge pend rev).test,c)) []
    let v ← operand nested p
    items nested p neg k false pend (v :: rev)

def parseClass : Nat → P Item
  | 0 => do failAt (← atPos) 1 "exceed the maximum number of nested parentheses/brackets (250)"
  | k+1 => do
    let p ← atPos
    adv
    skip
    let neg := (← peek) == '^'
    if neg then adv
    let n := (← get).input.size
    items (parseClass k) p neg (n-p+1) true none []

end Rg.RegexClass
