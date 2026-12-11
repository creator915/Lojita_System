import Melody.Types
namespace Melody.Quant

open Melody.Types

/-- Strings in count positions retain the source spelling, including leading zeroes. -/
inductive Quantity where
  | exact (digits : String)
  | interval (lo hi : String)
  | over (digits : String)
  | oneOrMore
  | zeroOrMore
  | optional
  deriving Inhabited, Repr

structure Q where
  quantity : Quantity
  reluctant : Bool := false
  deriving Inhabited, Repr

inductive Scan where
  | miss
  | fault (pos : Nat) (expected : List String)
  | hit (q : Q) (next : Nat)
  deriving Inhabited, Repr

/-- Trivia between tokens. A CRLF is also a newline, but a lone CR isn't. -/
private def gap (s : Source) (i : Nat) : Nat := Id.run do
  let mut j := skip s i
  for _ in [j:s.size] do
    if !(starts s j "\r\n") then break
    j := skip s (j + 2)
  return j

private def finish (s : Source) (start : Nat) (reluctant : Bool)
    (kind : Quantity) (stop : Nat) (fallback : List String) : Scan :=
  let j := gap s stop
  if starts s j "of" then
    .hit ⟨kind, reluctant⟩ (gap s (j + 2))
  else if reluctant && !fallback.isEmpty then .fault start fallback
  else .miss

private def quantityAt (s : Source) (i : Nat) (reluctant : Bool) : Scan := Id.run do
  let doneAt := finish s i reluctant
  let endLo := span s Char.isDigit i
  if i < endLo then
    let lo := slice s i endLo
    let j := gap s endLo
    if starts s j "to" then
      let k := gap s (j + 2)
      let endHi := span s Char.isDigit k
      if k == endHi then return .fault k ["amount"]
      return doneAt (.interval lo (slice s k endHi)) endHi []
    return doneAt (.exact lo) endLo ["quantifier_range"]
  if starts s i "some" then return doneAt .oneOrMore (i + 4) ["amount"]
  if starts s i "any" then return doneAt .zeroOrMore (i + 3) ["amount", "some"]
  if starts s i "over" then
    let j := gap s (i + 4)
    let stop := span s Char.isDigit j
    if stop == j then return .fault j ["amount"]
    return doneAt (.over (slice s j stop)) stop ["amount", "some", "any"]
  if starts s i "option" then
    return doneAt .optional (i + 6) ["amount", "some", "any", "over"]
  if reluctant then return .fault i ["amount", "some", "any", "option", "over"]
  return .miss

/-- Scan a prefix at the current token. A hit stops at the first target token (or EOF).
    A fault belongs to the quantifier alternative; an unquantified range can still parse. -/
def parse (s : Source) (i : Nat) : Scan :=
  if starts s i "lazy" then quantityAt s (gap s (i + 4)) true
  else quantityAt s i false

private def maxAmount : Nat := 18446744073709551615

/-- Check the numeric bound while reading. Exact (non-range) counts need no conversion. -/
private def amount? (digits : String) : Option Nat := Id.run do
  if digits.isEmpty then return none
  let mut n := 0
  for c in digits.toList do
    if !c.isDigit then return none
    n := 10 * n + (c.toNat - '0'.toNat)
    if n > maxAmount then return none
  return some n

private def quantText : Quantity → Except String String
  | .oneOrMore => .ok "+"
  | .zeroOrMore => .ok "*"
  | .optional => .ok "?"
  | .exact digits => .ok ("{" ++ digits ++ "}")
  | .interval lo hi =>
      match amount? lo, amount? hi with
      | some a, some b =>
          if a ≤ b then .ok ("{" ++ lo ++ "," ++ hi ++ "}")
          else .error "usage of an invalid quantifier range"
      | _, _ => .error "usage of an invalid quantifier range"
  | .over digits =>
      match amount? digits with
      | some n =>
          if n < maxAmount then .ok ("{" ++ toString (n + 1) ++ ",}")
          else .error "could not parse an amount"
      | none => .error "could not parse an amount"

/-- The target is elaborated before quantity validation. A target's normal error wins
    over a forbidden-target error, which in turn wins over a bad quantity. -/
def applyQ (q : Q) (f : Fragment) : Fragment :=
  match f.error, f.quantError with
  | some _, _ => f
  | none, some e => { f with error := some e }
  | none, none =>
      match quantText q.quantity with
      | .error e => { f with error := some e }
      | .ok op =>
          let target := if f.wrap then "(?:" ++ f.regex ++ ")" else f.regex
          { regex := target ++ op ++ (if q.reluctant then "?" else ""), wrap := true }

end Melody.Quant
