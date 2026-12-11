import Xsv.Types
import LojitaCtx.Posix.Types
namespace Xsv.RowNumeric
open Xsv.Types

-- Unsigned magnitude of a binary64 number, encoded so natural order
-- compares positive magnitudes correctly from zero through +infinity.
private def infinity : Nat := 0x7ff0000000000000

inductive Number where
  | invalid
  | nan
  | integer (value : Int)
  | real (negative : Bool) (magnitude : Nat)
  deriving Inhabited

private def digit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
private def digits (cs : Field) : Nat :=
  cs.foldl (fun n c => n*10 + (c.toNat-48)) 0

private def lower (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c+32 else c

private def sign (cs : Field) : Bool × Field :=
  match cs with
  | 45 :: rest => (true, rest)
  | 43 :: rest => (false, rest)
  | _ => (false, cs)

private def exponent? (cs : Field) (cap : Nat) : Option Int :=
  if cs.isEmpty then some 0
  else if cs.head? == some 101 || cs.head? == some 69 then
    let (negative, ds) := sign (cs.drop 1)
    if !ds.isEmpty && ds.all digit then
      let n := ds.foldl (fun x d => min cap (10*x + (d.toNat-48))) 0
      some (if negative then -(Int.ofNat n) else Int.ofNat n)
    else none
  else none

-- Round p/q to binary64 with integer arithmetic. If a decimal suffix was
-- dropped, sticky says whether it was nonzero and breaks exact midpoint ties.
private def rounded (p q : Nat) (sticky : Bool) : Nat :=
  if p == 0 then 0
  else
    let e0 := (Int.ofNat p.log2) - (Int.ofNat q.log2)
    let below := if e0 < 0 then (p <<< (-e0).toNat) < q else p < (q <<< e0.toNat)
    let e := if below then e0 - 1 else e0
    if e > 1023 then infinity
    else
      let unitExp := max (-1074) (e - 52)
      let num := if unitExp < 0 then p <<< (-unitExp).toNat else p
      let den := if unitExp < 0 then q else q <<< unitExp.toNat
      let m := num / den
      let r := 2*(num % den)
      let v := if r > den || (r == den && (sticky || m % 2 == 1)) then m+1 else m
      (((e + 1022).toNat) <<< 52) + v

private def fromDecimal (negative : Bool) (whole fraction : Field) (exp : Int)
    (intSyntax : Bool) : Number := Id.run do
  let cs := (whole ++ fraction).dropWhile (· == 48)
  if cs.isEmpty then return (if intSyntax then .integer 0 else .real negative 0)
  if intSyntax && cs.length ≤ 19 then
    let n := digits cs
    if n < 0x8000000000000000 || (negative && n == 0x8000000000000000) then
      return .integer (if negative then -(Int.ofNat n) else Int.ofNat n)
  let pos := (Int.ofNat cs.length) + exp - (Int.ofNat fraction.length)
  if pos > 309 then return .real negative infinity
  if pos < -323 then return .real negative 0
  -- Every binary64 rounding midpoint has fewer than 800 significant
  -- decimal digits, including the subnormal boundary.
  let head := cs.take 800
  let sticky := (cs.drop 800).any (· != 48)
  let n := digits head
  let shift := pos - (Int.ofNat head.length)
  if shift < 0 then
    return .real negative (rounded n (10^(-shift).toNat) sticky)
  else
    return .real negative (rounded (n*10^shift.toNat) 1 sticky)

def parse (f : Field) : Number := Id.run do
  let (negative, cs) := sign f
  let first := lower (cs.headD 0)
  if first == 105 then
    let s := cs.map lower
    return if s == [105,110,102] || s == [105,110,102,105,110,105,116,121]
           then .real negative infinity else .invalid
  if first == 110 then
    return if cs.map lower == [110,97,110] then .nan else .invalid
  let (whole, rest) := cs.span digit
  let dot := rest.head? == some 46
  let (fraction, tail) := if dot then (rest.drop 1).span digit else ([], rest)
  if whole.isEmpty && fraction.isEmpty then return .invalid
  let some exp := exponent? tail (cs.length + 1024) | return .invalid
  return fromDecimal negative whole fraction exp (!dot && tail.isEmpty)

private def fp : Number → Bool × Nat
  | .integer i => (i < 0, rounded i.natAbs 1 false)
  | .real neg v => (neg, v)
  | _ => (false, 0)

private def fpCmp (a b : Number) : Ordering :=
  let (an, av) := fp a
  let (bn, bv) := fp b
  if av == 0 && bv == 0 then .eq
  else if an != bn then (if an then .lt else .gt)
  else if an then compare bv av else compare av bv

def cmp (a b : Number) : Ordering :=
  match a, b with
  | .invalid, .invalid => .eq
  | .invalid, _ => .lt
  | _, .invalid => .gt
  | .nan, _ | _, .nan => .eq
  | .integer x, .integer y => compare x y
  | _, _ => fpCmp a b

end Xsv.RowNumeric
