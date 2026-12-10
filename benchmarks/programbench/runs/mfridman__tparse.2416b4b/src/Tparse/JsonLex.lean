import Std.Data.HashMap
namespace Tparse.JsonLex

-- |value| = (coeff + fraction) * 10^scale, 0 ≤ fraction < 1.
-- sticky says exactly whether fraction is nonzero.
structure Decimal where
  negative : Bool
  coeff : Nat
  digits : Nat
  scale : Int
  sticky : Bool

private def floatBits (neg : Bool) (mag : Nat) : Float :=
  Float.ofBits (UInt64.ofNat (mag + (if neg then 2^63 else 0)))

-- All divisions here are integer divisions. The only rounding is the final
-- quotient/remainder test in units of the destination significand's low bit.
def Decimal.toFloat? (v : Decimal) : Option Float := do
  if v.coeff == 0 then return floatBits v.negative 0
  let order := v.scale + Int.ofNat v.digits - 1
  if order > 308 then none else
    if order < -324 then return floatBits v.negative 0
    let n := v.coeff * 10^v.scale.toNat
    let d := (10 : Nat)^(-v.scale).toNat
    let guess := Int.ofNat n.log2 - Int.ofNat d.log2
    let e := if n * 2^(-guess).toNat < d * 2^guess.toNat then guess - 1 else guess
    if e > 1023 then none else
      let unitExp := max (-1074) (e - 52)
      let a := n * 2^(-unitExp).toNat
      let b := d * 2^unitExp.toNat
      let q := a / b
      let twiceRem := 2 * (a % b)
      let up := twiceRem > b || (twiceRem == b && (v.sticky || q % 2 == 1))
      let rounded := q + (if up then 1 else 0)
      -- Includes the implicit bit for normals, and carries across binades.
      let mag := (unitExp + 1074).toNat * 2^52 + rounded
      if mag >= 2047 * 2^52 then none else return floatBits v.negative mag

private structure Sig where
  coeff : Nat := 0
  kept : Nat := 0
  dropped : Nat := 0
  sticky : Bool := false

private def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

-- A binary64 rounding midpoint has at most 1075 fractional decimal
-- places. In our nontrivial range (order ≤ 308), a 1400-significant-digit
-- prefix ends strictly beyond that place. Its tail can therefore only
-- distinguish exact equality with a midpoint from strictly above it.
private def addDigit (a : Sig) (d : Nat) : Sig :=
  if a.kept == 0 && d == 0 then a
  else if a.kept < 1400 then { a with coeff := 10*a.coeff + d, kept := a.kept + 1 }
  else { a with dropped := a.dropped + 1, sticky := a.sticky || d != 0 }

private def digits (xs : List Char) (a : Sig) (count : Nat) : Sig × Nat × List Char :=
  match xs with
  | [] => (a, count, [])
  | c :: cs =>
    if c.isDigit then digits cs (addDigit a (digitVal c)) (count+1)
    else (a, count, xs)

private def intPart? : List Char → Option (Sig × List Char)
  | [] => none
  | '0' :: cs =>
    match cs with
    | c :: _ => if c.isDigit then none else some ({}, cs)
    | [] => some ({}, [])
  | c :: cs =>
    if c.isDigit then
      let (a, _, rest) := digits cs (addDigit {} (digitVal c)) 1
      some (a, rest)
    else none

private def exponentDigits (xs : List Char) (cap n : Nat) : Nat × List Char :=
  match xs with
  | [] => (n, [])
  | c :: cs =>
    if c.isDigit then exponentDigits cs cap (min cap (10*n + digitVal c))
    else (n, xs)

private def exponent? (xs : List Char) (cap : Nat) : Option (Int × List Char) := do
  let (neg, ds) := match xs with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  let c :: cs := ds | none
  if !c.isDigit then none else
    let (n, rest) := exponentDigits cs cap (digitVal c)
    return ((if neg then -(Int.ofNat n) else Int.ofNat n), rest)

private def number? (neg : Bool) (xs : List Char) : Option (Decimal × List Char) := do
  let (a, rest) ← intPart? xs
  let (a, frac, rest) ← match rest with
    | '.' :: c :: cs =>
      if c.isDigit then some (digits cs (addDigit a (digitVal c)) 1) else none
    | '.' :: [] => none
    | cs => some (a, 0, cs)
  -- Saturate only beyond all possible cancellation with the significand.
  let cap := frac + a.dropped + a.kept + 400
  let (ex, rest) ← match rest with
    | 'e' :: cs | 'E' :: cs => exponent? cs cap
    | cs => some (0, cs)
  let scale := ex + Int.ofNat a.dropped - Int.ofNat frac
  return (⟨neg, a.coeff, a.kept, scale, a.sticky⟩, rest)

private def hex? (c : Char) : Option Nat :=
  if c.isDigit then some (digitVal c)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def hex4? (a b c d : Char) : Option Nat := do
  let x ← hex? a
  let y ← hex? b
  let z ← hex? c
  let w ← hex? d
  return ((x * 16 + y) * 16 + z) * 16 + w

private def escape? : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

private def flushHigh (acc : String) : Option Nat → String
  | none => acc
  | some _ => acc.push (Char.ofNat 0xfffd)

-- Hold one high surrogate until the next code unit. Any intervening
-- character (including the closing quote) flushes it as U+FFFD.
private def quoted? (xs : List Char) (acc : String) (high : Option Nat) : Option (String × List Char) :=
  match xs with
  | [] => none
  | '"' :: rest => some (flushHigh acc high, rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => do
    let u ← hex4? a b c d
    if 0xd800 ≤ u && u < 0xdc00 then quoted? rest (flushHigh acc high) (some u)
    else if 0xdc00 ≤ u && u < 0xe000 then
      let k := match high with
        | none => 0xfffd
        | some h => 0x10000 + (h-0xd800)*1024 + (u-0xdc00)
      quoted? rest (acc.push (Char.ofNat k)) none
    else quoted? rest ((flushHigh acc high).push (Char.ofNat u)) none
  | '\\' :: c :: rest => do
    let decoded ← escape? c
    quoted? rest ((flushHigh acc high).push decoded) none
  | '\\' :: [] => none
  | c :: rest =>
    if c.toNat < 32 then none else quoted? rest ((flushHigh acc high).push c) none

inductive Token where
  | obj | endObj | arr | endArr | comma | colon
  | str (s : String) | num (d : Decimal) | boolean | null

private def token? : Char → List Char → Option (Token × List Char)
  | '{', cs => some (.obj, cs)
  | '}', cs => some (.endObj, cs)
  | '[', cs => some (.arr, cs)
  | ']', cs => some (.endArr, cs)
  | ',', cs => some (.comma, cs)
  | ':', cs => some (.colon, cs)
  | 'n', 'u' :: 'l' :: 'l' :: cs => some (.null, cs)
  | 't', 'r' :: 'u' :: 'e' :: cs => some (.boolean, cs)
  | 'f', 'a' :: 'l' :: 's' :: 'e' :: cs => some (.boolean, cs)
  | '"', cs => (quoted? cs "" none).map fun (s, rest) => (.str s, rest)
  | '-', cs => (number? true cs).map fun (n, rest) => (.num n, rest)
  | c, cs =>
    if c.isDigit then (number? false (c :: cs)).map fun (n, rest) => (.num n, rest)
    else none

private def jsonSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def scan {σ : Type} (step : σ → Token → Option σ) :
    Nat → List Char → σ → Option σ
  | _, [], s => some s
  | 0, _ :: _, _ => none
  | n+1, c :: cs, s =>
    if jsonSpace c then scan step n cs s else do
      let (t, rest) ← token? c cs
      let s' ← step s t
      scan step n rest s'

-- No AST or token list: hand each complete token directly to the consumer.
-- Every scan step consumes at least its initial character.
def foldTokens? {σ : Type} (line : String) (s : σ) (step : σ → Token → Option σ) : Option σ :=
  let xs := line.toList
  scan step xs.length xs s

end Tparse.JsonLex
