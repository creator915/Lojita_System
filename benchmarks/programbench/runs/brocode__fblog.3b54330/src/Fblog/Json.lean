import Fblog.Types
import Std.Data.TreeMap.Basic
namespace Fblog.Json
open Fblog.Types

private abbrev Chars := List Char

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def startsDigit : Chars → Bool
  | c :: _ => digit c
  | [] => false

private def digitVal (c : Char) : Nat := c.toNat - 48

-- A finite binary64 magnitude. For subnormals, the unit remains 2^-1074.
private structure Bin where
  m : Nat
  e : Int

private def shiftRatio (n d : Nat) (e : Int) : Nat × Nat :=
  match e with
  | .ofNat k => (n <<< k, d)
  | .negSucc k => (n, d <<< (k+1))

private def roundQuot (n d : Nat) : Nat :=
  let a := n / d
  let twice := 2 * (n % d)
  if d < twice || (d == twice && a % 2 == 1) then a + 1 else a

-- Round (n/d)*2^shift to nearest, ties to even. None denotes overflow.
private def roundBin (n d : Nat) (shift : Int) : Option Bin :=
  if n == 0 then some ⟨0, 0⟩ else
  let q : Int := (n.log2 : Int) - (d.log2 : Int)
  let (u, v) := shiftRatio n d (-q)
  let top := (if u < v then q - 1 else q) + shift
  if top > 1023 then none else
  let e := max (top - 52) (-1074)
  let (a, b) := shiftRatio n d (shift - e)
  let m := roundQuot a b
  if m == 9007199254740992 then
    if e == 971 then none else some ⟨4503599627370496, e + 1⟩
  else some ⟨m, e⟩

-- Use the rounded binary64 power of ten as the multiplier/divisor, as
-- opposed to interpreting all the decimal places as one exact rational.
private def byTen (x : Bin) (k : Int) : Option Bin := do
  let p ← roundBin (10 ^ k.natAbs) 1 0
  if k < 0 then roundBin x.m p.m (x.e - p.e)
  else roundBin (x.m * p.m) 1 (x.e + p.e)

private def toBin (coeff : Nat) (k : Int) : Option Bin :=
  if coeff == 0 || k < -400 then some ⟨0, 0⟩ else
  if k > 308 then none else do
    let x ← roundBin coeff 1 0
    if k == 0 then return x
    if k < -308 then
      let y ← byTen x (-308)
      byTen y (k + 308)
    else byTen x k

-- Generate the shortest decimal inside the rounding interval. All four
-- quantities (remainder, denominator, lower/upper margins) use one scale.
private def shortestDigits (den : Nat) (closed : Bool)
    (fuel rem low high saved : Nat) (k : Int) : Nat × Int :=
  let a := saved * 10 + rem / den
  let r := rem % den
  let down := r < low || (closed && r == low)
  let up := den - r < high || (closed && den - r == high)
  let nearerUp := 2*r > den || (2*r == den && a % 2 == 1)
  if down || up then (if up && (!down || nearerUp) then a+1 else a, k)
  else match fuel with
    | 0 => (if nearerUp then a+1 else a, k)
    | j+1 => shortestDigits den closed j (10*r) (10*low) (10*high) a (k-1)

private def shortest (x : Bin) : Nat × Int :=
  let shift := x.e - 2
  let mul₂ : Nat := 1 <<< shift.toNat
  let den₂ : Nat := 1 <<< (-shift).toNat
  let center := 4 * x.m
  let lower := if x.m == 4503599627370496 && x.e > -1074 then 1 else 2
  let guess : Int := ((toString (center * mul₂)).length : Int) - ((toString den₂).length : Int)
  let den := den₂ * 10 ^ guess.toNat
  let mul := mul₂ * 10 ^ (-guess).toNat
  let (unit, order) := if center*mul < den then (10*mul, guess-1) else (mul, guess)
  -- At most 17 significant decimal digits suffice for binary64.
  shortestDigits den (x.m % 2 == 0) 16 (center*unit) (lower*unit) (2*unit) 0 order

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

private def floatText (x : Bin) : String :=
  if x.m == 0 then "0.0" else
  let (a, k) := shortest x
  let chars := (toString a).toList
  let point : Int := (chars.length : Int) + k
  let ds := (chars.reverse.dropWhile (· == '0')).reverse
  if 0 < point && point ≤ 16 then
    let i := point.toNat
    if ds.length ≤ i then String.ofList ds ++ zeros (i-ds.length) ++ ".0"
    else String.ofList (ds.take i) ++ "." ++ String.ofList (ds.drop i)
  else if -5 < point && point ≤ 0 then
    "0." ++ zeros (-point).toNat ++ String.ofList ds
  else
    let mant := if ds.length == 1 then String.ofList ds else
      String.ofList (ds.take 1) ++ "." ++ String.ofList (ds.drop 1)
    let e := point - 1
    mant ++ (if e < 0 then "e" else "e+") ++ toString e

private def maxU64 : Nat := 18446744073709551615

private def countExtra : Chars → Nat → Nat × Chars
  | c :: cs, n => if digit c then countExtra cs (n+1) else (n, c :: cs)
  | [], n => (n, [])

-- Keep the longest significand fitting u64. Digits skipped before the
-- decimal point still contribute places to the effective exponent.
private def intDigits : Chars → Nat → Nat × Nat × Chars
  | c :: cs, n =>
    if digit c then
      let v := n * 10 + digitVal c
      if v ≤ maxU64 then intDigits cs v
      else (n, countExtra cs 1)
    else (n, 0, c :: cs)
  | [], n => (n, 0, [])

private def intPart : Chars → Option (Nat × Nat × Chars)
  | '0' :: cs => if startsDigit cs then none else some (0, 0, cs)
  | c :: cs => if digit c then some (intDigits cs (digitVal c)) else none
  | [] => none

private def fracDigits : Chars → Nat → Int → Nat × Int × Chars
  | c :: cs, n, e =>
    if digit c then
      let v := n * 10 + digitVal c
      if v ≤ maxU64 then fracDigits cs v (e-1)
      else (n, e, cs.dropWhile digit)
    else (n, e, c :: cs)
  | [], n, e => (n, e, [])

private def exponentDigits (bound : Nat) : Chars → Nat → Nat × Chars
  | c :: cs, n =>
    if digit c then
      let v := 10*n + digitVal c
      if v ≥ bound then (bound, cs.dropWhile digit)
      else exponentDigits bound cs v
    else (n, c :: cs)
  | [], n => (n, [])

private def expPart (cs : Chars) (e : Int) : Option (Int × Chars) := do
  let (neg, cs) := match cs with
    | '+' :: ds => (false, ds)
    | '-' :: ds => (true, ds)
    | ds => (false, ds)
  guard (startsDigit cs)
  -- Beyond this bound the result is already overflow or signed zero,
  -- including when a large explicit exponent cancels decimal places.
  let (k, rest) := exponentDigits (e.natAbs + 512) cs 0
  return (if neg then e - (k : Int) else e + (k : Int), rest)

private def number (neg : Bool) (cs : Chars) : Option (J × Chars) := do
  let (i, extra, rest) ← intPart cs
  let hasDot := match rest with | '.' :: _ => true | _ => false
  let (n, k, rest) ← match rest with
    | '.' :: ds => if startsDigit ds then some (fracDigits ds i (extra : Int)) else none
    | ds => some (i, (extra : Int), ds)
  let sign := if neg then "-" else ""
  let floatResult := fun (e : Int) (ds : Chars) => do
    let f ← toBin n e
    return (J.num (sign ++ floatText f), ds)
  match rest with
  | 'e' :: ds | 'E' :: ds =>
    let (e, ds) ← expPart ds k
    floatResult e ds
  | ds =>
    if !hasDot && extra == 0 && (!neg || (i != 0 && i ≤ 9223372036854775808)) then
      return (.num (sign ++ toString i), ds)
    else floatResult k ds

private def whitespace : Char → Bool
  | ' ' | '\t' | '\r' | '\n' => true
  | _ => false

private def skipWs (cs : Chars) := cs.dropWhile whitespace

private def hexVal (c : Char) : Option Nat :=
  if digit c then some (digitVal c)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def hexUnit (a b c d : Char) : Option Nat := do
  let u ← hexVal a
  let v ← hexVal b
  let w ← hexVal c
  let x ← hexVal d
  return ((u*16 + v)*16 + w)*16 + x

private def shortEscape : Char → Option Char
  | '"' => some '"'
  | '\\' => some '\\'
  | '/' => some '/'
  | 'b' => some (Char.ofNat 8)
  | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | _ => none

-- The opening quote has been consumed. A high surrogate must be
-- immediately followed by a second escaped UTF-16 code unit.
private def stringBody : Chars → Chars → Option (String × Chars)
  | [], _ => none
  | '"' :: cs, acc => some (String.ofList acc.reverse, cs)
  | '\\' :: 'u' :: a :: b :: c :: d :: cs, acc => do
    let u ← hexUnit a b c d
    if 0xd800 ≤ u && u ≤ 0xdbff then
      match cs with
      | '\\' :: 'u' :: p :: q :: r :: s :: ds =>
        let v ← hexUnit p q r s
        guard (0xdc00 ≤ v && v ≤ 0xdfff)
        let n := 0x10000 + (u - 0xd800)*1024 + (v - 0xdc00)
        stringBody ds (Char.ofNat n :: acc)
      | _ => none
    else if 0xdc00 ≤ u && u ≤ 0xdfff then none
    else stringBody cs (Char.ofNat u :: acc)
  | '\\' :: c :: cs, acc => do
    let v ← shortEscape c
    stringBody cs (v :: acc)
  | ['\\'], _ => none
  | c :: cs, acc =>
    if c.toNat < 32 then none else stringBody cs (c :: acc)

private abbrev Parser := Chars → Option (J × Chars)

-- The caller has ruled out the empty case. Returning here after a comma
-- therefore requires another full element, even when the next char is ']'.
private def arrayElems (child : Parser) : Nat → Chars → List J → Option (J × Chars)
  | 0, _, _ => none
  | n+1, cs, seen => do
    let (v, rest) ← child cs
    let seen := v :: seen
    match skipWs rest with
    | ',' :: ds => arrayElems child n (skipWs ds) seen
    | ']' :: ds => return (.arr seen.reverse, ds)
    | _ => none

private def objEntries (child : Parser) :
    Nat → Chars → Std.TreeMap String J → Option (J × Chars)
  | n+1, '"' :: cs, seen => do
    let (key, rest) ← stringBody cs []
    let ':' :: ds := skipWs rest | none
    let (v, rest) ← child (skipWs ds)
    let seen := seen.insert key v
    match skipWs rest with
    | ',' :: es => objEntries child n (skipWs es) seen
    | '}' :: es => return (.obj seen.toList, es)
    | _ => none
  | _, _, _ => none

private def scalar : Parser
  | 'n' :: 'u' :: 'l' :: 'l' :: cs => some (.null, cs)
  | 't' :: 'r' :: 'u' :: 'e' :: cs => some (.bool true, cs)
  | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: cs => some (.bool false, cs)
  | '"' :: cs => do
    let (s, rest) ← stringBody cs []
    return (.str s, rest)
  | '-' :: cs => number true cs
  | cs => number false cs

private def value (width : Nat) : Nat → Parser
  | 0 => scalar
  | depth+1 => fun cs => match cs with
    | '[' :: ds => match skipWs ds with
      | ']' :: es => some (.arr [], es)
      | es => arrayElems (value width depth) width es []
    | '{' :: ds => match skipWs ds with
      | '}' :: es => some (.obj [], es)
      | es => objEntries (value width depth) width es {}
    | ds => scalar ds

/-- Parse one complete JSON value under serde_json's default nesting limit. -/
def parse (s : String) : Option J := do
  let cs := s.toList
  -- Each container entry costs at least one input character. This
  -- termination budget for siblings never restricts the grammar.
  let (v, rest) ← value cs.length 127 (skipWs cs)
  guard (skipWs rest).isEmpty
  return v

end Fblog.Json
