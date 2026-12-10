import Std
namespace Gron.Decimal

-- A rounding boundary is a multiple of 2^-1075, hence of 10^-1075.
-- We only convert magnitudes below 10^309. Keeping 309 + 1075 leading
-- significant digits resolves every boundary; a sticky bit distinguishes
-- equality at the retained prefix from a point strictly inside its cell.
private def keep : Nat := 1384

private structure Digits where
  coeff : Nat := 0
  count : Nat := 0     -- significant digits, including discarded ones
  frac : Nat := 0      -- all digits to the right of the decimal point
  sticky : Bool := false

private def digit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

private def pushDigit (a : Digits) (fractional : Bool) (d : Nat) : Digits :=
  { coeff := if a.count < keep then 10 * a.coeff + d else a.coeff
    count := if a.count == 0 && d == 0 then 0 else a.count + 1
    frac := if fractional then a.frac + 1 else a.frac
    sticky := a.sticky || (a.count >= keep && d != 0) }

private def scanDigits (fractional : Bool) : List Char → Digits → Digits × List Char
  | [], a => (a, [])
  | c :: cs, a =>
    match digit? c with
    | none => (a, c :: cs)
    | some d => scanDigits fractional cs (pushDigit a fractional d)

private def integerPart : List Char → Option (Digits × List Char)
  | [] => none
  | '0' :: cs => some ({}, cs) -- a following integer digit is not legal
  | c :: cs => do
    let d ← digit? c
    return scanDigits false cs (pushDigit {} false d)

private def fractionPart (a : Digits) : List Char → Option (Digits × List Char)
  | ['.'] => none
  | '.' :: c :: cs => do
    let d ← digit? c
    return scanDigits true cs (pushDigit a true d)
  | cs => some (a, cs)

private def scanExp (cap : Nat) : List Char → Nat → Option Nat
  | [], n => some n
  | c :: cs, n =>
    match digit? c with
    | none => none
    | some d => scanExp cap cs (min cap (10 * n + d))

private def signedExp (cs : List Char) (cap : Nat) : Option Int := do
  let (neg, ds) := match cs with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | rest => (false, rest)
  let c :: tail := ds | none
  let first ← digit? c
  let n ← scanExp cap tail first
  return if neg then -(Int.ofNat n) else Int.ofNat n

private def parseMagnitude (cs : List Char) : Option (Digits × Int) := do
  let (a, rest) ← integerPart cs
  let (a, rest) ← fractionPart a rest
  match rest with
  | [] => return (a, 0)
  | c :: tail =>
    if c == 'e' || c == 'E' then
      -- Saturation here cannot mask cancellation by the significand length.
      let e ← signedExp tail (a.count + a.frac + 400)
      return (a, e)
    else none

-- For d > 0, round n/d to the nearest integer, taking the even integer
-- if exactly halfway. Both parsing and printing use this tie rule.
private def nearestEven (n d : Nat) : Nat :=
  let q := n / d
  let twice := 2 * (n - q * d)
  if twice > d || (twice == d && q % 2 == 1) then q + 1 else q

-- Nonnegative magnitude m * 2^p. Normal values have 2^52 ≤ m < 2^53;
-- on the bottom grid (p = -1074) m may be subnormal or zero.
private structure Binary where
  m : Nat
  p : Int

private def hiddenBit : Nat := 2 ^ 52

private def roundBinary (n d : Nat) : Option Binary :=
  -- n and d are positive. The bit-length difference gives floor(log2(n/d))
  -- up to a possible subtraction of one, decided by an exact comparison.
  let est := Int.ofNat n.log2 - Int.ofNat d.log2
  let e := if (n <<< (-est).toNat) < (d <<< est.toNat) then est - 1 else est
  let p := max (-1074 : Int) (e - 52)
  let m := nearestEven (n <<< (-p).toNat) (d <<< p.toNat)
  let b : Binary := if m == 2 * hiddenBit then ⟨hiddenBit, p + 1⟩ else ⟨m, p⟩
  if b.p > 971 then none else some b

private def convert (a : Digits) (e : Int) : Option Binary :=
  let order := e + Int.ofNat a.count - 1 - Int.ofNat a.frac
  if a.count == 0 || order < -324 then some ⟨0, -1074⟩
  else if order > 308 then none
  else
    let place := order + 1 - Int.ofNat (min a.count keep)
    -- A discarded nonzero tail lies strictly between consecutive multiples
    -- of 10^place. No rounding boundary is strictly between them. Use an
    -- interior representative, not the lower endpoint (which may be a tie).
    let (coeff, place) := if a.sticky then (10 * a.coeff + 1, place - 1) else (a.coeff, place)
    roundBinary (coeff * 10 ^ place.toNat) (10 ^ (-place).toNat)

-- At grid 10^k the midpoint interval and the center have numerators lo,
-- hi, mid over the common denominator den. Find the coarsest grid admitting
-- an integer in the interval, then pick the closest admissible integer.
private def chooseGrid (closed : Bool) (den : Nat) :
    Nat → Int → Nat → Nat → Nat → Nat × Int
  | 0, k, _, mid, _ => (nearestEven mid den, k) -- center is exact on this grid
  | steps + 1, k, lo, mid, hi =>
    let first := if closed then (lo + den - 1) / den else lo / den + 1
    let last := if closed then hi / den else (hi - 1) / den
    if first ≤ last then (min last (max first (nearestEven mid den)), k)
    else chooseGrid closed den steps (k - 1) (10 * lo) (10 * mid) (10 * hi)

private def shortest (b : Binary) : Nat × Int :=
  -- Use units of a quarter ULP. Only a normal power of two ABOVE the
  -- smallest normal has the lower neighbor at half the upper spacing.
  let p := b.p - 2
  let unit := (1 : Nat) <<< p.toNat
  let den := (1 : Nat) <<< (-p).toNat
  let center := 4 * b.m
  let gap := if b.m == hiddenBit && b.p > -1074 then 1 else 2
  let hi := (center + 2) * unit
  -- hi/den < 10^(k+1), so a nonzero coarser grid point cannot fit.
  let k := Int.ofNat (toString hi).length - Int.ofNat (toString den).length
  let scale := unit * 10 ^ (-k).toNat
  let divisor := den * 10 ^ k.toNat
  -- At min(p,0) even the endpoints are exact decimal grid points.
  let steps := (k - min p 0).toNat
  chooseGrid (b.m % 2 == 0) divisor steps k ((center - gap) * scale)
    (center * scale) ((center + 2) * scale)

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

private def render (m : Nat) (k : Int) : String :=
  let digits := toString m
  let cs := digits.toList
  let order := k + Int.ofNat cs.length - 1
  if order < -6 || order >= 21 then
    let sig := match cs with
      | h :: c :: rest => String.ofList [h, '.'] ++ String.ofList (c :: rest)
      | _ => digits
    sig ++ "e" ++ (if order >= 0 then "+" else "") ++ toString order
  else if k >= 0 then digits ++ zeros k.toNat
  else if order < 0 then "0." ++ zeros (-(order + 1)).toNat ++ digits
  else
    let point := (order + 1).toNat
    String.ofList (cs.take point) ++ "." ++ String.ofList (cs.drop point)

-- Normalize a JSON number via the rounded binary64 value, not by merely
-- rewriting its lexeme. No host floating-point operations are involved.
def normalize (s : String) : Except String String :=
  let (neg, cs) := match s.toList with
    | '-' :: rest => (true, rest)
    | rest => (false, rest)
  match parseMagnitude cs with
  | none => .error "invalid JSON number"
  | some (a, e) =>
    match convert a e with
    | none => .error ("json: cannot unmarshal number " ++ s ++ " into Go value of type float64")
    | some b =>
      let out := if b.m == 0 then "0" else
        let (m, k) := shortest b
        render m k
      .ok ((if neg then "-" else "") ++ out)

end Gron.Decimal
