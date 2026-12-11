import Std
namespace Q.Numbers

private def hidden : Nat := 2 ^ 52
private def signBit : Nat := 2 ^ 63
private def infBits : Nat := 2047 * hidden

private def asFloat (b : Nat) : Float := Float.ofBits (UInt64.ofNat b)

/-- Scale a numerator or denominator, never rounding. -/
private def scale (base p q : Nat) (k : Int) : Nat × Nat :=
  if k < 0 then (p, q * base ^ (-k).toNat)
  else (p * base ^ k.toNat, q)

private def nearest (p q : Nat) (even : Bool) : Nat :=
  let a := p / q
  let r := 2 * (p % q)
  if r > q || (r == q && (!even || a % 2 == 1)) then a + 1 else a

-- Round directly to the binary grid, including the subnormal interval.
-- Adding the significand to the exponent field handles carries into
-- the next binade, up to and including +Infinity.
private def fromRatio (p q : Nat) : Float :=
  if p == 0 then asFloat 0 else
  let k := Int.ofNat p.log2 - Int.ofNat q.log2
  if k > 1024 then asFloat infBits else
  if k < -1075 then asFloat 0 else
  let (a, b) := scale 2 p q (-k)
  let e := max (-1022) (if a < b then k - 1 else k)
  if e > 1023 then asFloat infBits else
  let (m, d) := scale 2 p q (52 - e)
  asFloat ((e + 1022).toNat * hidden + nearest m d true)

private def mantissa (bits : Nat) : Nat :=
  if bits < hidden then bits else bits % hidden + hidden

private def shift (bits : Nat) : Int :=
  Int.ofNat (max 1 (bits / hidden)) - 1075

def truncInt (n : Float) : Int :=
  let raw := n.toBits.toNat
  let bits := raw % signBit
  if bits >= infBits then 0 else
  let (a, b) := scale 2 (mantissa bits) 1 (shift bits)
  let i := Int.ofNat (a / b)
  if raw >= signBit then -i else i

private def ws (c : Char) : Bool :=
  let x := c.toNat
  (9 <= x && x <= 13) || x == 32 || x == 160 || x == 0x1680 ||
    (0x2000 <= x && x <= 0x200a) || x == 0x2028 || x == 0x2029 ||
    x == 0x202f || x == 0x205f || x == 0x3000 || x == 0xfeff

private def trim (s : String) : List Char :=
  ((s.toList.dropWhile ws).reverse.dropWhile ws).reverse

private def digit (c : Char) : Nat :=
  if '0' <= c && c <= '9' then c.toNat - 48
  else if 'a' <= c && c <= 'z' then c.toNat - 87
  else if 'A' <= c && c <= 'Z' then c.toNat - 55
  else 36

private def readNat (base : Nat) (cs : List Char) : Option Nat :=
  if cs.isEmpty then none else
  cs.foldlM (fun v c =>
    let d := digit c
    if d < base then some (base * v + d) else none) 0

private def withoutSign : List Char → Bool × List Char
  | '-' :: cs => (true, cs)
  | '+' :: cs => (false, cs)
  | cs => (false, cs)

private def prefixed : List Char → Option (Nat × List Char)
  | '0' :: c :: cs =>
    if c == 'x' || c == 'X' then some (16, cs)
    else if c == 'o' || c == 'O' then some (8, cs)
    else if c == 'b' || c == 'B' then some (2, cs)
    else none
  | _ => none

def parseBig (s : String) : Option Int := do
  let cs := trim s
  if cs.isEmpty then return 0
  if let some (b, ds) := prefixed cs then
    return Int.ofNat (← readNat b ds)
  let (neg, ds) := withoutSign cs
  let v := Int.ofNat (← readNat 10 ds)
  return if neg then -v else v

private def expPart (cs : List Char) (cap : Nat) : Option Int := do
  if cs.isEmpty then return 0
  let e :: tail := cs | none
  guard (e == 'e' || e == 'E')
  let (neg, ds) := withoutSign tail
  guard (!ds.isEmpty && ds.all Char.isDigit)
  let k := Int.ofNat (ds.foldl (fun v c => min cap (v * 10 + digit c)) 0)
  return if neg then -k else k

private def decimal (cs : List Char) : Option Float := do
  if cs == "Infinity".toList then return asFloat infBits
  let whole := cs.takeWhile Char.isDigit
  let (frac, tail) := match cs.drop whole.length with
    | '.' :: rest => (rest.takeWhile Char.isDigit, rest.dropWhile Char.isDigit)
    | rest => ([], rest)
  guard (!whole.isEmpty || !frac.isEmpty)
  let ex ← expPart tail (cs.length + 400)
  let k := ex - Int.ofNat frac.length
  let sig := (whole ++ frac).dropWhile (· == '0')
  let order := k + Int.ofNat sig.length
  if sig.isEmpty || order < -323 then return asFloat 0
  if order > 309 then return asFloat infBits
  let (p, q) := scale 10 (← readNat 10 sig) 1 k
  return fromRatio p q

private def parseValue (cs : List Char) : Option Float := do
  if cs.isEmpty then return asFloat 0
  if let some (b, ds) := prefixed cs then
    return fromRatio (← readNat b ds) 1
  let (neg, ds) := withoutSign cs
  let f ← decimal ds
  return if neg then asFloat (f.toBits.toNat + signBit) else f

def parseNum (s : String) : Float :=
  (parseValue (trim s)).getD (asFloat (infBits + hidden / 2))

private def digitsAux (base : Nat) : Nat → Nat → List Char → List Char
  | 0, _, ds => ds
  | fuel + 1, v, ds =>
    let d := v % base
    let acc := Char.ofNat (if d < 10 then d + 48 else d + 87) :: ds
    if v < base then acc else digitsAux base fuel (v / base) acc

private def digits (v base : Nat) : String :=
  if base == 10 then toString v
  else String.ofList (digitsAux base (v.log2 + 1) v [])

def radix (i : Int) (base : Nat) : String :=
  if base < 2 || base > 36 then "RangeError"
  else (if i < 0 then "-" else "") ++ digits i.natAbs base

private def zeros (k : Nat) : String :=
  String.ofList (List.replicate k '0')

-- Normalized positive value p/q in [1, base), with one binary ulp = u/q.
private structure Normal where
  k : Int
  p : Nat
  q : Nat
  u : Nat

private def normalize (bits base : Nat) : Normal :=
  let (u, q) := scale 2 1 1 (shift bits)
  let m := mantissa bits
  let k := Int.ofNat (digits (m * u) base).length - Int.ofNat (digits q base).length
  let (v, d) := scale base u q (-k)
  let a := m * v
  if a < d then ⟨k - 1, a * base, d, v * base⟩ else ⟨k, a, d, v⟩

-- The two rounding midpoints are open for odd significands, closed
-- for even ones. At a normal power of two the lower spacing may halve.
private def choose (base q low : Nat) (even : Bool) : Nat → Nat → Nat → Nat
  | 0, p, _ => nearest p q true
  | fuel + 1, p, u =>
    let r := p % q
    let down := 4 * r < low * u || (even && 4 * r == low * u)
    let up := 4 * (q - r) < 2 * u || (even && 4 * (q - r) == 2 * u)
    if down && up then nearest p q true
    else if down then p / q
    else if up then p / q + 1
    else choose base q low even fuel (p * base) (u * base)

/-- Significant digits and exponent of the leading digit. -/
private def shortest (bits base : Nat) : String × Int :=
  if bits == 0 then ("0", 0) else
  let v := normalize bits base
  let low := if bits > hidden && bits % hidden == 0 then 1 else 2
  -- At most 54 digits are necessary even for radix two.
  let s := choose base v.q low (bits % 2 == 0) 54 v.p v.u
  if s == base then ("1", v.k + 1) else (digits s base, v.k)

private def significant (bits count : Nat) : String × Int :=
  if bits == 0 then (zeros count, 0) else
  let v := normalize bits 10
  let a := nearest (v.p * 10 ^ (count - 1)) v.q false
  if a >= 10 ^ count then (digits (a / 10) 10, v.k + 1)
  else (digits a 10, v.k)

private def point (ds : String) (pos : Int) : String :=
  if pos <= 0 then "0." ++ zeros (-pos).toNat ++ ds
  else if pos.toNat >= ds.length then ds ++ zeros (pos.toNat - ds.length)
  else (ds.take pos.toNat).toString ++ "." ++ (ds.drop pos.toNat).toString

private def exponential (ds : String) (k : Int) : String :=
  point ds 1 ++ (if k < 0 then "e" else "e+") ++ toString k

private def fixed (bits count : Nat) : String :=
  let (a, b) := scale 2 (mantissa bits) 1 (shift bits)
  let ds := digits (nearest (a * 10 ^ count) b false) 10
  point ds (Int.ofNat ds.length - Int.ofNat count)

private def standard (bits base : Nat) : String :=
  if bits == 0 then "0" else
  let (a, b) := scale 2 (mantissa bits) 1 (shift bits)
  if (base != 10 || bits < 1076 * hidden) && a % b == 0 then digits (a / b) base
  else
    let (ds, k) := shortest bits base
    if base == 10 && (k < -6 || k >= 21) then exponential ds k else point ds (k + 1)

private def signed (raw : Nat) (f : Nat → String) : String :=
  let bits := raw % signBit
  if bits > infBits then "NaN" else
  let sign := if raw > signBit then "-" else ""
  sign ++ (if bits == infBits then "Infinity" else f bits)

def showNum (n : Float) : String :=
  signed n.toBits.toNat (standard · 10)

/-- Absent precision denotes an omitted argument. The caller can turn
    the RangeError marker for out-of-domain arguments into an exception. -/
def numMethod (name : String) (n : Float) (prec : Option Int) : String :=
  let raw := n.toBits.toNat
  let i := prec.getD 0
  if name == "toFixed" then
    if i < 0 || i > 100 then "RangeError"
    else signed raw fun bits =>
      if bits >= (1.0e21 : Float).toBits.toNat then standard bits 10
      else fixed bits i.toNat
  else if name == "toExponential" then
    if raw % signBit >= infBits then showNum n
    else if i < 0 || i > 100 then "RangeError"
    else signed raw fun bits =>
      let (ds, k) := if prec.isNone then shortest bits 10 else significant bits (i.toNat + 1)
      exponential ds k
  else if name == "toPrecision" then
    if prec.isNone || raw % signBit >= infBits then showNum n
    else if i < 1 || i > 100 then "RangeError"
    else signed raw fun bits =>
      let (ds, k) := significant bits i.toNat
      if k < -6 || k >= i then exponential ds k else point ds (k + 1)
  else if name == "toString" then
    let base := prec.getD 10
    if base < 2 || base > 36 then "RangeError"
    else signed raw (standard · base.toNat)
  else showNum n

end Q.Numbers
