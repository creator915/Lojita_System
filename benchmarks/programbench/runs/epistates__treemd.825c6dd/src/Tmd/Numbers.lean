import Std
namespace Tmd.Numbers

-- A nonzero finite magnitude is m * 2^e, with a 53-bit significand
-- (possibly shorter at the subnormal exponent -1074).
private inductive B64 where
  | nan
  | inf (neg : Bool)
  | finite (neg : Bool) (m : Nat) (e : Int)
  deriving Repr, BEq

private def zero (neg : Bool) : B64 := .finite neg 0 0

private def hidden : Nat := 4503599627370496

-- Compare n/d with 2^p without a floating-point logarithm.
private def belowPow2 (n d : Nat) (p : Int) : Bool :=
  match p with
  | .ofNat k => n < (d <<< k)
  | .negSucc k => (n <<< (k + 1)) < d

private def roundQuot (n d : Nat) (sticky : Bool) : Nat :=
  if d == 1 then n else
    let q := n / d
    let twice := 2 * (n % d)
    if twice > d || (twice == d && (sticky || q % 2 == 1)) then q + 1 else q

-- One rounding step for n/d * 2^shift. d must be positive. A sticky
-- bit is used only by the decimal scanner, at an exact rounding midpoint.
private def quantize (neg : Bool) (n d : Nat) (shift : Int) (sticky := false) : B64 :=
  if n == 0 then zero neg else
    let p := (n.log2 : Int) - (d.log2 : Int)
    let top := shift + (if d != 1 && belowPow2 n d p then p - 1 else p)
    if top > 1023 then .inf neg else
    if top < -1075 then zero neg else
      let e := max (-1074 : Int) (top - 52)
      let m := match shift - e with
        | .ofNat k => roundQuot (n <<< k) d sticky
        | .negSucc k => roundQuot n (d <<< (k + 1)) sticky
      if m == 0 then zero neg else
      if m == 2 * hidden then
        if e == 971 then .inf neg else .finite neg hidden (e + 1)
      else .finite neg m e

private structure Mant where
  coeff : Nat := 0
  kept : Nat := 0
  dropped : Nat := 0
  places : Nat := 0
  sticky : Bool := false
  seen : Bool := false

-- A binary64 midpoint is an integer (at most 309 digits), or has
-- decimal coefficient at most (2^54 - 1) * 5^1075 (< 10^768).
-- Thus no midpoint lies strictly inside an 800-significant-digit
-- prefix cell. Only equality at its lower end needs the sticky bit.
private def mantDigit (m : Mant) (dot : Bool) (digit : Nat) : Mant :=
  let places := if dot then m.places + 1 else m.places
  if m.kept == 0 && digit == 0 then
    { m with places, seen := true }
  else if m.kept < 800 then
    { m with coeff := m.coeff * 10 + digit, kept := m.kept + 1, places, seen := true }
  else
    { m with dropped := m.dropped + 1, sticky := m.sticky || digit != 0, places }

private def decimalValue (neg : Bool) (m : Mant) (exp : Int) : B64 :=
  if m.kept == 0 then zero neg else
    let p := exp + (m.dropped : Int) - (m.places : Int)
    let top := p + (m.kept : Int) - 1
    if top > 308 then .inf neg else
    if top < -324 then zero neg else
      match p with
      | .ofNat 0 => quantize neg m.coeff 1 0 m.sticky
      | .ofNat k => quantize neg (m.coeff * 5^k) 1 (k : Int) m.sticky
      | .negSucc k => quantize neg m.coeff (5^(k + 1)) p m.sticky

private inductive Scan where
  | start
  | mant (neg dot : Bool) (m : Mant)
  | expStart (neg : Bool) (m : Mant)
  | exponent (neg expNeg : Bool) (m : Mant) (cap value : Nat) (seen : Bool)
  | bad

private def scanMant (neg dot : Bool) (m : Mant) (c : Char) : Scan :=
  if c.isDigit then .mant neg dot (mantDigit m dot (c.toNat - 48))
  else if c == '.' && !dot then .mant neg true m
  else if (c == 'e' || c == 'E') && m.seen then .expStart neg m
  else .bad

private def scanChar : Scan → Char → Scan
  | .start, c =>
    if c == '-' || c == '+' then .mant (c == '-') false {}
    else scanMant false false {} c
  | .mant neg dot m, c => scanMant neg dot m c
  | .expStart neg m, c =>
    -- Saturate *after* allowing for cancellation with a long mantissa.
    let cap := m.places + m.dropped + 2048
    if c == '-' || c == '+' then .exponent neg (c == '-') m cap 0 false
    else if c.isDigit then .exponent neg false m cap (c.toNat - 48) true
    else .bad
  | .exponent neg s m cap v _, c =>
    if c.isDigit then
      .exponent neg s m cap (if v == cap then cap else min cap (v * 10 + (c.toNat - 48))) true
    else .bad
  | .bad, _ => .bad

private def parse (literal : String) : Option B64 :=
  match literal.foldl scanChar .start with
  | .mant neg _ m => if m.seen then some (decimalValue neg m 0) else none
  | .exponent neg s m _ v true => some (decimalValue neg m (if s then -(v : Int) else (v : Int)))
  | _ =>
    match literal with
    | "NaN" | "nan" | "-NaN" | "-nan" | "+NaN" | "+nan" => some .nan
    | "inf" | "+inf" | "Infinity" | "+Infinity" => some (.inf false)
    | "-inf" | "-Infinity" => some (.inf true)
    | _ => none

private def negate : B64 → B64
  | .nan => .nan
  | .inf neg => .inf (!neg)
  | .finite neg m e => .finite (!neg) m e

-- Align two dyadics to an exact common unit; also used by remainder.
private def align (a : Nat) (ae : Int) (b : Nat) (be : Int) : Nat × Nat × Int :=
  if ae ≤ be then (a, b <<< (be - ae).toNat, ae)
  else (a <<< (ae - be).toNat, b, be)

private def add : B64 → B64 → B64
  | .nan, _ | _, .nan => .nan
  | .inf u, .inf v => if u == v then .inf u else .nan
  | .inf u, _ => .inf u
  | _, .inf v => .inf v
  | .finite u a ae, .finite v b be =>
    if a == 0 then (if b == 0 then zero (u && v) else .finite v b be)
    else if b == 0 then .finite u a ae
    else
      let (x,y,e) := align a ae b be
      if u == v then quantize u (x + y) 1 e
      else if x > y then quantize u (x - y) 1 e
      else if y > x then quantize v (y - x) 1 e
      else zero false

private def mul : B64 → B64 → B64
  | .nan, _ | _, .nan => .nan
  | .inf u, .inf v => .inf (u != v)
  | .inf u, .finite v m _ | .finite v m _, .inf u =>
    if m == 0 then .nan else .inf (u != v)
  | .finite u a ae, .finite v b be => quantize (u != v) (a * b) 1 (ae + be)

-- Division by a finite zero is checked at the language boundary.
private def div : B64 → B64 → B64
  | .nan, _ | _, .nan | .inf _, .inf _ => .nan
  | .inf u, .finite v _ _ => .inf (u != v)
  | .finite u _ _, .inf v => zero (u != v)
  | .finite u a ae, .finite v b be => quantize (u != v) a b (ae - be)

private def rem : B64 → B64 → B64
  | .nan, _ | _, .nan | .inf _, _ => .nan
  | a, .inf _ => a
  | .finite u a ae, .finite _ b be =>
    let (x,y,e) := align a ae b be
    quantize u (x % y) 1 e

private def isZero : B64 → Bool
  | .finite _ m _ => m == 0
  | _ => false

-- A shortest decimal is n * 10^p. Keep both nearest choices on a
-- decimal-output tie: JSON takes the even last digit, plain takes
-- the candidate of larger magnitude (Rust shortest Display).
private structure Digits where
  json : Nat
  plain : Nat
  power : Int

private def atBoth (n rest den : Nat) (p : Int) : Digits :=
  if 2 * rest < den then ⟨n,n,p⟩
  else if 2 * rest > den then ⟨n+1,n+1,p⟩
  else ⟨n + n % 2,n+1,p⟩

-- Test adjacent multiples of the current decimal place against the
-- exact lower and upper half-ULPs. Inspecting *both* matters at powers
-- of two, where the rounding interval can be asymmetric.
private def emitDigits (den : Nat) (closed : Bool)
    (fuel numer low high acc : Nat) (p : Int) : Digits :=
  let n := acc * 10 + numer / den
  match fuel with
  | 0 => ⟨n,n,p⟩ -- at this scale the input dyadic is an exact integer
  | f + 1 =>
    let rest := numer % den
    let down := rest < low || (closed && rest == low)
    let up := den - rest < high || (closed && den - rest == high)
    if down && up then atBoth n rest den p
    else if down then ⟨n,n,p⟩
    else if up then ⟨n+1,n+1,p⟩
    else emitDigits den closed f (10 * rest) (10 * low) (10 * high) n (p - 1)

private def shortest (m : Nat) (e : Int) : Digits :=
  -- 30103/100000 approximates log10(2); throughout binary64 this
  -- gives a decade estimate off by at most one. Correct it exactly.
  let top := e + (m.log2 : Int)
  let k := top * 30103 / 100000
  -- Unit = 2^(e-2) / 10^k. In this unit the value is 4*m and
  -- the two rounding margins are (1 or 2) and 2.
  let a := ((1 : Nat) <<< (e - 2).toNat) * 10^(-k).toNat
  let b := ((1 : Nat) <<< (2 - e).toNat) * 10^k.toNat
  let v := 4 * m * a
  let (unit, den, p) :=
    if v < b then (10 * a, b, k - 1)
    else if 10 * b ≤ v then (a, 10 * b, k + 1)
    else (a, b, k)
  let low := if m == hidden && e > -1074 then unit else 2 * unit
  -- p <= min e 0 guarantees m * 2^e / 10^p is integral, a total
  -- stopping bound. In fact a candidate is found within 17 digits.
  emitDigits den (m % 2 == 0) (p - min e 0).toNat
    (4 * m * unit) low (2 * unit) 0 p

private def zeros (n : Nat) := String.ofList (List.replicate n '0')

private def dotAt (s : String) (n : Nat) : String :=
  (s.take n).toString ++ "." ++ (s.drop n).toString

private def decimalText (n : Nat) (power : Int) (json : Bool) : String :=
  -- A trailing zero would have fit at the preceding (coarser)
  -- scale. Only the first digit can carry into a fresh decade.
  let (coeff, p) := if n == 10 then (1, power + 1) else (n, power)
  let s := toString coeff
  let point := (s.length : Int) + p
  let k := point - 1
  if json && (k < -5 || k > 15) then
    let mant := if s.length == 1 then s else dotAt s 1
    mant ++ (if k < 0 then "e" else "e+") ++ toString k
  else if point ≤ 0 then "0." ++ zeros (-point).toNat ++ s
  else if p ≥ 0 then s ++ zeros p.toNat ++ (if json then ".0" else "")
  else dotAt s point.toNat

private def integral? (m : Nat) (e : Int) : Option Nat :=
  match e with
  | .ofNat k => some (m <<< k)
  | .negSucc k =>
    if k ≥ 52 then none else
      let v := m >>> (k + 1)
      if v <<< (k + 1) == m then some v else none

private def render : B64 → String × String
  | .nan => ("NaN","null")
  | .inf neg => (if neg then "-inf" else "inf", "null")
  | .finite neg m e =>
    if m == 0 then ("0", if neg then "-0.0" else "0.0") else
      let sign := if neg then "-" else ""
      match integral? m e with
      | some n =>
        let plain := sign ++ toString (min n (if neg then 9223372036854775808 else 9223372036854775807))
        -- All integral floats below 10^16 print their exact integer
        -- digits in JSON's fixed range; no interval search is needed.
        if n < 10000000000000000 then (plain, plain ++ ".0")
        else
          let d := shortest m e
          (plain, sign ++ decimalText d.json d.power true)
      | none =>
        let d := shortest m e
        (sign ++ decimalText d.plain d.power false, sign ++ decimalText d.json d.power true)

/-- Parse a binary64 literal and render its TQL plain and JSON forms.
    Ill-formed literals use the non-number forms (NaN, null). -/
def format (literal : String) : String × String :=
  render ((parse literal).getD .nan)

/-- Round both operands to binary64 before applying the TQL operator.
    Remainder uses a quotient truncated toward zero (not IEEE remainder). -/
def arithmetic (op a b : String) : Except String (String × String) :=
  match parse a, parse b with
  | some x, some y =>
    if (op == "/" || op == "%") && isZero y then .error "error: Division by zero\n\n"
    else match op with
      | "+" => .ok (render (add x y))
      | "-" => .ok (render (add x (negate y)))
      | "*" => .ok (render (mul x y))
      | "/" => .ok (render (div x y))
      | "%" => .ok (render (rem x y))
      | _ => .error "error: Unknown arithmetic operator\n\n"
  | _, _ => .error "error: Invalid numeric literal\n\n"

end Tmd.Numbers

