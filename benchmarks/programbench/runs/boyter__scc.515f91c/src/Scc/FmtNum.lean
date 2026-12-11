import Std.Data.HashSet.Basic
namespace Scc.FmtNum

/-- Round an unsigned rational to the nearest integer, resolving exact halves to even. -/
def roundQuot (n d : Nat) : Nat :=
  let q := n / d
  let r := (n % d) * 2
  if r > d || (r == d && q % 2 == 1) then q + 1 else q

def powAt (base : Nat) (e : Int) : Nat := base ^ e.toNat

def floorOrder (base : Nat) (n d : Nat) (estimate : Int) : Int :=
  if n * powAt base (-estimate) < d * powAt base estimate then estimate - 1 else estimate

/-- Convert a nonnegative rational into binary64 with no double rounding. -/
def fromRatio (n d : Nat) : Float :=
  if n == 0 || d == 0 then 0 else
  let e := max (-1022) (floorOrder 2 n d ((n.log2 : Int) - d.log2))
  if e > 1023 then Float.ofBits 0x7ff0000000000000 else
  let k := 52 - e
  let m := roundQuot (n * powAt 2 k) (d * powAt 2 (-k))
  Float.ofBits (((e + 1022).toNat * 2^52 + m).toUInt64)

def natF (n : Nat) : Float := fromRatio n 1

def unsignedDecimal? (s : String) : Option Float := do
  let (m, e) ← match (s.toLower.splitOn "e") with
    | [m] => some (m, (0 : Int))
    | [m,e] => do
      let z ← (if e.startsWith "+" then (e.drop 1).toString else e).toInt?
      some (m, z)
    | _ => none
  let (a,b) ← match m.splitOn "." with
    | [a] => some (a, "")
    | [a,b] => some (a,b)
    | _ => none
  let n ← (a ++ b).toNat?
  let scale := e - b.length
  if n == 0 || scale < -4096 then some 0
  else if scale > 4096 then some (Float.ofBits 0x7ff0000000000000)
  else some (fromRatio (n * powAt 10 scale) (powAt 10 (-scale)))

def parse? (s : String) : Option Float :=
  let l := s.toLower
  if l == "nan" then some (Float.ofBits 0x7ff8000000000000)
  else if ["inf","+inf","infinity","+infinity"].contains l then some (Float.ofBits 0x7ff0000000000000)
  else if ["-inf","-infinity"].contains l then some (Float.ofBits 0xfff0000000000000)
  else if s.startsWith "-" then (unsignedDecimal? (s.drop 1).toString).map (fun f => -f)
  else if s.startsWith "+" then unsignedDecimal? (s.drop 1).toString
  else unsignedDecimal? s

structure Parts where
  neg : Bool
  expField : Nat
  mantissa : Nat
  up : Nat
  down : Nat
  deriving Inhabited

/-- For finite f, |f| = mantissa * (up / down); up / down is its upward ulp. -/
def parts (f : Float) : Parts :=
  let bits := f.toBits.toNat
  let e := (bits / 2^52) % 2048
  let m := bits % 2^52 + (if e == 0 then 0 else 2^52)
  let p : Int := (max 1 e : Nat) - (1075 : Int)
  ⟨bits >= 2^63, e, m, powAt 2 p, powAt 2 (-p)⟩

def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

def pad (n : Nat) (s : String) : String := zeros (n - s.length) ++ s

def placePoint (digits : String) (scale : Int) : String :=
  let pos : Int := digits.length + scale
  if scale >= 0 then digits ++ zeros scale.toNat
  else if pos <= 0 then "0." ++ zeros (-pos).toNat ++ digits
  else (digits.take pos.toNat).toString ++ "." ++ (digits.drop pos.toNat).toString

def special (b : Parts) : String :=
  if b.mantissa != 2^52 then "NaN" else if b.neg then "-Inf" else "+Inf"

def sign (p : Parts) : String := if p.neg then "-" else ""

def fixed (f : Float) (places : Nat) : String :=
  let p := parts f
  if p.expField == 2047 then special p else
  let n := roundQuot (p.mantissa * p.up * 10^places) p.down
  sign p ++ placePoint (toString n) (-(places : Int))

/-- Does q * 10^scale lie in the rounding interval of the given nonzero binary64? -/
def inInterval (p : Parts) (q : Nat) (scale : Int) : Bool :=
  let shortLower := p.mantissa == 2^52 && p.expField > 1
  let low := 4 * p.mantissa - (if shortLower then 1 else 2)
  let hi := 4 * p.mantissa + 2
  let a := 4 * q * powAt 10 scale * p.down
  let b := p.up * powAt 10 (-scale)
  if p.mantissa % 2 == 0 then low*b <= a && a <= hi*b
  else low*b < a && a < hi*b

def chooseDecimal (p : Parts) (scale : Int) : Nat → Nat × Int
  | 0 => (roundQuot (p.mantissa * p.up * powAt 10 (-scale)) (p.down * powAt 10 scale), scale)
  | fuel+1 =>
    let q := roundQuot (p.mantissa * p.up * powAt 10 (-scale)) (p.down * powAt 10 scale)
    if inInterval p q scale then (q, scale)
    else if inInterval p (q+1) scale then (q+1, scale)
    else if inInterval p (q-1) scale then (q-1, scale)
    else chooseDecimal p (scale-1) fuel

def trimDecimal (q : Nat) (scale : Int) : Nat → Nat × Int
  | 0 => (q, scale)
  | n+1 => if q > 0 && q % 10 == 0 then trimDecimal (q/10) (scale+1) n else (q,scale)

def exponent (e : Int) (width : Nat) : String :=
  (if e < 0 then "e-" else "e+") ++ pad width (toString e.natAbs)

/-- Shortest round-trip decimal with JSON or YAML exponent conventions. -/
def shortest (f : Float) (yaml : Bool := false) : String :=
  let p := parts f
  if p.expField == 2047 then special p
  else if p.mantissa == 0 then sign p ++ "0" else
  let n := p.mantissa * p.up
  let ord := floorOrder 10 n p.down (((toString n).length : Int) - (toString p.down).length)
  let (q,k) := chooseDecimal p ord 17
  let (q,k) := trimDecimal q k 18
  let ds := toString q
  let o : Int := (ds.length : Int) + k - 1
  let sci := if yaml then o < -4 || o >= 6 else o < -6 || o >= 21
  sign p ++ (if sci then placePoint ds (1 - (ds.length : Int)) ++ exponent o (if yaml then 2 else 1)
             else placePoint ds k)

def commas (s : String) : String :=
  let us := if s.startsWith "-" then (s.drop 1).toString else s
  (if s.startsWith "-" then "-" else "") ++ String.ofList ((us.toList.zipIdx).flatMap fun (c,i) =>
    if i > 0 && (us.length - i) % 3 == 0 then [',', c] else [c])

end Scc.FmtNum

