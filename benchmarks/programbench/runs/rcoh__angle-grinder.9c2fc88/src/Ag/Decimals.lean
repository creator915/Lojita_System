import LojitaCtx.Posix.Types
namespace Ag.Decimals

/- Decimal conversion uses the exact significand and exponent, not a
   low-precision Float → String conversion followed by trimming. -/
private structure Binary where
  neg : Bool
  field : Nat
  frac : Nat

private def unpack (f : Float) : Binary :=
  let b := f.toBits.toNat
  ⟨b / 2^63 != 0, b / 2^52 % 2048, b % 2^52⟩

private def sig (b : Binary) :=
  b.frac + (if b.field == 0 then 0 else 2^52)

private def coeff (b : Binary) := max 1 b.field

private def signed (b : Binary) (s : String) := if b.neg then "-" ++ s else s

private def nearest (n d : Nat) :=
  let q := n / d
  let twice := 2 * (n % d)
  if d < twice || (d == twice && q % 2 == 1) then q+1 else q

def fixed2 (f : Float) : String :=
  let b := unpack f
  if b.field == 2047 then
    if b.frac == 0 then signed b "inf" else "NaN"
  else
    let n := nearest (sig b * 100 * 2^(coeff b - 1075)) (2^(1075 - coeff b))
    signed b (toString (n / 100) ++ "." ++ (if n % 100 < 10 then "0" else "") ++ toString (n % 100))

/- Search decimal grids in order of increasing precision.  At most 17
   significant digits are necessary for a binary64. Both neighbors are
   considered because normal powers of two have asymmetric intervals. -/
private def shortest (inclusive : Bool) (d : Nat) :
    Nat → Nat → Nat → Nat → Int → Nat × Int
  | 0, _, mid, _, e => (nearest mid d, e)
  | fuel+1, lo, mid, hi, e =>
    let q := mid / d
    let good := fun (n : Nat) =>
      let t := n*d
      if inclusive then decide (lo ≤ t ∧ t ≤ hi) else decide (lo < t ∧ t < hi)
    if good q then
      (if good (q+1) then nearest mid d else q, e)
    else if good (q+1) then (q+1, e)
    else shortest inclusive d fuel (lo*10) (mid*10) (hi*10) (e-1)

private def digits (b : Binary) : Nat × Int :=
  let m := sig b
  let u := 2^(coeff b - 1077)
  let den := 2^(1077 - coeff b)
  let mid := 4*m*u
  let gap := if b.field > 1 && b.frac == 0 then 1 else 2
  let lo := (4*m-gap)*u
  let hi := (4*m+2)*u
  let k : Int := Int.ofNat (toString mid).length - Int.ofNat (toString den).length
  let d := den * 10^k.toNat
  let fac := 10^(-k).toNat
  let adjust := mid*fac < d
  let fac := if adjust then fac*10 else fac
  shortest (m % 2 == 0) d 17 (lo*fac) (mid*fac) (hi*fac) (if adjust then k-1 else k)

private def zeros (n : Nat) := String.ofList (List.replicate n '0')

private def decimal (n : Nat) (e : Int) : String :=
  let s := toString n
  let kk : Int := Int.ofNat s.length + e
  let ds := String.ofList ((s.toList.reverse.dropWhile (· == '0')).reverse)
  if 0 < kk && kk ≤ 16 then
    if ds.length ≤ kk.toNat then ds ++ zeros (kk.toNat - ds.length) ++ ".0"
    else (ds.take kk.toNat).toString ++ "." ++ (ds.drop kk.toNat).toString
  else if -5 < kk && kk ≤ 0 then
    "0." ++ zeros (-kk).toNat ++ ds
  else
    let mant := if ds.length == 1 then ds else
      (ds.take 1).toString ++ "." ++ (ds.drop 1).toString
    mant ++ "e" ++ toString (kk-1)

def jsonFloat (f : Float) : String :=
  let b := unpack f
  if b.field == 2047 then "null"
  else if sig b == 0 then signed b "0.0"
  else
    let (n, e) := digits b
    signed b (decimal n e)


def displayFloat (f : Float) : String :=
  let b := unpack f
  if b.field == 2047 then if b.frac == 0 then signed b "inf" else "NaN"
  else if sig b == 0 then signed b "0" else
  let (n,e) := digits b
  let raw := toString n
  let ds := (raw.dropEndWhile (· == '0')).toString
  let k := (Int.ofNat raw.length + e)
  let s := if k ≤ 0 then "0." ++ zeros (-k).toNat ++ ds
    else if k.toNat ≥ ds.length then ds ++ zeros (k.toNat-ds.length)
    else (ds.take k.toNat).toString ++ "." ++ (ds.drop k.toNat).toString
  signed b s

end Ag.Decimals
