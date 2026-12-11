import LojitaCtx.Posix.Types
namespace Hush.Number

def nearest (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2*r > d || (2*r == d && q % 2 == 1) then q+1 else q

def scaled (base n d : Nat) (p : Int) : Nat × Nat :=
  if p < 0 then (n,d*base^p.natAbs) else (n*base^p.natAbs,d)

def ratioBits (n d : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let e0 : Int := Int.ofNat n.log2 - Int.ofNat d.log2
  let (a,b) := scaled 2 n d (-e0)
  let e := if a < b then e0-1 else e0
  if e > 1023 then return 2047*2^52
  let (a,b) := scaled 2 n d (52 - max (-1022) e)
  let m := nearest a b
  if m < 2^52 then return m
  return (e+1022).toNat*2^52 + m

def parse (s : String) : Float := Id.run do
  let neg := s.startsWith "-"
  let s := if neg || s.startsWith "+" then (s.drop 1).toString else s
  if s.toLower == "inf" || s.toLower == "infinity" then return (if neg then -1.0 else 1.0) / 0.0
  let expDigits := s.toLower.splitOn "e"
  let fp := (expDigits.headD "0").splitOn "."
  let frac := fp[1]?.getD ""
  let m := ((fp.headD "0" ++ frac).toNat?).getD 0
  let expStr := (expDigits[1]?.getD "0").dropPrefix "+"
  let e := (expStr.toString.toInt?).getD 0 - Int.ofNat frac.length
  let bits := if m == 0 then 0 else if e > 400 then 2047*2^52 else if e < -8192 then 0 else
    let (a,b) := scaled 10 m 1 e
    ratioBits a b
  return Float.ofBits (UInt64.ofNat ((if neg then 2^63 else 0) + bits))

def digits (n d bits : Nat) (e : Int) : Nat × Int := Id.run do
  for prec in List.range 18 do
    let p := e - prec
    let (a,b) := scaled 10 n d (-p)
    let m := nearest a b
    let (v,w) := scaled 10 m 1 p
    if ratioBits v w == bits then return (m,p)
  return (0,0)

def zeros (n : Nat) := String.ofList (List.replicate n '0')
def format (f : Float) (rustDebug := true) : String := Id.run do
  let raw := f.toBits.toNat
  let sign := if raw ≥ 2^63 then "-" else ""
  let bits := raw % 2^63
  if bits == 0 then return sign ++ (if rustDebug then "0.0" else "0")
  let x := bits / 2^52
  let m := bits % 2^52
  if x == 2047 then return if m == 0 then sign ++ "inf" else "NaN"
  let (n,d) := scaled 2 ((if x == 0 then 0 else 2^52) + m) 1 ((Int.ofNat (max 1 x)) - 1075)
  let e0 := Int.ofNat (toString n).length - Int.ofNat (toString d).length
  let (a,b) := scaled 10 n d (-e0)
  let (sig,pow) := digits n d bits (if a < b then e0-1 else e0)
  let rawds := toString sig
  let ds := (rawds.dropEndWhile (· == '0')).toString
  let e := pow + Int.ofNat rawds.length - 1
  if rustDebug && (e < -4 || e ≥ 16) then
    let tail := (ds.drop 1).toString
    return sign ++ (ds.take 1).toString ++ (if tail.isEmpty then "" else "." ++ tail) ++ "e" ++ toString e
  if e < 0 then return sign ++ "0." ++ zeros (e.natAbs-1) ++ ds
  let k := e.toNat+1
  if k ≥ ds.length then return sign ++ ds ++ zeros (k-ds.length) ++ (if rustDebug then ".0" else "")
  return sign ++ (ds.take k).toString ++ "." ++ (ds.drop k).toString

end Hush.Number
