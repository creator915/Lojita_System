import LojitaCtx.Posix.Types
namespace Pastel.Core

structure Color where
  h : Float
  s : Float
  l : Float
  a : Float := 1
  deriving Inhabited, Repr

def outerSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 <= n && n <= 13) || n == 32 || n == 133 || n == 160 || n == 5760 ||
    (8192 <= n && n <= 8202) || n == 8232 || n == 8233 || n == 8239 ||
    n == 8287 || n == 12288

def trimInput (s : String) : String := ((s.dropWhile outerSpace).dropEndWhile outerSpace).toString

abbrev Triple := Float × Float × Float

def fl (n : Nat) : Float := Float.ofScientific n false 0
def clamp (x : Float) : Float := if x.isNaN then 1 else max 0 (min 1 x)
def wrap (x : Float) : Float :=
  if x.isInf || x.isNaN then 0/0 else if x == 360 then 360 else
  let u := x.abs
  let r := if u < 360 then u else if u < 4503599627370496 then
      fl (u.toUInt64.toNat % 360) + (u-u.floor)
    else
      let bits := u.toBits.toNat
      fl (((bits % (2^52) + 2^52) * 2^(bits / (2^52) - 1075)) % 360)
  let t := (if x < 0 then -r else r) + 360
  t - 360 * (t/360).floor
def hsl (h s l : Float) (a : Float := 1) : Color :=
  ⟨wrap h, clamp s, clamp l, clamp a⟩

def fromRGB (red green blue : Float) (alpha : Float := 1) : Color :=
  let r := clamp red
  let g := clamp green
  let b := clamp blue
  let hi := max r (max g b)
  let lo := min r (min g b)
  let d := hi - lo
  let l := (hi + lo) / 2
  if d == 0 then hsl 0 0 l alpha else
    let h := if hi == r then (g-b)/d else if hi == g then (b-r)/d+2 else (r-g)/d+4
    let s := d / (1 - (2*l-1).abs)
    hsl (h*60) s l alpha

def rgb (c : Color) : Triple :=
  let chroma := (1 - (2*c.l-1).abs)*c.s
  let h := c.h / 60
  let x := chroma * (1 - (h - 2*(h/2).floor - 1).abs)
  let (r,g,b) : Triple :=
    if h < 1 then (chroma,x,0) else if h < 2 then (x,chroma,0) else
    if h < 3 then (0,chroma,x) else if h < 4 then (0,x,chroma) else
    if h < 5 then (x,0,chroma) else (chroma,0,x)
  let m := c.l - chroma/2
  (clamp (r+m), clamp (g+m), clamp (b+m))

def byte (x : Float) : Nat := ((clamp x * 255).round.toUInt64).toNat
def fromBytes (r g b : Nat) (a : Float := 1) : Color :=
  let r := fl (min r 255)
  let g := fl (min g 255)
  let b := fl (min b 255)
  let hi := max r (max g b)
  let lo := min r (min g b)
  let d := hi - lo
  let l := (hi+lo)/510
  if d == 0 then hsl 0 0 l a else
    let delta := d/255
    let h := if hi == r then
        let z := ((g/255)-(b/255))/delta + 6
        z - 6*(z/6).floor
      else if hi == g then ((b/255)-(r/255))/delta+2 else ((r/255)-(g/255))/delta+4
    hsl (60*h) (delta/(1 - (2*l-1).abs)) l a

private def digitsNat (s : String) : Option Nat := do
  guard (!s.isEmpty && s.toList.all Char.isDigit)
  s.toNat?

private def signBody (s : String) : Bool × String :=
  if s.startsWith "-" then (true, (s.drop 1).toString)
  else if s.startsWith "+" then (false, (s.drop 1).toString)
  else (false, s)

-- Combine the decimal point and exponent before converting to Float: e.g.
-- 4.94e-324 has a nonzero value even though 10^(-324) by itself underflows.
def number (s : String) : Option Float := do
  let s := s.toLower
  let (m,e) ← match s.splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m,expo] => do
      let (neg,d) := signBody expo
      let n ← digitsNat d
      pure (m, if neg then -(Int.ofNat n) else Int.ofNat n)
    | _ => none
  let (neg,m) := signBody m
  let (digits,places) ← match m.splitOn "." with
    | [i] => some (i, 0)
    | [i,f] => some (i ++ f, f.length)
    | _ => none
  let n ← digitsNat digits
  let power := e - Int.ofNat places
  let mag : Float := if n == 0 then 0 else if power > 308 then 1 / 0
    else if power < 0 && power.natAbs > digits.length + 324 then 0
    else Float.ofScientific n (power < 0) power.natAbs
  return if neg then -mag else mag

def fixed (prec : Nat) (x : Float) : String :=
  if x.isNaN then "NaN" else if x.isInf then (if x < 0 then "-inf" else "inf") else
  let bits := x.toBits.toNat
  let e := bits / 2^52 % 2048
  let mant := (if e == 0 then 0 else 2^52) + bits % 2^52
  let num := mant * 10^prec * 2^(e-1075)
  let den := 2^(1075-max e 1)
  let q := num / den
  let r := (num % den)*2
  let n := if r > den || (r == den && q % 2 == 1) then q+1 else q
  let raw := toString (n % 10^prec)
  (if bits >= 2^63 then "-" else "") ++ toString (n / 10^prec) ++
    (if prec == 0 then "" else "." ++ String.ofList (List.replicate (prec-raw.length) '0') ++ raw)

def alphaStr (x : Float) : String :=
  let s := (fixed 3 ((x*1000).round/1000)).dropEndWhile (· == '0')
  (s.dropEndWhile (· == '.')).toString

def hslString (c : Color) (sep : String := ",") : String :=
  let vs := [fixed 0 c.h, fixed 1 (100*c.s) ++ "%", fixed 1 (100*c.l) ++ "%"]
  if c.a == 1 then "hsl(" ++ String.intercalate sep vs ++ ")"
  else "hsla(" ++ String.intercalate sep (vs ++ [alphaStr c.a]) ++ ")"

structure Spaces where
  lab : Color → Triple
  lch : Color → Triple
  oklab : Color → Triple
  oklch : Color → Triple
  fromLab : Triple → Float → Color
  fromLch : Triple → Float → Color
  fromOklab : Triple → Float → Color
  fromOklch : Triple → Float → Color
  hsv : Color → Triple
  fromHsv : Triple → Float → Color
  luminance : Color → Float
  brightness : Color → Float
  distance : Color → Color → Float

end Pastel.Core
