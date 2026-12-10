import Pastel.Core
namespace Pastel.Format

open Pastel.Core

-- ANSI palette selection uses continuous color (not byte-rounded RGB).
-- The score is an integer bucket of CIEDE2000; ties keep the smaller code.
private def linearChannel (x : Float) : Float :=
  if x <= 0.04045 then x / 12.92 else Float.pow ((x + 0.055) / 1.055) 2.4

private def labTransfer (x : Float) : Float :=
  if x > 0.008856 then Float.pow x (1 / 3) else 7.787 * x + 16 / 116

private def paletteLab (v : Triple) : Triple :=
  let (r, g, b) := v
  let r := linearChannel r
  let g := linearChannel g
  let b := linearChannel b
  let x := labTransfer ((0.4124*r + 0.3576*g + 0.1805*b) / 0.95047)
  let y := labTransfer (0.2126*r + 0.7152*g + 0.0722*b)
  let z := labTransfer ((0.0193*r + 0.1192*g + 0.9505*b) / 1.08883)
  (116*y - 16, 500*(x-y), 200*(y-z))

private def sq (v : Float) : Float := v*v
private def norm2 (x y : Float) : Float := (sq x + sq y).sqrt
private def chromaFactor (v : Float) : Float :=
  let p := v * sq v * sq (sq v)
  (p / (p + 6103515625)).sqrt

private def rad : Float := 0.017453292519943295
private def hueAngle (x y : Float) : Float :=
  let h := Float.atan2 y x / rad
  if h < 0 then h + 360 else h
private def cosDeg (x : Float) : Float := (rad*x).cos
private def sinDeg (x : Float) : Float := (rad*x).sin

private def distanceBucket (v w : Triple) : UInt64 :=
  let (l₁, a₁, b₁) := v
  let (l₂, a₂, b₂) := w
  let adj := 1 + (1 - chromaFactor ((norm2 a₁ b₁ + norm2 a₂ b₂)/2))/2
  let a₁ := a₁*adj
  let a₂ := a₂*adj
  let c₁ := norm2 a₁ b₁
  let c₂ := norm2 a₂ b₂
  let h₁ := hueAngle a₁ b₁
  let h₂ := hueAngle a₂ b₂
  let cp := c₁*c₂
  let dif := h₂ - h₁
  let dh := if cp == 0 then 0 else if dif > 180 then dif-360
            else if dif < -180 then dif+360 else dif
  let lm := (l₁+l₂)/2
  let cm := (c₁+c₂)/2
  let hm := if cp == 0 then h₁+h₂ else if dif.abs <= 180 then (h₁+h₂)/2
            else if h₁+h₂ < 360 then (h₁+h₂+360)/2 else (h₁+h₂-360)/2
  let t := 1 - 0.17*cosDeg (hm-30) + 0.24*cosDeg (2*hm)
             + 0.32*cosDeg (3*hm+6) - 0.20*cosDeg (4*hm-63)
  let p := (l₂-l₁) / (1 + 0.015*sq (lm-50) / (20 + sq (lm-50)).sqrt)
  let q := (c₂-c₁) / (1 + 0.045*cm)
  let z := 2 * cp.sqrt * sinDeg (dh/2) / (1 + 0.015*cm*t)
  let rt := -2 * chromaFactor cm * sinDeg (60 * Float.exp (-(sq ((hm-275)/25))))
  (sq p + sq q + sq z + rt*q*z).sqrt.toUInt64

private def cubeLevel (i : Nat) : Nat := if i == 0 then 0 else 55 + 40*i

private def ansiPalette : List (Nat × Triple) :=
  (List.range 239).map fun i =>
    let (r, g, b) : Nat × Nat × Nat := if i < 216 then
      (cubeLevel (i/36), cubeLevel (i/6%6), cubeLevel (i%6))
    else
      let k := 8 + 10*(i-216)
      (k, k, k)
    (i+16, paletteLab (fl r / 255, fl g / 255, fl b / 255))

def ansi8 (c : Color) : Nat :=
  let target := paletteLab (rgb c)
  let best := ansiPalette.foldl (fun (acc : Nat × UInt64) entry =>
    let d := distanceBucket target entry.2
    if d < acc.2 then (entry.1, d) else acc) (16, UInt64.size.toUInt64 - 1)
  best.1

private def channels (c : Color) : Nat × Nat × Nat :=
  let (r, g, b) := rgb c
  (byte r, byte g, byte b)

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48+n else 87+n)
private def hexPair (n : Nat) : String := String.ofList [hexDigit (n/16), hexDigit (n%16)]
private def hexColor (c : Color) : String :=
  let (r, g, b) := channels c
  "#" ++ hexPair r ++ hexPair g ++ hexPair b ++ (if c.a == 1 then "" else hexPair (byte c.a))

private def tupleString (label : String) (xs : List String) : String :=
  label ++ "(" ++ String.intercalate ", " xs ++ ")"

private def colorTuple (label : String) (addSuffix : Bool) (alpha : Float) (xs : List String) : String :=
  if alpha == 1 then tupleString label xs else
    let alphaText := alphaStr (fl ((clamp alpha * 1000).round.toUInt64.toNat) / 1000)
    tupleString (if addSuffix then label ++ "a" else label) (xs ++ [alphaText])

private def percentage (x : Float) : String := fixed 1 (100*x) ++ "%"

private def cylindrical (label : String) (coords : Triple) (alpha : Float) : String :=
  let (h, s, v) := coords
  colorTuple label true alpha [fixed 0 h, percentage s, percentage v]

private def coordString (label : String) (coords : Triple) (prec : Nat) (alpha : Float) : String :=
  let (x, y, z) := coords
  colorTuple label false alpha [fixed prec x, fixed prec y, fixed prec z]

private def cmyk (c : Color) : String :=
  let (r, g, b) := channels c
  let k := 1 - fl (max r (max g b))/255
  let pct (v : Float) := toString ((v*100).round.toUInt64.toNat)
  let ink (v : Nat) := if k == 1 then "0" else pct ((1 - fl v/255 - k)/(1-k))
  tupleString "cmyk" [ink r, ink g, ink b, pct k]

private def colorOfCode (n : Nat) : Color := fromBytes (n/65536%256) (n/256%256) (n%256)

private def nearestName (sp : Spaces) (names : List (String × Nat)) (c : Color) : String :=
  match names with
  | [] => ""
  | (name, code) :: rest =>
    let start := (name, sp.distance c (colorOfCode code))
    (rest.foldl (fun (best : String × Float) entry =>
      let d := sp.distance c (colorOfCode entry.2)
      if d < best.2 then (entry.1, d) else best) start).1

private def ansiSequence (c : Color) (indexed literalEsc : Bool) : String :=
  let esc := if literalEsc then String.singleton (Char.ofNat 27) else "\\x1b"
  if indexed then esc ++ "[38;5;" ++ toString (ansi8 c) ++ "m" else
    let (r, g, b) := channels c
    esc ++ "[38;2;" ++ String.intercalate ";" [toString r, toString g, toString b] ++ "m"

def format (sp : Spaces) (names : List (String × Nat)) (kind : String) (c : Color) : String :=
  match kind with
  | "rgb" =>
    let (r, g, b) := channels c
    colorTuple "rgb" true c.a [toString r, toString g, toString b]
  | "rgb-float" =>
    let (r, g, b) := rgb c
    colorTuple "rgb" true c.a [fixed 3 r, fixed 3 g, fixed 3 b]
  | "rgb-r" => toString (channels c).1
  | "rgb-g" => toString (channels c).2.1
  | "rgb-b" => toString (channels c).2.2
  | "hex" => hexColor c
  | "hsl" => cylindrical "hsl" (c.h, c.s, c.l) c.a
  | "hsl-hue" => fixed 0 c.h
  | "hsl-saturation" => fixed 4 c.s
  | "hsl-lightness" => fixed 4 c.l
  | "hsv" => cylindrical "hsv" (sp.hsv c) c.a
  | "hsv-hue" => fixed 0 (sp.hsv c).1
  | "hsv-saturation" => fixed 4 (sp.hsv c).2.1
  | "hsv-value" => fixed 4 (sp.hsv c).2.2
  | "lch" => coordString "LCh" (sp.lch c) 0 c.a
  | "lch-lightness" => fixed 2 (sp.lch c).1
  | "lch-chroma" => fixed 2 (sp.lch c).2.1
  | "lch-hue" => fixed 2 (sp.lch c).2.2
  | "oklch" => coordString "OkLCh" (sp.oklch c) 4 c.a
  | "oklch-lightness" => fixed 4 (sp.oklch c).1
  | "oklch-chroma" => fixed 4 (sp.oklch c).2.1
  | "oklch-hue" => fixed 4 (sp.oklch c).2.2
  | "lab" => coordString "Lab" (sp.lab c) 0 c.a
  | "lab-a" => fixed 2 (sp.lab c).2.1
  | "lab-b" => fixed 2 (sp.lab c).2.2
  | "oklab" => coordString "OkLab" (sp.oklab c) 4 c.a
  | "oklab-l" => fixed 4 (sp.oklab c).1
  | "oklab-a" => fixed 4 (sp.oklab c).2.1
  | "oklab-b" => fixed 4 (sp.oklab c).2.2
  | "luminance" => fixed 3 (sp.luminance c)
  | "brightness" => fixed 3 (sp.brightness c)
  | "ansi-8bit" => ansiSequence c true false
  | "ansi-24bit" => ansiSequence c false false
  | "ansi-8bit-value" => toString (ansi8 c)
  | "ansi-8bit-escapecode" => ansiSequence c true true
  | "ansi-24bit-escapecode" => ansiSequence c false true
  | "cmyk" => cmyk c
  | "name" => nearestName sp names c
  | _ => hexColor c

end Pastel.Format
