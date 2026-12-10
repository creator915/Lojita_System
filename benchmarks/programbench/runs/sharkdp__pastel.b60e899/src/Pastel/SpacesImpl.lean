import Pastel.Core
namespace Pastel.SpacesImpl

open Pastel.Core

private def radians (d : Float) : Float := d * (3.141592653589793 / 180)
private def degrees (r : Float) : Float := r * (180 / 3.141592653589793)
private def sq (x : Float) : Float := x*x
private def cube (x : Float) : Float := x*x*x
private def norm2 (a b : Float) : Float := (sq a + sq b).sqrt

private def decode (cut x : Float) : Float :=
  if x <= cut then x/12.92 else ((x+0.055)/1.055).pow 2.4

private def encode (x : Float) : Float :=
  if x <= 0.0031308 then 12.92*x else 1.055*x.pow (1/2.4) - 0.055

/-- D65-relative XYZ (Y of white is 1), before byte quantization. -/
def xyz (c : Color) : Triple :=
  let (r,g,b) := rgb c
  let r := decode 0.04045 r
  let g := decode 0.04045 g
  let b := decode 0.04045 b
  (0.4124*r + 0.3576*g + 0.1805*b,
   0.2126*r + 0.7152*g + 0.0722*b,
   0.0193*r + 0.1192*g + 0.9505*b)

/-- Pastel clips and rounds RGB (but not alpha) when *constructing* a color via XYZ. -/
def fromXyz (v : Triple) (alpha : Float) : Color :=
  let (x,y,z) := v
  fromBytes
    (byte (encode (3.2406*x - 1.5372*y - 0.4986*z)))
    (byte (encode (1.8758*y - 0.9689*x + 0.0415*z)))
    (byte (encode (0.0557*x - 0.2040*y + 1.0570*z))) alpha

private def labCurve (x : Float) : Float :=
  let d : Float := 6/29
  if x > cube d then x.cbrt else x / (3*d*d) + 4/29

private def labCurveInv (x : Float) : Float :=
  let d : Float := 6/29
  if x > d then cube x else (3*d*d)*(x-4/29)

def lab (c : Color) : Triple :=
  let (x,y,z) := xyz c
  let fy := labCurve y
  (116*fy-16, 500*(labCurve (x/0.95047)-fy), 200*(fy-labCurve (z/1.08883)))

def fromLab (v : Triple) (alpha : Float) : Color :=
  let (l,a,b) := v
  let fy := (l+16)/116
  fromXyz (0.95047*labCurveInv (fy+a/500), labCurveInv fy,
    1.08883*labCurveInv (fy-b/200)) alpha

private def hueDegrees (a b : Float) : Float :=
  let h := degrees (Float.atan2 b a)
  if h < 0 then h+360 else h

private def toPolar (v : Triple) : Triple :=
  let (l,a,b) := v
  (l, norm2 a b, hueDegrees a b)

private def fromPolar (v : Triple) : Triple :=
  let (l,c,h) := v
  let angle := radians h
  (l,c*angle.cos,c*angle.sin)

def lch (c : Color) : Triple := toPolar (lab c)
def fromLch (v : Triple) (alpha : Float) : Color := fromLab (fromPolar v) alpha

def oklab (c : Color) : Triple :=
  let (x,y,z) := xyz c
  let ll := (0.8189330101*x + 0.3618667424*y - 0.1288597137*z).cbrt
  let mm := (0.0329845436*x + 0.9293118715*y + 0.0361456387*z).cbrt
  let ss := (0.0482003018*x + 0.2643662691*y + 0.6338517070*z).cbrt
  (0.2104542553*ll + 0.7936177850*mm - 0.0040720468*ss,
   1.9779984951*ll - 2.4285922050*mm + 0.4505937099*ss,
   0.0259040371*ll + 0.7827717662*mm - 0.8086757660*ss)

/-- Inverse matrices use eight fractional digits, as measured at RGB byte transitions. -/
def fromOklab (v : Triple) (alpha : Float) : Color :=
  let (l,a,b) := v
  let ll := cube (l + 0.39633779*a + 0.21580376*b)
  let mm := cube (1.00000001*l - 0.10556134*a - 0.06385417*b)
  let ss := cube (1.00000005*l - 0.08948418*a - 1.29148554*b)
  fromXyz (1.22701385*ll - 0.55779998*mm + 0.28125615*ss,
    1.11225687*mm - 0.04058018*ll - 0.07167668*ss,
    -0.07638128*ll - 0.42148198*mm + 1.58616322*ss) alpha

def oklch (c : Color) : Triple := toPolar (oklab c)
def fromOklch (v : Triple) (alpha : Float) : Color := fromOklab (fromPolar v) alpha

def hsv (c : Color) : Triple :=
  let v := c.l + c.s*min c.l (1-c.l)
  (c.h, (if v == 0 then 0 else 2*(1-c.l/v)), v)

/-- Positive magnitude remainder by 360. Large finite binary64 values are exact
    integers; take their integer remainder rather than losing it in a float subtraction. -/
private def remMagnitude (x : Float) : Float :=
  if x < 360 then x else if x < 4503599627370496 then x - 360*(x/360).floor else
    let bits := x.toBits.toNat
    let n := (2^52 + bits % 2^52) * 2^(bits / 2^52 - 1075)
    fl (n % 360)

/-- A literal 360 survives, whereas other angles go through a signed remainder,
    addition of 360 and a second remainder (including its observable rounding). -/
def normalizedHue (h : Float) : Float :=
  if h == 360 then 360 else if h.isNaN || h.isInf then h-h else
    let r := remMagnitude h.abs
    let u := (if h < 0 then -r else r) + 360
    if u == 720 then 0 else if u >= 360 then u-360 else u

def fromHsv (t : Triple) (alpha : Float) : Color :=
  let (h,s,v) := t
  let l := v*(1-s/2)
  let sl := if l <= 0 || l >= 1 then 0 else (v-l)/min l (1-l)
  { h := normalizedHue h, s := clamp sl, l := clamp l, a := clamp alpha }

/-- Relative luminance uses the WCAG breakpoint, distinct from the XYZ breakpoint. -/
def luminance (c : Color) : Float :=
  let (r,g,b) := rgb c
  0.2126*decode 0.03928 r + 0.7152*decode 0.03928 g + 0.0722*decode 0.03928 b

def brightness (c : Color) : Float :=
  let (r,g,b) := rgb c
  (299*r + 587*g + 114*b)/1000

private def sinDeg (x : Float) : Float := (radians x).sin
private def cosDeg (x : Float) : Float := (radians x).cos

private def chromaFactor (c : Float) : Float :=
  let c2 := sq c
  let c7 := c2*c2*c2*c
  (c7/(c7+6103515625)).sqrt

/-- CIEDE2000 on Lab triples, with all three parametric factors set to one. -/
def deltaE2000 (v w : Triple) : Float :=
  let (l₁,a₁,b₁) := v
  let (l₂,a₂,b₂) := w
  let g := (1 - chromaFactor ((norm2 a₁ b₁ + norm2 a₂ b₂)/2))/2
  let ap := a₁*(1+g)
  let aq := a₂*(1+g)
  let cp := norm2 ap b₁
  let cq := norm2 aq b₂
  let cc := (cp+cq)/2
  let hp := hueDegrees ap b₁
  let hq := hueDegrees aq b₂
  let dh := hq-hp
  let sumH := hp+hq
  let achrom := cp*cq == 0
  let dh' := if achrom then 0 else if dh > 180 then dh-360 else if dh < -180 then dh+360 else dh
  let hh := if achrom then sumH else if dh.abs <= 180 then sumH/2
            else if sumH < 360 then (sumH+360)/2 else (sumH-360)/2
  let t := 1 - 0.17*cosDeg (hh-30) + 0.24*cosDeg (2*hh) +
    0.32*cosDeg (3*hh+6) - 0.20*cosDeg (4*hh-63)
  let ldiff := sq ((l₁+l₂)/2 - 50)
  let dl := (l₂-l₁)/(1 + 0.015*ldiff/(20+ldiff).sqrt)
  let dc := (cq-cp)/(1 + 0.045*cc)
  let dH := 2*(cp*cq).sqrt*sinDeg (dh'/2)/(1 + 0.015*cc*t)
  let rt := -2*chromaFactor cc*sinDeg (60*Float.exp (-(sq ((hh-275)/25))))
  (sq dl + sq dc + sq dH + rt*dc*dH).sqrt

def distance (c d : Color) : Float := deltaE2000 (lab c) (lab d)

def spaces : Spaces where
  lab := lab
  lch := lch
  oklab := oklab
  oklch := oklch
  fromLab := fromLab
  fromLch := fromLch
  fromOklab := fromOklab
  fromOklch := fromOklch
  hsv := hsv
  fromHsv := fromHsv
  luminance := luminance
  brightness := brightness
  distance := distance

theorem hsv_keeps_hue (c : Color) : (spaces.hsv c).1 = c.h := rfl
private theorem rgb_alpha (c : Color) (a : Float) : rgb { c with a := a } = rgb c := by
  cases c
  rfl

theorem distance_ignores_alpha (c d : Color) (a b : Float) :
    distance { c with a := a } { d with a := b } = distance c d := by
  simp only [distance, lab, xyz, rgb_alpha]

end Pastel.SpacesImpl
