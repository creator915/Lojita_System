import Pastel.Core
namespace Pastel.Transform

open Pastel.Core

def gray (value : Float) : Color := ⟨0, 0, clamp value, 1⟩

private def linear (v : Float) : Float :=
  if v <= 0.04045 then v / 12.92 else Float.pow ((v + 0.055) / 1.055) 2.4

private def encoded (v : Float) : Float :=
  if v <= 0.0031308 then 12.92*v else 1.055*Float.pow v (1/2.4) - 0.055

private def dot (u v : Triple) : Float := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

-- The observer profiles are linear maps on decoded RGB, not on gamma-encoded bytes.
-- Coefficients measured from channel quantization thresholds of the reference.
private def observer (typ : String) : Option (Triple × Triple × Triple) :=
  match typ with
  | "prot" => some (
      (0.20827047603653, 1.01317018178684, -0.00756736891951),
      (0.16272863814257, 0.79182245065031, 0.00156373785801),
      (-0.00432791233102, 0.00555096570242, 0.99996058030798))
  | "deuter" => some (
      (0.38741197809691, 0.78392662692103, -0.00585214864697),
      (0.30256736444345, 0.61287382792495, 0.00290264539903),
      (-0.02549941454319, 0.03264368383411, 0.99975787043629))
  | "trit" => some (
      (1.00155932682118, 0.12113346816617, -0.12849479107715),
      (-0.00152649174387, 0.88014308706498, 0.12721437462327),
      (0.01072107916458, 0.83098042154823, 0.11833588800391))
  | _ => none

private def colorblind (typ : String) (c : Color) : Color :=
  match observer typ with
  | none => c
  | some (mr, mg, mb) =>
    let (r,g,b) := rgb c
    let v := (linear r, linear g, linear b)
    fromBytes (byte (encoded (dot mr v))) (byte (encoded (dot mg v))) (byte (encoded (dot mb v))) c.a

private def setProp (sp : Spaces) (prop : String) (v : Float) (c : Color) : Color :=
  match prop with
  | "lightness" | "hue" | "chroma" =>
    let (l,k,h) := sp.lch c
    sp.fromLch (if prop == "lightness" then (v,k,h) else if prop == "hue" then (l,k,v) else (l,v,h)) c.a
  | "lab-a" | "lab-b" =>
    let (l,a,b) := sp.lab c
    sp.fromLab (if prop == "lab-a" then (l,v,b) else (l,a,v)) c.a
  | "oklab-l" | "oklab-a" | "oklab-b" =>
    let (l,a,b) := sp.oklab c
    sp.fromOklab (if prop == "oklab-l" then (v,a,b) else if prop == "oklab-a" then (l,v,b) else (l,a,v)) c.a
  | "red" | "green" | "blue" =>
    let (r,g,b) := rgb c
    let n := (if v.isNaN || v >= 255 then 255 else if v <= 0 then 0 else v.toUInt64.toNat)
    fromBytes (if prop == "red" then n else byte r)
      (if prop == "green" then n else byte g) (if prop == "blue" then n else byte b) c.a
  | "hsl-hue" => { c with h := wrap v }
  | "hsl-saturation" => { c with s := clamp v }
  | "hsl-lightness" => { c with l := clamp v }
  | "alpha" => { c with a := clamp v }
  | _ => c

def change (sp : Spaces) (cmd prop : String) (value : Float) (c : Color) : Color :=
  match cmd with
  | "lighten" => { c with l := clamp (c.l + value) }
  | "darken" => { c with l := clamp (c.l - value) }
  | "saturate" => { c with s := clamp (c.s + value) }
  | "desaturate" => { c with s := clamp (c.s - value) }
  | "rotate" => { c with h := wrap (c.h + value) }
  | "complement" => { c with h := wrap (c.h + 180) }
  | "colorblind" => colorblind prop.toLower c
  | "textcolor" => gray (if sp.luminance c > 0.179 then 0 else 1)
  | "to-gray" => ⟨c.h, 0, (sp.fromLab ((sp.lab c).1,0,0) 1).l, 1⟩
  | "set" => setProp sp prop.toLower value c
  | _ => c

private def lerp (x y t : Float) : Float := x + (y - x) * t

private def angle (h k s v cutoff t : Float) : Float :=
  let a := if s < cutoff then k else h
  let b := if v < cutoff then h else k
  let d := b - a
  let u := wrap (a + (if d > 180 then d - 360 else if d < -180 then d + 360 else d) * t)
  if u == 360 then 0 else u

private def blend (x y : Triple) (t : Float) : Triple :=
  (lerp x.1 y.1 t, lerp x.2.1 y.2.1 t, lerp x.2.2 y.2.2 t)

-- t is a fraction of the right argument; conversion is performed even at a stop.
private def interpolate (sp : Spaces) (space : String) (x y : Color) (t : Float) : Color :=
  let a := clamp (lerp x.a y.a t)
  match space with
  | "hsl" =>
    ⟨angle x.h y.h x.s y.s 0.0001 t, clamp (lerp x.s y.s t), clamp (lerp x.l y.l t), a⟩
  | "lch" =>
    let (l,c,h) := sp.lch x
    let (m,d,k) := sp.lch y
    sp.fromLch (lerp l m t, lerp c d t, angle h k c d 0.1 t) a
  | "rgb" =>
    let (r,g,b) := blend (rgb x) (rgb y) t
    fromBytes (byte r) (byte g) (byte b) a
  | "oklab" => sp.fromOklab (blend (sp.oklab x) (sp.oklab y) t) a
  | _ => sp.fromLab (blend (sp.lab x) (sp.lab y) t) a

def mix (sp : Spaces) (space : String) (base other : Color) (fraction : Float) : Color :=
  interpolate sp space.toLower base other (clamp (1 - fraction))

-- Fractions are normalized positions. Computing t between adjacent normalized
-- stops (rather than by scaling t by the number of stops) matches half-byte ties.
def gradientBatch (sp : Spaces) (space : String) (cs : Array Color) (count start size : Nat) : List Color :=
  if cs.size < 2 || count < 2 then [] else
    let m := cs.size - 1
    let n := count - 1
    let space := space.toLower
    (List.range (min size (count-start))).map fun off =>
      let i := start + off
      let j := (i*m) / n
      let x := cs[j]?.getD default
      if (i*m) % n == 0 then interpolate sp space x x 0 else
        let lo := fl j / fl m
        let hi := fl (j+1) / fl m
        interpolate sp space x (cs[j+1]?.getD x) ((fl i / fl n - lo) / (hi - lo))

def gradient (sp : Spaces) (space : String) (stops : List Color) (count : Nat) : List Color :=
  gradientBatch sp space stops.toArray count 0 count

end Pastel.Transform
