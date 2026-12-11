import Pix.Types
namespace Pix.Scale
open Pix.Types

def fromN (n : Nat) : Float := n.toUInt64.toFloat
def floorN (f : Float) : Nat := f.toUInt64.toNat
def roundN (f : Float) : Nat := floorN (f + 0.5)
def channel (f : Float) : Nat := if f ≤ 0 then 0 else min 255 (roundN f)

-- On the Lanczos support the angle is at most 3π. Reduce it to the
-- nearest quadrant with a split π/4. The order of the operations in
-- these small-angle polynomials matters when an output lies on a half.
def smallSin (z : Float) : Float :=
  let t := z*z
  let p := 1.58962301576546568060e-10 * t - 2.50507477628578072866e-8
  let p := p * t + 2.75573136213857245213e-6
  let p := p * t - 1.98412698295895385996e-4
  let p := p * t + 8.33333333332211858878e-3
  let p := p * t - 1.66666666666666307295e-1
  z + z*t*p

def smallCos (z : Float) : Float :=
  let t := z*z
  let p := -1.13585365213876817300e-11 * t + 2.08757008419747316778e-9
  let p := p * t - 2.75573141792967388112e-7
  let p := p * t + 2.48015872888517045348e-5
  let p := p * t - 1.38888888888730564116e-3
  let p := p * t + 4.16666666666665929218e-2
  1.0 - 0.5*t + t*t*p

def sine (x : Float) : Float :=
  let q := (floorN (x * 1.2732395447351628) + 1) / 2
  let k := fromN (2*q)
  let z := ((x - k*0.785398125648498535156) - k*3.77489470793079817668e-8)
            - k*2.69515142907905952645e-15
  let v := if q % 2 == 1 then smallCos z else smallSin z
  if q % 4 ≥ 2 then -v else v

def sinc (x : Float) : Float :=
  if x == 0 then 1 else
    let y := x.abs * 3.141592653589793
    sine y / y

def lanczos (x : Float) : Float :=
  if x.abs < 3.0 then sinc x * sinc (x / 3.0) else 0.0

abbrev Tap := Nat × Float

-- Precompute one separable filter bank. The window is widened when shrinking.
-- A centered viewport avoids materializing the unused parts of a fill.
def bank (src dest view : Nat) : Array (Array Tap) := Id.run do
  let step := fromN src / fromN dest
  let scale := max 1.0 step
  let radius := (3.0 * scale).ceil
  let left := (dest - view) / 2
  let mut weights := Array.emptyWithCapacity view
  for j in [left:left+view] do
    let u := (fromN j + 0.5) * step - 0.5
    let first := floorN (max 0.0 (u - radius).ceil)
    let stop := min src (floorN (u + radius) + 1)
    let mut taps : Array Tap := #[]
    let mut sum := 0.0
    for i in [first:stop] do
      let w := lanczos ((fromN i - u) / scale)
      if w != 0.0 then
        taps := taps.push (i, w)
        sum := sum + w
    weights := weights.push (taps.map (fun (i,w) => (i,w / sum)))
  return weights

def sample (a : Array Pixel) (start stride : Nat) (taps : Array Tap) : Pixel := Id.run do
  let mut r := 0.0
  let mut g := 0.0
  let mut b := 0.0
  let mut alpha := 0.0
  for (i,w) in taps do
    let p := a[start + i * stride]?.getD (rgb 0 0 0 0)
    let m := fromN p.a * w
    r := r + fromN p.r * m
    g := g + fromN p.g * m
    b := b + fromN p.b * m
    alpha := alpha + m
  if alpha ≤ 0 then return rgb 0 0 0 0
  let inv := 1.0 / alpha
  return rgb (channel (r * inv)) (channel (g * inv)) (channel (b * inv)) (channel alpha)

def crop (im : Raster) (w h : Nat) : Raster := Id.run do
  if im.w == w && im.h == h then return im
  let x0 := (im.w - w) / 2
  let y0 := (im.h - h) / 2
  let mut pixels := Array.emptyWithCapacity (w*h)
  for y in [y0:y0+h] do
    for x in [x0:x0+w] do
      pixels := pixels.push (pixel im x y)
  return ⟨w,h,pixels⟩

def horizontal (im : Raster) (target w : Nat) : Raster := Id.run do
  if im.w == target then return crop im w im.h
  let weights := bank im.w target w
  let mut ps := Array.emptyWithCapacity (w*im.h)
  for y in [:im.h] do
    for taps in weights do
      ps := ps.push (sample im.data (y*im.w) 1 taps)
  return ⟨w,im.h,ps⟩

def vertical (im : Raster) (target h : Nat) : Raster := Id.run do
  if im.h == target then return crop im im.w h
  let weights := bank im.h target h
  let mut ps := Array.emptyWithCapacity (im.w*h)
  for taps in weights do
    for x in [:im.w] do
      ps := ps.push (sample im.data x im.w taps)
  return ⟨im.w,h,ps⟩

def sizeError := "ANSImage: height or width must be >=2"

def resize (im : Raster) (tw th w h : Nat) : Except String Raster := do
  if !validSize w h || !validSize w im.h then throw sizeError
  return vertical (horizontal im tw w) th h

def scale (im : Raster) (w h method : Nat) : Except String Raster := do
  if !validSize im.w im.h || w == 0 then throw sizeError
  if h == 0 then
    if method != 0 then throw sizeError
    let autoHeight := max 1 ((2*w*im.h + im.w) / (2*im.w))
    return ← resize im w autoHeight w autoHeight
  let aspect := fromN im.w / fromN im.h
  let target := fromN w / fromN h
  if method == 2 then
    if im.w ≤ w && im.h ≤ h then return im
    let (fw,fh) := if aspect > target then (w,max 1 (floorN (fromN w / aspect)))
                   else (max 1 (floorN (fromN h * aspect)), h)
    return ← resize im fw fh fw fh
  if method == 1 then
    if im.w ≥ 100 && im.h ≥ 100 then
      let sub := if aspect < target then crop im im.w (roundN (fromN im.w / target))
                 else crop im (roundN (fromN im.h * target)) im.h
      return ← resize sub w h w h
    let (fw,fh) := if aspect < target then (w,roundN (fromN w / aspect))
                   else (roundN (fromN h * aspect),h)
    return ← resize im fw fh w h
  resize im w h w h

end Pix.Scale
