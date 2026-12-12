import Caesium.Types
namespace Caesium.Resize
open Caesium.Types

def requested (o : Options) := o.width + o.height + o.longEdge + o.shortEdge != 0

def dimensions (o : Options) (w h : Nat) : Nat × Nat :=
  let (tw,th) := if o.longEdge != 0 then
      if w >= h then (o.longEdge,0) else (0,o.longEdge)
    else if o.shortEdge != 0 then
      if w >= h then (0,o.shortEdge) else (o.shortEdge,0)
    else (o.width,o.height)
  if tw + th == 0 || o.noUpscale && (tw > w || th > h) then (w,h)
  else if tw == 0 then ((th*w + h/2)/h, th)
  else if th == 0 then (tw, (tw*h + w/2)/w)
  else (tw,th)

def float (n : Nat) := (UInt64.ofNat n).toFloat
def kernel (x : Float) : Float :=
  let p := x*3.141592653589793
  if x == 0 then 1.0 else if x.abs < 3.0 then p.sin*(p/3.0).sin*3.0/(p*p) else 0.0

-- Position centers at half pixel offsets, with a widened kernel for minification.
def weights (n dest i : Nat) : Array (Nat × Float) := Id.run do
  if n == dest then return #[(i,1)]
  let ratio := float n / float dest
  let scale := max ratio 1.0
  let mid := (float i + 0.5) * ratio
  let lo := (max (mid - 3.0*scale) 0.0).floor.toUInt64.toNat
  let hi := min n ((mid + 3.0*scale).ceil.toUInt64.toNat)
  let mut table := #[]
  let mut sum := 0.0
  for k in [lo:hi] do
    let weight := kernel ((float k + 0.5 - mid)/scale)
    sum := sum+weight
    table := table.push (k,weight)
  return table.map (fun (k,weight) => (k,weight/sum))

def resize (o : Options) (im : Image) : DecodeResult := do
  let (w,h) := dimensions o im.w im.h
  if (w,h) == (im.w,im.h) then return im
  if w*h == 0 then
    if o.format == "jpeg" then
      throw ("Format error encoding Jpeg:\nInvalid image size (" ++ toString w ++ " x " ++
        toString h ++ ") to encode as JPEG: width and height must be >= 1 and <= 65535 [10302] [10405]")
    throw (if h == 0 then "Zero height not allowed [10302]" else "Zero width not allowed [10302]")
  if w*h > 67108864 || w > 1000000 || h > 1000000 then throw "Memory limit exceeded [10302]"
  let mut pixels := ByteArray.emptyWithCapacity (w*h*4)
  let wx := (Array.range w).map (weights im.w w)
  for y in [:h] do
    let wy := weights im.h h y
    let mut row := Array.emptyWithCapacity (im.w*4)
    for k in [:im.w*4] do
      let mut acc := 0.0
      for (j,a) in wy do
        acc := acc + a * float (read8 im.pixels (j*im.w*4+k))
      row := row.push acc
    for x in [:w] do
      for c in [:4] do
        let mut acc := 0.0
        for (i,b) in wx[x]! do acc := acc + b * row[i*4+c]!
        pixels := pixels.push (byte ((min (max (acc+0.5) 0.0) 255.0).toUInt64.toNat))
  return {im with w,h,pixels}

end Caesium.Resize
