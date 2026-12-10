import Sloth.Types
namespace Sloth.Raster

open Sloth.Types

private structure V3 where
  x : Float32
  y : Float32
  z : Float32
  deriving Inhabited

private def delta (a b : V3) : V3 := ⟨a.x-b.x, a.y-b.y, a.z-b.z⟩
private def cross (a b : V3) : V3 :=
  ⟨a.y*b.z-a.z*b.y, a.z*b.x-a.x*b.z, a.x*b.y-a.y*b.x⟩
private def length3 (n : V3) : Float32 := ((n.z*n.z+n.x*n.x)+n.y*n.y).sqrt

private structure Camera where
  rowX : V3
  rowY : V3
  rowZ : V3
  midX : Float32
  midY : Float32
  collapsed : Bool

private def dot3 (a b : V3) := a.x*b.x + a.y*b.y + a.z*b.z

private def natF (n : Nat) := n.toUInt64.toFloat32

private def lo (x y : Float32) := if x.isNaN then y else if y.isNaN then x else min x y
private def hi (x y : Float32) := if x.isNaN then y else if y.isNaN then x else max x y

private def extentOf (p : Vec) : Float32 :=
  hi p.x.toFloat32 (hi p.y.toFloat32 p.z.toFloat32)

private def mkCamera (mesh : Mesh) (w h : Nat) (ax ay az : Float) : Camera := Id.run do
  let mut e : Float32 := 0
  for t in mesh do
    e := hi e (hi (extentOf t.a) (hi (extentOf t.b) (extentOf t.c)))
  let x := ax.toFloat32
  let y := ay.toFloat32
  let z := az.toFloat32
  let hx := natF w.toUInt16.toNat / 4
  let hy := natF h.toUInt16.toNat / 2
  let cx := x.cos
  let sx := x.sin
  let cy := y.cos
  let sy := y.sin
  let cz := z.cos
  let sz := z.sin
  let k := if hx == 0 && hy == 0 then 1 else min hx hy / e
  -- Compose Z · Y · X · scale before applying the matrix to each vertex.
  let zx := cz*sy
  let zy := sz*sy
  return ⟨⟨(cz*cy)*k, ((-sz)*cx+zx*sx)*k, (sz*sx+zx*cx)*k⟩,
     ⟨(sz*cy)*k, (cz*cx+zy*sx)*k, ((-cz)*sx+zy*cx)*k⟩,
     ⟨(-sy)*k, (cy*sx)*k, (cy*cx)*k⟩, hx, hy, e == 0 && (hx != 0 || hy != 0)⟩

private def orient (cam : Camera) (p : Vec) : V3 :=
  let v : V3 := ⟨p.x.toFloat32,p.y.toFloat32,p.z.toFloat32⟩
  ⟨dot3 cam.rowX v,dot3 cam.rowY v,dot3 cam.rowZ v⟩

private def project (c : Camera) (p : V3) : V3 :=
  if c.midX == 0 && c.midY == 0 then p else ⟨c.midX+p.x,c.midY-p.y,-p.z⟩

private def edge (a b : V3) (x y : Float32) : Float32 :=
  (b.x-a.x)*(y-a.y) - (b.y-a.y)*(x-a.x)

private def glyph (v : Float32) : Char :=
  if !(v > 0) || v > 1 then ' '
  else if v <= 0.2 then '.'
  else if v <= 0.3 then ':'
  else if v <= 0.4 then '-'
  else if v <= 0.5 then '='
  else if v <= 0.6 then '+'
  else if v <= 0.7 then '*'
  else if v <= 0.8 then '#'
  else if v <= 0.9 then '%'
  else '@'

private def posNat (x : Float32) : Nat := x.toUInt64.toNat

private def boundsError (line : String) (n i : Nat) : Panic :=
  ⟨"src/rasterizer.rs:" ++ line, "index out of bounds: the len is " ++ toString n ++
    " but the index is " ++ toString i⟩

/-- Rasterize the triangles onto the terminal's double-column pixel grid.
    The line separator is written during triangle traversal, not while
    formatting the finished buffer. -/
def renderAt (mesh : Mesh) (w h : Nat) (yaw pitch roll : Float) : Except Panic (Array Pixel) := do
  let cam := mkCamera mesh w h yaw pitch roll
  let n := ((w.toUInt64 + 1)*h.toUInt64).toNat
  let d := (w.toUInt64*h.toUInt64).toNat
  if n > 1152921504606846975 || d > 2305843009213693951 then
    throw ⟨"library/alloc/src/raw_vec/mod.rs:28:5", "capacity overflow"⟩
  -- Reject unserviceable viewports before allocating a dense framebuffer.
  if n > 67108864 || d > 67108864 then
    let bytes := if n > 67108864 then 8*n else 4*d
    throw ⟨"", "memory allocation of " ++ toString bytes ++ " bytes failed"⟩
  let mut pixels : Array Pixel := Array.replicate n {}
  let mut depth : Array Float32 := Array.replicate n (-1/0)
  for t in mesh do
    let p := orient cam t.a
    let q := orient cam t.b
    let r := orient cam t.c
    let a := project cam p
    let b := project cam q
    let c := project cam r
    let normal := cross (delta b a) (delta c a)
    let area := normal.z
    let lum := area / length3 normal
    let invArea := 1 / area
    let factor := invArea * lum
    let invalid := cam.collapsed || (a.y.isNaN && b.y.isNaN && c.y.isNaN)
    let yMin := if invalid then 1 else max 1 (posNat (lo a.y (lo b.y c.y)).ceil)
    let rowLimit := if h == 0 then 18446744073709551615 else h - 1
    let yMax := if invalid then rowLimit else min rowLimit (posNat (hi a.y (hi b.y c.y)).ceil)
    let xMin := max 1 (posNat (min a.x (min b.x c.x)).ceil)
    let xEnd := posNat (hi a.x (hi b.x c.x)).floor + 1
    let xMax := if w == 0 then xEnd else min (w-1) xEnd
    for row in [yMin:yMax] do
      let base := row*w
      let fy := natF row
      if lum > 0 && area > 0 then
        for col in [xMin:xMax] do
          let fx := natF col
          let u := edge b c fx fy
          let v := edge c a fx fy
          let s := edge a b fx fy
          if u >= 0 && v >= 0 && s >= 0 then
            let z := a.z + (v*(b.z-a.z) + s*(c.z-a.z))*invArea
            let i := base+2*col
            if i+1 >= n then throw (boundsError "81:40" n (if i >= n then i else i+1))
            if z > depth[i]! then
              let pix : Pixel := ⟨glyph ((u+v+s)*factor), t.color⟩
              pixels := (pixels.set! i pix).set! (i+1) pix
              depth := depth.set! i z
      let j := base+1
      if j >= n then throw (boundsError "90:33" n j)
      pixels := pixels.set! j { ch := '\n' }
  return pixels

/-- Static rendering accepts a user rotation relative to the initial view. -/
def render (mesh : Mesh) (w h : Nat) (x y z : Float) :=
  renderAt mesh w h x (y.toFloat32 + (3.141592653589793 : Float32)).toFloat z

end Sloth.Raster
