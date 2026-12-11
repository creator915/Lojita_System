import Art.Base
namespace Art.Font
open Art.Base

private structure Face where
  bs : ByteArray
  em : Nat
  cmap : Nat
  loca : Nat
  long : Bool
  count : Nat
  glyf : Nat
  len : Nat

private def table (b : ByteArray) (base : Nat) (tag : String) : Except String (Nat × Nat) := do
  for i in [:be16 b (base+4)] do
    let p := base + 12 + 16*i
    if matchesAt b p tag then
      let o := be32 b (p+8)
      let n := be32 b (p+12)
      if o+n > b.size then throw "offset + length too large"
      return (o,n)
  return (0,0)

-- Prefer a full Unicode map over the BMP map, independent of directory order.
private def charMap (b : ByteArray) (o n : Nat) : Except String Nat := do
  if n < 4 || 4+8*be16 b (o+2) > n then throw "cmap too short"
  if be16 b o != 0 then throw "bad cmap version"
  let mut best := 0
  for i in [:be16 b (o+2)] do
    let p := o+4+8*i
    let id := be32 b p
    if id >= 65536 && id != 0x30001 && id != 0x3000a && id != 0x30000 then continue
    let m := o+be32 b (p+4)
    let fmt := be16 b m
    if fmt == 12 then
      let size := be32 b (m+4)
      if m+size ≤ o+n && 16+12*be32 b (m+12) ≤ size then return m
    if fmt == 4 then
      let size := be16 b (m+2)
      if m+size ≤ o+n && 16+4*be16 b (m+6) ≤ size then best := m
  if best == 0 then throw "unsupported cmap encoding"
  return best

private def parse (b : ByteArray) : Except String Face := do
  let o := if matchesAt b 0 "ttcf" then be32 b 12 else 0
  if b.size < o+12 then throw "TTF data is too short"
  if be32 b o != 0x10000 && !matchesAt b o "true" then throw "bad TTF version"
  if o+12+16*be16 b (o+4) > b.size then throw "TTF data is too short"
  let (h,hn) ← table b o "head"
  if hn < 54 then throw ("bad head length: " ++ toString hn)
  let em := be16 b (h+18)
  if em == 0 || be16 b (h+50) > 1 then throw "bad head table"
  let long := be16 b (h+50) == 1
  let (a,an) ← table b o "maxp"
  if an < 6 then throw ("bad maxp length: " ++ toString an)
  let count := be16 b (a+4)
  let (c,cn) ← table b o "cmap"
  let m ← charMap b c cn
  let (l,ln) ← table b o "loca"
  if ln < (count+1)*(if long then 4 else 2) then throw "loca too short"
  let (g,gn) ← table b o "glyf"
  if g == 0 then throw "missing glyf table"
  return ⟨b,em,m,l,long,count,g,gn⟩

-- Lower bound on endCode (both formats store sorted disjoint intervals).
private def index (f : Face) (cp : Nat) : Nat := Id.run do
  let b := f.bs
  let m := f.cmap
  let full := be16 b m == 12
  let n := if full then be32 b (m+12) else be16 b (m+6)/2
  let mut i := 0
  let mut j := n
  for _ in [:33] do
    if i ≥ j then break
    let k := (i+j)/2
    let z := if full then be32 b (m+20+12*k) else be16 b (m+14+2*k)
    if cp > z then i := k+1 else j := k
  if i == n then return 0
  if full then
    let p := m+16+12*i
    let s := be32 b p
    return if cp < s then 0 else be32 b (p+8)+cp-s
  let p := m+16+2*(n+i)
  let s := be16 b p
  if cp < s then return 0
  let d := be16 b (p+2*n)
  let r := be16 b (p+4*n)
  if r == 0 then return (cp+d)%65536
  let q := p+4*n+r+2*(cp-s)
  if q+2 > m+be16 b (m+2) then return 0
  let g := be16 b q
  return if g == 0 then 0 else (g+d)%65536

private structure Pt where
  x : Int
  y : Int
  on : Bool := true
  last : Bool := false
  deriving Inhabited

private def signed (v : Nat) (modulus : Nat := 65536) : Int :=
  if 2*v ≥ modulus then (v : Int) - modulus else v

private def bit (v mask : Nat) := v &&& mask != 0

private def axis (b : ByteArray) (pos : Nat) (fs : Array Nat) (mask : Nat) :=
  Id.run do
    let mut p := pos
    let mut x : Int := 0
    let mut coords := #[]
    for flag in fs do
      let same := bit flag (8*mask)
      if bit flag mask then
        let d : Int := byte b p
        x := x + (if same then d else -d)
        p := p+1
      else if !same then
        x := x + signed (be16 b p)
        p := p+2
      coords := coords.push x
    return (coords,p)

private def simple (b : ByteArray) (start stop n : Nat) : Option (Array Pt) := do
  if n == 0 then return #[]
  let q := start+10+2*n
  let size := be16 b (q-2)+1
  let mut p := q+2+be16 b q
  guard (p ≤ stop && size ≤ 16384)
  let mut fs := #[]
  for _ in [:size] do
    if fs.size == size then break
    guard (p < stop)
    let flag := byte b p
    p := p+1
    let mut count := 1
    if bit flag 8 then
      count := count+byte b p
      p := p+1
    guard (fs.size+count ≤ size)
    for _ in [:count] do fs := fs.push flag
  let (xs,py) := axis b p fs 2
  let (ys,finalPos) := axis b py fs 4
  guard (finalPos ≤ stop)
  let mut e := start+10
  let mut pts := #[]
  for i in [:size] do
    let last := i == be16 b e
    pts := pts.push (⟨xs[i]!,ys[i]!,bit fs[i]! 1,last⟩ : Pt)
    if last then e := e+2
  guard (e == q)
  return pts

private def offset (f : Face) (i : Nat) :=
  if f.long then be32 f.bs (f.loca+4*i) else 2*be16 f.bs (f.loca+2*i)

-- Compound glyphs: apply the F2Dot14 matrix, then align origins or anchor
-- points. Both the nesting depth and total number of components are bounded.
private def outline (f : Face) (id budget : Nat) : Nat → Option (Array Pt × Nat)
  | 0 => none
  | depth+1 => do
    guard (id < f.count && budget > 0)
    let b := f.bs
    let start := f.glyf+offset f id
    let stop := f.glyf+offset f (id+1)
    guard (start ≤ stop && stop ≤ f.glyf+f.len)
    if start == stop then return (#[],budget-1)
    guard (start+10 ≤ stop)
    let n := be16 b start
    if n < 32768 then return (← simple b start stop n, budget-1)
    let mut p := start+10
    let mut left := budget-1
    let mut pts : Array Pt := #[]
    for _ in [:budget] do
      let flags := be16 b p
      let g := be16 b (p+2)
      let wide := bit flags 1
      let u := if wide then be16 b (p+4) else byte b (p+4)
      let v := if wide then be16 b (p+6) else byte b (p+5)
      p := p + (if wide then 8 else 6)
      let mut xx : Int := 16384
      let mut xy : Int := 0
      let mut yx : Int := 0
      let mut yy : Int := 16384
      if bit flags 8 then
        xx := signed (be16 b p)
        yy := xx
        p := p+2
      else if bit flags 64 then
        xx := signed (be16 b p)
        yy := signed (be16 b (p+2))
        p := p+4
      else if bit flags 128 then
        xx := signed (be16 b p)
        xy := signed (be16 b (p+2))
        yx := signed (be16 b (p+4))
        yy := signed (be16 b (p+6))
        p := p+8
      guard (p ≤ stop)
      let (child,rest) ← outline f g left depth
      left := rest
      guard (pts.size+child.size ≤ 16384)
      let transform := fun (t : Pt) => {t with
        x := (t.x*xx+t.y*yx+8192)/16384
        y := (t.x*xy+t.y*yy+8192)/16384}
      let sub := child.map transform
      let shift ← if bit flags 2 then do
          let m := if wide then 65536 else 256
          let t : Pt := ⟨signed u m,signed v m,true,false⟩
          pure (if bit flags 2048 then transform t else t)
        else do
          let a ← pts[u]?
          let z ← sub[v]?
          pure (⟨a.x-z.x,a.y-z.y,true,false⟩ : Pt)
      for t in sub do pts := pts.push {t with x := t.x+shift.x, y := t.y+shift.y}
      if !bit flags 32 then return (pts,left)
    none

-- 26.6 pixel coordinates. Accumulate twice the signed area to the
-- right of each edge as row differences; a prefix sum fills interiors.
private def line (buf : Array Int) (a b : Pt) : Array Int := Id.run do
  if a.y == b.y then return buf
  let (p,q) := if a.y < b.y then (a,b) else (b,a)
  let dir : Int := if a.y < b.y then 1 else -1
  let atY := fun y => p.x + (q.x-p.x)*(y-p.y)/(q.y-p.y)
  let mut out := buf
  for j in [p.y.toNat/64:min 28 ((q.y.toNat+63)/64)] do
    let row := j*14
    let y : Int := j*64
    let top := max y p.y
    let bot := min (y+64) q.y
    let h := bot-top
    let x0 := atY top
    let x1 := atY bot
    let l := min x0 x1
    let r := max x0 x1
    let height := fun x =>
      if x ≤ l then 0 else if x ≥ r then h else h*(x-l)/(r-l)
    let mut prev := height 0
    if l < 0 then out := out.modify row (· + dir*128*prev)
    if r < 0 then continue
    for i in [l.toNat/64:min 14 (r.toNat/64+1)] do
      let x : Int := i*64
      let next := height (x+64)
      let dh := dir*(next-prev)
      let w := max x l + min (x+64) r - 2*x
      out := out.modify (row+i) (· + dh*(128-w))
      if i < 13 then out := out.modify (row+i+1) (· + dh*w)
      prev := next
  return out

private def quad (buf : Array Int) (a b c : Pt) : Array Int := Id.run do
  let dx := (a.x-2*b.x+c.x).natAbs
  let dy := (a.y-2*b.y+c.y).natAbs
  let d := max dx dy + 3*min dx dy/8
  let n := if d < 32 then 2 else if d < 128 then 4 else if d < 512 then 8 else 16
  let mut out := buf
  let mut p := a
  for i in [:n] do
    let t : Int := i+1
    let s : Int := n-t
    let mix := fun (x y z : Int) => (s*s*x+2*s*t*y+t*t*z)/(n*n)
    let q : Pt := {x := mix a.x b.x c.x, y := mix a.y b.y c.y}
    out := line out p q
    p := q
  return out

private def mid (p q : Pt) : Pt := { x := (p.x+q.x)/2, y := (p.y+q.y)/2 }

private def raster (em : Nat) (raw : Array Pt) : Array Nat := Id.run do
  let scale := fun (v : Int) => v.sign * ((23*64*v.natAbs+em/2)/em : Nat)
  let pts := raw.map fun p => {p with x := scale p.x, y := 22*64-scale p.y}
  let mut buf : Array Int := Array.replicate 392 0
  let mut s := 0
  for e in [:pts.size] do
    let z := pts[e]!
    if !z.last then continue
    -- Two successive control points imply an on-curve midpoint, even
    -- across the seam of a closed contour.
    let a := pts[s]!
    let start := if a.on then a else if z.on then z else mid z a
    let mut p := start
    let mut prev := start
    for i in [s:e+2] do
      let q := if i > e then start else pts[i]!
      if !prev.on then
        let t := if q.on then q else mid prev q
        buf := quad buf p prev t
        p := t
      else if q.on then
        buf := line buf p q
        p := q
      prev := q
    s := e+1
  let mut area : Int := 0
  let mut mask := #[]
  for i in [:392] do
    if i%14 == 0 then area := 0
    area := area + buf[i]!
    mask := mask.push (min 255 ((area.natAbs+1)/32))
  return mask

-- A mapped blank (e.g. space) has a full zero mask; missing glyphs have no mask.
def read (bs : ByteArray) : Except String (Nat → Array Nat) := do
  let f ← (parse bs).mapError ("freetype: invalid TrueType format: " ++ ·)
  return fun cp =>
    let id := index f cp
    if id == 0 then #[] else
      match outline f id 128 16 with
      | some (pts,_) => raster f.em pts
      | none => #[]

end Art.Font
