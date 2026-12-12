import Caesium.Types
namespace Caesium.Photo
open Caesium.Types

structure Huff where
  counts : Array Nat := #[]
  vals : Array Nat := #[]
  deriving Inhabited

structure Bits where
  src : ByteArray
  pos : Nat
  remain : Nat := 0
  buf : Nat := 0
  pred : Array Int := #[0,0,0,0]
  eob : Nat := 0

abbrev Ent := StateT Bits Option

-- Consume only as many bytes as needed, leaving the next marker untouched.
def bit : Ent Nat := do
  let mut b ← get
  if b.remain == 0 then
    guard (b.pos < b.src.size)
    let x := read8 b.src b.pos
    if x == 255 then
      guard (b.pos+1 < b.src.size && read8 b.src (b.pos+1) == 0)
    b := { b with pos := b.pos + (if x == 255 then 2 else 1), remain := 8, buf := x }
  let n := b.remain-1
  set { b with remain := n }
  return (b.buf >>> n) &&& 1

def bits (n : Nat) : Ent Nat := do
  let mut x := 0
  for _ in [:n] do
    x := x*2 + (← bit)
  return x

def signed (n : Nat) : Ent Int := do
  if n == 0 then return 0
  let x ← bits n
  if x < 2^(n-1) then return (x : Int) + 1 - 2^n
  return x

def symbol (h : Huff) : Ent Nat := do
  let mut k := 0
  let mut start := 0
  for count in h.counts do
    k := k*2 + (← bit)
    if k < count then
      return (h.vals[start+k]?.getD 0)
    k := k-count
    start := start+count
  failure

structure Scan where
  first : Nat
  last : Nat
  hi : Nat
  lo : Nat

def correct (v step : Int) : Ent Int := do
  if (← bit) == 0 || (v.natAbs / step.natAbs) % 2 == 1 then return v
  return if v < 0 then v-step else v+step

-- Blocks are kept in zig-zag order until all scans have finished.
def block (s : Scan) (i : Nat) (dc ac : Huff) (initial : Array Int) : Ent (Array Int) := do
  let mut a := initial
  let step : Int := 2^s.lo
  if s.first == 0 then
    if s.hi == 0 then
      let n ← symbol dc
      guard (n ≤ 11)
      let x := ((← get).pred[i]?.getD 0) + (← signed n)
      modify fun b => { b with pred := b.pred.setIfInBounds i x }
      a := a.setIfInBounds 0 (x * step)
    else if (← bit) == 1 then
      a := a.setIfInBounds 0 (a[0]?.getD 0 + step)
  if s.last == 0 then return a
  let mut k := max 1 s.first
  if (← get).eob == 0 then
    for _ in [:64] do
      if k > s.last then break
      let rs ← symbol ac
      let mut run := rs / 16
      let size := rs % 16
      if size == 0 && run < 15 then
        guard (s.first != 0 || run == 0)
        let n := 2^run + (← bits run)
        modify fun b => { b with eob := n }
        break
      guard (size ≤ 10 && (s.hi == 0 || size ≤ 1))
      -- ZRL is a run of 15 followed by one more zero.
      let value := (← signed size) * step
      let mut placed := false
      for j in [k:s.last+1] do
        let old := a[j]?.getD 0
        if s.hi != 0 && old != 0 then
          a := a.setIfInBounds j (← correct old step)
        else if run == 0 then
          a := a.setIfInBounds j value
          k := j+1
          placed := true
          break
        else
          run := run-1
      guard placed
  if (← get).eob > 0 then
    if s.hi != 0 then
      for j in [k:s.last+1] do
        let v := a[j]?.getD 0
        if v != 0 then a := a.setIfInBounds j (← correct v step)
    modify fun b => { b with eob := b.eob-1 }
  return a

def marker (src : ByteArray) (p : Nat) : Option (Nat × Nat) := do
  guard (read8 src p == 255)
  for i in [p+1:src.size] do
    let c := read8 src i
    if c != 255 then return (c, i+1)
  none

structure Tables where
  ht : Array Huff := Array.replicate 8 {}
  qt : Array (Array Nat) := Array.replicate 4 #[]
  dri : Nat := 0
  adobe : Option Nat := none

def tables (src : ByteArray) (p stop : Nat) (quant : Bool) (t : Tables) :
    Option Tables := do
  let mut out := t
  let mut j := p
  guard (p < stop)
  for _ in [p:stop] do
    if j == stop then break
    let key := read8 src j
    let n := key % 16
    let kind := key / 16
    guard (kind < 2 && n < 4)
    j := j+1
    if quant then
      guard (j + 64*(kind+1) ≤ stop)
      let mut q := #[]
      for _ in [:64] do
        let v := if kind == 0 then read8 src j else u16be src j
        guard (v > 0)
        q := q.push v
        j := j+kind+1
      out := { out with qt := out.qt.setIfInBounds n q }
    else
      guard (j+16 ≤ stop)
      let mut h : Huff := {}
      let mut left := 1
      let mut count := 0
      for _ in [:16] do
        let v := read8 src j
        guard (v < 2*left)
        left := 2*left-v
        count := count+v
        h := { h with counts := h.counts.push v }
        j := j+1
      guard (count ≤ 256 && j+count ≤ stop)
      for _ in [:count] do
        h := { h with vals := h.vals.push (read8 src j) }
        j := j+1
      out := { out with ht := out.ht.setIfInBounds (4*kind+n) h }
  return out

def up (a b : Nat) := (a+b-1)/b

structure Comp where
  id : Nat
  q : Nat
  nx : Nat
  ny : Nat
  stride : Nat := 0
  base : Nat := 0
  levels : Array Nat := Array.replicate 64 16
  quant : Array Nat := #[]
  deriving Inhabited

structure Frame where
  w : Nat
  h : Nat
  mx : Nat
  my : Nat
  cols : Nat
  rows : Nat
  count : Nat
  comps : Array Comp
  progressive : Bool

def frame (src : ByteArray) (p stop : Nat) (prog : Bool) : Option Frame := do
  let h := u16be src (p+1)
  let w := u16be src (p+3)
  let n := read8 src (p+5)
  guard (read8 src p == 8 && w > 0 && h > 0 && w*h ≤ 16777216)
  guard ((n == 1 || n == 3 || n == 4) && stop == p+6+n*3)
  let mut comps : Array Comp := #[]
  let mut mx := 1
  let mut my := 1
  let mut units := 0
  for i in [:n] do
    let k := p+6+3*i
    let id := read8 src k
    let xy := read8 src (k+1)
    let q := read8 src (k+2)
    guard (xy/16 > 0 && xy/16 ≤ 4 && xy%16 > 0 && xy%16 ≤ 4 && q < 4)
    guard (!comps.any fun c => c.id == id)
    let nx := if n == 1 then 1 else xy/16
    let ny := if n == 1 then 1 else xy%16
    mx := max mx nx
    my := max my ny
    units := units+nx*ny
    comps := comps.push { id, q, nx, ny }
  guard (units ≤ 10)
  let cols := up w (8*mx)
  let rows := up h (8*my)
  let mut count := 0
  for i in [:n] do
    let c := comps[i]?.getD default
    comps := comps.setIfInBounds i { c with base := count, stride := cols*c.nx }
    count := count+cols*rows*c.nx*c.ny
  guard (count ≤ 1048576)
  return ⟨w,h,mx,my,cols,rows,count,comps,prog⟩

structure Part where
  i : Nat
  c : Comp
  dc : Huff
  ac : Huff

abbrev Blocks := Array (Array Int)

def entropy (s : Scan) (parts : Array Part) (cols rows dri : Nat) (init : Blocks) :
    Ent Blocks := do
  let mut out := init
  for m in [:cols*rows] do
    if dri > 0 && m > 0 && m%dri == 0 then
      let b ← get
      guard (b.eob == 0)
      let some (tag,pos) := marker b.src b.pos | failure
      guard (tag == 208 + (m/dri-1)%8)
      set ({ src := b.src, pos } : Bits)
    for part in parts do
      let c := part.c
      let nx := if parts.size == 1 then 1 else c.nx
      let ny := if parts.size == 1 then 1 else c.ny
      for y in [:ny] do
        for x in [:nx] do
          let j := c.base + (m/cols*ny+y)*c.stride + m%cols*nx+x
          let a ← block s part.i part.dc part.ac (out[j]?.getD #[])
          out := out.setIfInBounds j a
  guard ((← get).eob == 0)
  return out

def scan (src : ByteArray) (p stop : Nat) (t : Tables) (f : Frame) (a : Blocks) :
    Option (Frame × Blocks × Nat) := do
  let n := read8 src p
  guard (n > 0 && n ≤ f.comps.size && stop == p+4+2*n)
  let first := read8 src (stop-3)
  let last := read8 src (stop-2)
  let ahl := read8 src (stop-1)
  let hi := ahl/16
  let lo := ahl%16
  if f.progressive then
    guard (first ≤ last && last < 64 && hi ≤ 13 && lo ≤ 13 && (hi == 0 || hi == lo+1))
    guard (if first == 0 then last == 0 else n == 1)
  else
    guard (first == 0 && last == 63 && ahl == 0)
  let mut comps := f.comps
  let mut parts := #[]
  let mut cols := f.cols
  let mut rows := f.rows
  for j in [:n] do
    let id := read8 src (p+1+2*j)
    let sel := read8 src (p+2+2*j)
    guard (sel/16 < 4 && sel%16 < 4)
    let some i := comps.findIdx? (fun c => c.id == id) | none
    let mut c := comps[i]?.getD default
    if c.quant.isEmpty then
      guard (first == 0)
      let q := t.qt[c.q]?.getD #[]
      guard (!q.isEmpty)
      c := { c with quant := q }
    for k in [first:last+1] do
      guard (c.levels[k]?.getD 16 == (if hi == 0 then 16 else hi))
      c := { c with levels := c.levels.setIfInBounds k lo }
    comps := comps.setIfInBounds i c
    parts := parts.push (Part.mk i c (t.ht[sel/16]?.getD {}) (t.ht[4+sel%16]?.getD {}))
    if n == 1 then
      cols := up (f.w*c.nx) (8*f.mx)
      rows := up (f.h*c.ny) (8*f.my)
  let (out,b) ← (entropy ⟨first,last,hi,lo⟩ parts cols rows t.dri a).run {src, pos := stop}
  return ({ f with comps },out,b.pos)

structure Segment where
  tag : Nat
  dataPos : Nat
  stop : Nat

def segment (src : ByteArray) (pos : Nat) : Option Segment := do
  let mut start := pos
  for i in [pos:src.size] do
    if read8 src i == 255 then break
    start := i + 1
  let (tag,p) ← marker src start
  if tag == 217 then return ⟨tag,p,p⟩
  guard (tag ≥ 192 && (tag < 208 || tag > 216))
  let len := u16be src p
  guard (len ≥ 2 && p+len ≤ src.size)
  return ⟨tag,p+2,p+len⟩

def readPhoto (src : ByteArray) : Option (Frame × Blocks × Option Nat) := do
  guard (u16be src 0 == 0xffd8)
  let mut pos := 2
  let mut f : Option Frame := none
  let mut a : Blocks := #[]
  let mut t : Tables := {}
  for _ in [:src.size] do
    let ⟨tag,p,stop⟩ ← segment src pos
    pos := stop
    if tag == 217 then
      let some fr := f | none
      guard (fr.comps.all fun c => !c.quant.isEmpty)
      return (fr,a,t.adobe)
    else if tag == 192 || tag == 193 || tag == 194 then
      guard f.isNone
      let fr ← frame src p stop (tag == 194)
      f := some fr
      a := Array.replicate fr.count (Array.replicate 64 0)
    else if tag == 196 || tag == 219 then
      t ← tables src p stop (tag == 219) t
    else if tag == 221 then
      guard (p+2 == stop)
      t := { t with dri := u16be src p }
    else if tag == 218 then
      let some fr := f | none
      let (fr',a',next) ← scan src p stop t fr a
      f := some fr'
      a := a'
      pos := next
    else if tag == 238 && stop ≥ p+12 && u32be src p == 0x41646f62 && read8 src (p+4) == 101 then
      t := { t with adobe := some (read8 src (p+11)) }
    else
      guard ((224 ≤ tag && tag ≤ 239) || tag == 254)
  none

def zig : Array Nat := #[
   0, 1, 8,16, 9, 2, 3,10,
  17,24,32,25,18,11, 4, 5,
  12,19,26,33,40,48,41,34,
  27,20,13, 6, 7,14,21,28,
  35,42,49,56,57,50,43,36,
  29,22,15,23,30,37,44,51,
  58,59,52,45,38,31,39,46,
  53,60,61,54,47,55,62,63]

-- 2^14 times the normalized 1-D inverse cosine basis (DC normalized to 1).
def basis : Array Int := #[
  16384, 22725, 21407, 19266, 16384, 12873, 8867, 4520,
  16384, 19266, 8867, -4520, -16384, -22725, -21407, -12873,
  16384, 12873, -8867, -22725, -16384, 4520, 21407, 19266,
  16384, 4520, -21407, -12873, 16384, 19266, -8867, -22725,
  16384, -4520, -21407, 12873, 16384, -19266, -8867, 22725,
  16384, -12873, -8867, 22725, -16384, -4520, 21407, -19266,
  16384, -19266, 8867, 4520, -16384, 22725, -21407, 12873,
  16384, -22725, 21407, -19266, 16384, -12873, 8867, -4520]

def clamp (x : Int) : Nat := min 255 x.toNat

def dot (a : Array Int) (off step x : Nat) : Int := Id.run do
  let mut s : Int := 0
  for j in [:8] do
    s := s + a[off+step*j]?.getD 0 * basis[8*x+j]?.getD 0
  return s

def idct (a : Array Int) (q : Array Nat) : ByteArray := Id.run do
  let mut coeff := Array.replicate 64 (0 : Int)
  let mut constant := true
  for k in [:64] do
    let x := a[k]?.getD 0
    if x != 0 then
      if k != 0 then constant := false
      coeff := coeff.setIfInBounds (zig[k]?.getD 0) (x * (q[k]?.getD 0 : Nat))
  if constant then
    return ⟨Array.replicate 64 (byte (clamp (128+(coeff[0]?.getD 0+4)/8)))⟩
  let mut out := ByteArray.empty
  for y in [:8] do
    let mut row := #[]
    for u in [:8] do
      row := row.push ((dot coeff u 8 y + 2048)/4096)
    for x in [:8] do
      out := out.push (byte (clamp (128+(dot row 0 1 x + 262144)/524288)))
  return out

structure Plane where
  blocks : Array ByteArray
  stride : Nat
  nx : Nat
  ny : Nat
  w : Nat
  h : Nat
  deriving Inhabited

def plane (f : Frame) (a : Blocks) (c : Comp) : Plane := Id.run do
  let mut blocks := #[]
  for j in [c.base:c.base+c.stride*f.rows*c.ny] do
    blocks := blocks.push (idct (a[j]?.getD #[]) c.quant)
  return ⟨blocks,c.stride,c.nx,c.ny,up (f.w*c.nx) f.mx,up (f.h*c.ny) f.my⟩

def atXY (p : Plane) (x y : Nat) : Nat :=
  let b := p.blocks[y/8*p.stride+x/8]?.getD ByteArray.empty
  read8 b (y%8*8+x%8)

-- Interpolate at pixel centres, extending edge samples rather than block padding.
def sample (p : Plane) (f : Frame) (x y : Nat) : Nat :=
  if p.nx == f.mx && p.ny == f.my then atXY p x y else
  let dx := 2*f.mx
  let dy := 2*f.my
  let u := (2*x+1)*p.nx-f.mx
  let v := (2*y+1)*p.ny-f.my
  let i := u/dx
  let j := v/dy
  let r := u%dx
  let s := v%dy
  let right := min (i+1) (p.w-1)
  let below := min (j+1) (p.h-1)
  let top := atXY p i j*(dx-r) + atXY p right j*r
  let bottom := atXY p i below*(dx-r) + atXY p right below*r
  (top*(dy-s)+bottom*s+dx*dy/2)/(dx*dy)

def rgb (y cb cr : Nat) : Nat × Nat × Nat :=
  let u := (cb : Int) - 128
  let v := (cr : Int) - 128
  (clamp (y + (91881*v+32768)/65536),
   clamp (y + (32768-22554*u-46802*v)/65536),
   clamp (y + (116130*u+32768)/65536))

def render (f : Frame) (a : Blocks) (adobe : Option Nat) : Image := Id.run do
  let ps := f.comps.map (plane f a)
  let gray := ps.size == 1
  let cmyk := ps.size == 4
  let direct := adobe == some 0 || (adobe.isNone && (cmyk || f.comps.map Comp.id == #[82,71,66]))
  let p := ps[0]?.getD default
  let q := ps[1]?.getD default
  let r := ps[2]?.getD default
  let k := ps[3]?.getD default
  let mut pixels := ByteArray.empty
  for y in [:f.h] do
    for x in [:f.w] do
      let l := sample p f x y
      let (red,green,blue) := if gray then (l,l,l) else
        let u := sample q f x y
        let v := sample r f x y
        if direct then (l,u,v) else rgb l u v
      let black := if cmyk then sample k f x y else 255
      let conv := fun z => byte (if cmyk then
          ((if direct then z else 255-z)*black+127)/255 else z)
      pixels := (((pixels.push (conv red)).push (conv green)).push (conv blue)).push 255
  return ⟨f.w,f.h,pixels,if gray then "L8" else "Rgb8"⟩

def decode (src : ByteArray) : DecodeResult :=
  match readPhoto src with
  | some (f,a,adobe) => .ok (render f a adobe)
  | none => .error "Invalid, truncated or unsupported JPEG"

-- Skip entropy data without touching byte stuffing, padding or restart markers.
def scanEnd (src : ByteArray) (start : Nat) : Nat := Id.run do
  for i in [start:src.size] do
    if read8 src i == 255 then
      let n := read8 src (i+1)
      if n != 0 && n != 255 && (n < 208 || n > 215) then return i
  return src.size

def keepSegment (src : ByteArray) (o : Options) (s : Segment) : Bool :=
  let p := s.dataPos
  let key := u32be src p
  match s.tag with
  | 224 => key == 0x4a464946 -- JFIF
  | 225 => o.exif && key == 0x45786966
  | 226 => !o.stripIcc && key == 0x4943435f
  | 238 => key == 0x41646f62 -- Adobe color transform
  | 254 => false
  | n => n < 224 || n > 239

-- Metadata-only lossless optimization. Validate the compressed image before
-- copying whole ranges, so a damaged scan is not reported as a success.
def optimize (src : ByteArray) (o : Options) : Option ByteArray := do
  guard (readPhoto src).isSome
  let mut pos := 2
  let mut start := 0
  let mut out := ByteArray.empty
  for _ in [:src.size] do
    let s ← segment src pos
    if s.tag == 217 then return out ++ src.extract start s.stop
    if !keepSegment src o s then
      out := out ++ src.extract start pos
      start := s.stop
    pos := if s.tag == 218 then scanEnd src s.stop else s.stop
  none

end Caesium.Photo

