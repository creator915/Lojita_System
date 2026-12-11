import Pix.Types
namespace Pix.Jpeg
open Pix.Types

def invalid (s : String) := "invalid JPEG format: " ++ s
def unsupported (s : String) := "unsupported JPEG feature: " ++ s
def eof := "unexpected EOF"

abbrev Block := Array Int

-- Natural indices of coefficients in entropy order.
def zig : Array Nat := #[
   0, 1, 8,16, 9, 2, 3,10,17,24,32,25,18,11, 4, 5,
  12,19,26,33,40,48,41,34,27,20,13, 6, 7,14,21,28,
  35,42,49,56,57,50,43,36,29,22,15,23,30,37,44,51,
  58,59,52,45,38,31,39,46,53,60,61,54,47,55,62,63]

def atI (b : Block) (i : Nat) := b[i]?.getD 0
def zeroBlock : Block := Array.replicate 64 0
def clip (v : Int) : Nat := min 255 v.toNat

-- One butterfly on a row or column. Int division rounds toward
-- minus infinity, like an arithmetic right shift.
def butterfly (src : Block) (o d : Nat) (col : Bool) : Block :=
  let get := fun (i : Nat) => atI src (o + i*d)
  let scale : Int := if col then 256 else 2048
  let down := fun (x : Int) => if col then (x + 4) / 8 else x
  let a := get 0 * scale + (if col then 8192 else 128)
  let b := get 4 * scale
  let c := down (1108 * get 2 - 2676 * get 6)
  let e := down (2676 * get 2 + 1108 * get 6)
  let f := down (2841 * get 1 + 565 * get 7)
  let g := down (565 * get 1 - 2841 * get 7)
  let h := down (1609 * get 5 + 2408 * get 3)
  let i := down (2408 * get 5 - 1609 * get 3)
  let j := (181 * (f-h+g-i) + 128) / 256
  let k := (181 * (f-h-g+i) + 128) / 256
  let div : Int := if col then 16384 else 256
  #[(a+b+e+f+h)/div, (a-b+c+j)/div, (a-b-c+k)/div, (a+b-e+g+i)/div,
    (a+b-e-g-i)/div, (a-b-c-k)/div, (a-b+c-j)/div, (a+b+e-f-h)/div]

def idct (b q : Block) : ByteArray := Id.run do
  let mut a := zeroBlock
  let mut dcOnly := true
  for k in [:64] do
    let x := atI b k * atI q k
    if x != 0 then
      if k > 0 then dcOnly := false
      a := a.setIfInBounds (zig[k]?.getD 0) x
  if dcOnly then
    return ⟨Array.replicate 64 (clip (128 + (atI a 0 + 4) / 8)).toUInt8⟩
  let mut t := Array.emptyWithCapacity 64
  for r in [:8] do
    t := t ++ butterfly a (8*r) 1 false
  let mut out : Array UInt8 := Array.replicate 64 0
  for c in [:8] do
    let line := butterfly t c 8 true
    for r in [:8] do
      out := out.setIfInBounds (8*r+c) (clip (128 + atI line r)).toUInt8
  return ⟨out⟩

def ycc (y cb cr : Nat) : Pixel :=
  let yy := Int.ofNat y * 65793
  let u := Int.ofNat cb - 128
  let v := Int.ofNat cr - 128
  rgb (clip ((yy + 91881*v) / 65536))
      (clip ((yy - 22554*u - 46802*v) / 65536))
      (clip ((yy + 116130*u) / 65536))

structure Huff where
  counts : Array Nat := #[]
  vals : Array Nat := #[]
  deriving Inhabited

structure Bits where
  pos : Nat
  cur : Nat := 0
  left : Nat := 0
  dc : Block := #[0,0,0,0]
  eob : Nat := 0

abbrev Entropy := EStateM String Bits

def bit (bs : ByteArray) : Entropy Nat := do
  let s ← get
  if s.left != 0 then
    let l := s.left - 1
    set { s with left := l }
    return (s.cur >>> l) &&& 1
  if s.pos ≥ bs.size then throw (invalid "short Huffman data")
  let c := byte bs s.pos
  let mut pos := s.pos+1
  if c == 255 then
    if pos ≥ bs.size then throw (invalid "short Huffman data")
    if byte bs pos != 0 then throw (invalid "missing 0xff00 sequence")
    pos := pos+1
  set { s with pos := pos, cur := c, left := 7 }
  return c >>> 7

def bits (bs : ByteArray) (n : Nat) : Entropy Nat := do
  let mut x := 0
  for _ in [:n] do x := 2*x + (← bit bs)
  return x

def extend (bs : ByteArray) (n : Nat) : Entropy Int := do
  if n == 0 then return 0
  if n > 16 then throw (invalid "excessive DC component")
  let v ← bits bs n
  if v < 1 <<< (n-1) then return Int.ofNat v + 1 - Int.ofNat (1 <<< n)
  return Int.ofNat v

def symbol (bs : ByteArray) (h : Huff) : Entropy Nat := do
  if h.vals.isEmpty then throw (invalid "uninitialized Huffman table")
  let mut i := 0
  let mut code := 0
  for count in h.counts do
    code := 2*code + (← bit bs)
    if code < count then return h.vals[i+code]?.getD 0
    code := code - count
    i := i+count
  throw (invalid "bad Huffman code")

structure Comp where
  id : Nat
  h : Nat
  v : Nat
  q : Nat
  base : Nat
  stride : Nat
  deriving Inhabited

structure Decoder where
  w : Nat := 0
  h : Nat := 0
  nx : Nat := 0
  ny : Nat := 0
  comps : Array Comp := #[]
  progressive : Bool := false
  baseline : Bool := false
  restart : Nat := 0
  jfif : Bool := false
  adobe : Option Nat := none
  quant : Array Block := Array.replicate 4 zeroBlock
  ht : Array Huff := Array.replicate 8 {}
  blocks : Array Block := #[]
  scanned : Bool := false

def comp (d : Decoder) (n : Nat) := d.comps[n]?.getD default

def frame (bs : ByteArray) (d : Decoder) (m p n : Nat) : Except String Decoder := do
  if !d.comps.isEmpty then throw (invalid "multiple SOF markers")
  if n != 9 && n != 15 && n != 18 then throw (unsupported "number of components")
  if byte bs p != 8 then throw (unsupported "precision")
  let h := be16 bs (p+1)
  let w := be16 bs (p+3)
  let nc := byte bs (p+5)
  if 6+3*nc != n then throw (invalid "SOF has wrong length")
  if !validSize w h then throw (unsupported "image size")
  let mut cs : Array Comp := #[]
  let mut nx := 0
  let mut ny := 0
  let mut total := 0
  for j in [:nc] do
    let i := p+6+j*3
    let id := byte bs i
    if cs.any (fun c => c.id == id) then throw (invalid "repeated component identifier")
    let hv := byte bs (i+1)
    let q := byte bs (i+2)
    if q > 3 then throw (invalid "bad Tq value")
    let a := hv / 16
    let b := hv % 16
    if a == 0 || a > 4 || b == 0 || b > 4 then throw (invalid "luma/chroma subsampling ratio")
    if a == 3 || b == 3 then throw (unsupported "luma/chroma subsampling ratio")
    let x := if nc == 1 then 1 else a
    let y := if nc == 1 then 1 else b
    if j == 0 then
      nx := (w+8*x-1)/(8*x)
      ny := (h+8*y-1)/(8*y)
    else
      let first := cs[0]?.getD default
      let second := cs[1]?.getD default
      if first.h % x != 0 || first.v % y != 0 ||
         (j == 2 && (second.h != x || second.v != y)) ||
         (j == 3 && (first.h != x || first.v != y)) then
        throw (unsupported "luma/chroma subsampling ratio")
    cs := cs.push ⟨id,x,y,q,total,nx*x⟩
    total := total + nx*ny*x*y
  if total > 1100000 then throw (unsupported "image size")
  return { d with w, h, nx, ny, comps := cs, progressive := m == 194,
                  baseline := m == 192, blocks := Array.replicate total zeroBlock }

def quantTables (bs : ByteArray) (d : Decoder) (start stop : Nat) : Except String Decoder := do
  let mut tables := d.quant
  let mut p := start
  for _ in [:(stop-start)/65+1] do
    if p ≥ stop then break
    let t := byte bs p
    let k := t % 16
    if k > 3 then throw (invalid "bad Tq value")
    if t ≥ 32 then throw (invalid "bad Pq value")
    let step := t/16+1
    p := p+1
    if p + step*64 > stop then throw (invalid "DQT has wrong length")
    let mut q : Block := #[]
    for _ in [:64] do
      q := q.push (Int.ofNat (if step == 1 then byte bs p else be16 bs p))
      p := p+step
    tables := tables.setIfInBounds k q
  return { d with quant := tables }

def huffTables (bs : ByteArray) (d : Decoder) (start stop : Nat) : Except String Decoder := do
  let mut tables := d.ht
  let mut p := start
  for _ in [:(stop-start)/17+1] do
    if p ≥ stop then break
    if p+17 > stop then throw (invalid "DHT has wrong length")
    let t := byte bs p
    let k := t%16
    if t ≥ 32 then throw (invalid "bad Tc value")
    if k > 3 || (d.baseline && k > 1) then throw (invalid "bad Th value")
    let mut counts := #[]
    let mut n := 0
    for i in [:16] do
      let c := byte bs (p+i+1)
      counts := counts.push c
      n := n+c
    p := p+17
    if n == 0 then throw (invalid "Huffman table has zero length")
    if n > 256 then throw (invalid "Huffman table has excessive length")
    if p+n > stop then throw (invalid "DHT has wrong length")
    let mut vals := #[]
    for i in [:n] do vals := vals.push (byte bs (p+i))
    tables := tables.setIfInBounds (k+4*(t/16)) ⟨counts,vals⟩
    p := p+n
  return { d with ht := tables }

structure Channel where
  c : Comp
  index : Nat
  dc : Huff
  ac : Huff

structure Scan where
  channels : Array Channel
  ss : Nat
  se : Nat
  ah : Nat
  al : Nat

def scanHeader (bs : ByteArray) (d : Decoder) (p n : Nat) : Except String Scan := do
  let ns := byte bs p
  if d.comps.isEmpty then throw (invalid "missing SOF marker")
  if n < 6 || n != 4+2*ns || ns > d.comps.size then throw (invalid "SOS has wrong length")
  let mut cs : Array Channel := #[]
  let mut sum := 0
  for j in [:ns] do
    let id := byte bs (p+1+j*2)
    let sel := byte bs (p+2+j*2)
    let some i := d.comps.findIdx? (fun c => c.id == id)
      | throw (invalid "unknown component selector")
    if cs.any (fun c => c.index == i) then throw (invalid "repeated component selector")
    let dc := sel/16
    let ac := sel%16
    let lim := if d.baseline then 1 else 3
    if dc > lim then throw (invalid "bad Td value")
    if ac > lim then throw (invalid "bad Ta value")
    let c := comp d i
    sum := sum + c.h*c.v
    cs := cs.push ⟨c,i,d.ht[dc]?.getD {},d.ht[4+ac]?.getD {}⟩
  if ns > 1 && sum > 10 then throw (invalid "total sampling factors too large")
  if !d.progressive then return ⟨cs,0,63,0,0⟩
  let ss := byte bs (p+n-3)
  let se := byte bs (p+n-2)
  let ah := byte bs (p+n-1) / 16
  let al := byte bs (p+n-1) % 16
  if ss > se || se > 63 || (ss == 0 && se != 0) || (ss != 0 && ns != 1) then
    throw (invalid "bad spectral selection bounds")
  if ah != 0 && ah != al+1 then throw (invalid "bad successive approximation values")
  return ⟨cs,ss,se,ah,al⟩

def endRun (bs : ByteArray) (r : Nat) : Entropy Unit := do
  let low ← bits bs r
  modify fun s => { s with eob := (1 <<< r) + low - 1 }

def firstPass (bs : ByteArray) (scan : Scan) (ch : Channel) (b : Block) : Entropy Block := do
  let mut a := b
  let scale := Int.ofNat (1 <<< scan.al)
  if scan.ss == 0 then
    let diff ← extend bs (← symbol bs ch.dc)
    let pred := (← get).dc
    let x := atI pred ch.index + diff
    modify fun s => { s with dc := pred.setIfInBounds ch.index x }
    a := a.setIfInBounds 0 (x*scale)
  if scan.se == 0 then return a
  if (← get).eob > 0 then
    modify fun s => { s with eob := s.eob-1 }
    return a
  let mut k := max 1 scan.ss
  for _ in [:63] do
    if k > scan.se then break
    let rs ← symbol bs ch.ac
    let r := rs/16
    let size := rs%16
    if size != 0 then
      k := k+r
      if k > scan.se then throw (invalid "bad spectral selection bounds")
      let x ← extend bs size
      a := a.setIfInBounds k (x*scale)
      k := k+1
    else if r == 15 then
      k := k+16
    else
      endRun bs r
      break
  return a

-- A refinement run counts only zeros: old nonzeros consume a correction
-- bit even when traversed in a ZRL or an end-of-band run.
def refinePass (bs : ByteArray) (scan : Scan) (ch : Channel) (b : Block) : Entropy Block := do
  let step := Int.ofNat (1 <<< scan.al)
  if scan.ss == 0 then
    let v := atI b 0
    let add ← bit bs
    if add == 1 && (v/step)%2 == 0 then return b.setIfInBounds 0 (v+step)
    return b
  let mut a := b
  let mut zeros := 0
  let mut newVal : Int := 0
  let mut ended : Bool := (← get).eob > 0
  if ended then modify fun s => { s with eob := s.eob-1 }
  for k in [scan.ss:scan.se+1] do
    if !ended && zeros == 0 && newVal == 0 then
      let rs ← symbol bs ch.ac
      let r := rs/16
      if rs%16 == 1 then
        zeros := r
        newVal := if (← bit bs) == 1 then step else -step
      else if rs%16 != 0 then
        throw (invalid "unexpected Huffman code")
      else if r == 15 then
        zeros := 16
      else
        endRun bs r
        ended := true
    let x := atI a k
    if x != 0 then
      if (← bit bs) == 1 then
        a := a.setIfInBounds k (if x < 0 then x-step else x+step)
    else if zeros > 0 then
      zeros := zeros-1
    else if newVal != 0 then
      a := a.setIfInBounds k newVal
      newVal := 0
  if newVal != 0 || zeros > 0 then throw (invalid "too many coefficients")
  return a

def restartAt (bs : ByteArray) (expected : Nat) : Entropy Unit := do
  let mut p := (← get).pos
  for _ in [:bs.size-p] do
    if byte bs p != 255 || byte bs (p+1) != 255 then break
    p := p+1
  if p+2 > bs.size then throw eof
  if byte bs p != 255 || byte bs (p+1) != expected then throw (invalid "bad RST marker")
  set ({ pos := p+2 } : Bits)

def entropyData (bs : ByteArray) (d : Decoder) (scan : Scan) (blocks : Array Block) :
    Entropy (Array Block) := do
  let some head := scan.channels[0]? | throw (invalid "SOS has wrong length")
  let single := scan.channels.size == 1
  let w := 8 * (comp d 0).h
  let h := 8 * (comp d 0).v
  -- In a non-interleaved scan each MCU is a single block, without
  -- right/bottom padding to a multiple of the interleaved MCU size.
  let nx := if single then (d.w*head.c.h+w-1)/w else d.nx
  let ny := if single then (d.h*head.c.v+h-1)/h else d.ny
  let mut out := blocks
  for n in [:nx*ny] do
    if d.restart != 0 && n != 0 && n % d.restart == 0 then
      restartAt bs (208 + ((n / d.restart - 1) % 8))
    for ch in scan.channels do
      let c := ch.c
      let dx := if single then 1 else c.h
      let dy := if single then 1 else c.v
      let start := c.base + n/nx * dy * c.stride + n%nx * dx
      for i in [:dx*dy] do
        let index := start + i/dx*c.stride + i%dx
        let some b := out[index]? | throw (invalid "bad block index")
        out := out.setIfInBounds index #[]
        let data ← if scan.ah == 0 then firstPass bs scan ch b else refinePass bs scan ch b
        out := out.setIfInBounds index data
  return out

def processScan (bs : ByteArray) (d : Decoder) (p n : Nat) :
    Except String (Decoder × Nat) := do
  let scan ← scanHeader bs d p n
  let blocks := d.blocks
  let header := { d with blocks := #[], scanned := true }
  match (entropyData bs header scan blocks).run { pos := p+n } with
  | .error e _ => throw e
  | .ok out state => return ({ header with blocks := out }, state.pos)

def samples (d : Decoder) : Array ByteArray := Id.run do
  let mut out := Array.emptyWithCapacity d.blocks.size
  for c in d.comps do
    let q := d.quant[c.q]?.getD zeroBlock
    for i in [:c.stride*d.ny*c.v] do
      out := out.push (idct (d.blocks[c.base+i]?.getD zeroBlock) q)
  return out

def sample (data : Array ByteArray) (refC c : Comp) (x y : Nat) : Nat :=
  let u := x*c.h / refC.h
  let v := y*c.v / refC.v
  let b := data[c.base + v/8*c.stride + u/8]?.getD ByteArray.empty
  byte b (v%8*8 + u%8)

def render (d : Decoder) : Except String Raster := do
  if !d.scanned then throw (invalid "missing SOS marker")
  let four := d.comps.size == 4
  if four && d.adobe.isNone then throw (unsupported "unknown color model: 4-component JPEG image")
  let r := comp d 0
  let g := comp d 1
  let b := comp d 2
  let k := comp d 3
  let direct := !d.jfif && (d.adobe == some 0 || (r.id == 82 && g.id == 71 && b.id == 66))
  let data := samples d
  let mut pixels := Array.emptyWithCapacity (d.w*d.h)
  for y in [:d.h] do
    for x in [:d.w] do
      let a := sample data r r x y
      if d.comps.size == 1 then
        pixels := pixels.push (rgb a a a)
      else
        let u := sample data r g x y
        let v := sample data r b x y
        if four then
          let cmy := if d.adobe == some 0 then rgb (255-a) (255-u) (255-v) else ycc a u v
          let white := sample data r k x y * 257
          let intensity := fun (c : Nat) => (white - c*white/255) / 256
          pixels := pixels.push (rgb (intensity cmy.r) (intensity cmy.g) (intensity cmy.b))
        else
          pixels := pixels.push (if direct then rgb a u v else ycc a u v)
  return ⟨d.w,d.h,pixels⟩

def segment (bs : ByteArray) (d : Decoder) (m p n : Nat) : Except String Decoder := do
  match m with
  | 192 | 193 | 194 => frame bs d m p n
  | 196 => huffTables bs d p (p+n)
  | 219 => quantTables bs d p (p+n)
  | 221 =>
    if n != 2 then throw (invalid "DRI has wrong length")
    return { d with restart := be16 bs p }
  | 224 =>
    if n >= 5 && be32 bs p == 0x4a464946 && byte bs (p+4) == 0 then
      return { d with jfif := true }
    return d
  | 238 =>
    if n >= 12 && be32 bs p == 0x41646f62 && byte bs (p+4) == 101 then
      return { d with adobe := some (byte bs (p+11)) }
    return d
  | _ =>
    if (224 ≤ m && m ≤ 239) || m == 254 then return d
    if m < 192 then throw (invalid "unknown marker")
    throw (unsupported "unknown marker")

-- Every iteration consumes at least one byte, including fill and stray
-- bytes between markers. Entropy processing leaves p at the next marker.
def decode (bs : ByteArray) : Except String Raster := do
  if bs.size < 2 then throw eof
  if be16 bs 0 != 0xffd8 then throw (invalid "missing SOI marker")
  let mut d : Decoder := {}
  let mut p := 2
  for _ in [:bs.size] do
    if p+2 > bs.size then throw eof
    if byte bs p != 255 || byte bs (p+1) == 255 then
      p := p+1
      continue
    let m := byte bs (p+1)
    p := p+2
    if m == 0 || (208 ≤ m && m ≤ 215) then continue
    if m == 217 then return ← render d
    if p+2 > bs.size then throw eof
    let len := be16 bs p
    if len < 2 then throw (invalid "short segment length")
    if p+len > bs.size then throw eof
    if m == 218 then
      let pair ← processScan bs d (p+2) (len-2)
      d := pair.1
      p := pair.2
    else
      d ← segment bs d m (p+2) (len-2)
      p := p+len
  throw eof

end Pix.Jpeg
