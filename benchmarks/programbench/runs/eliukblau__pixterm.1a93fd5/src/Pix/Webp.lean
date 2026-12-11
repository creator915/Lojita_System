import Pix.Types
namespace Pix.Webp
open Pix.Types

-- VP8L reads low bits first. Each reader is bounded by its own RIFF chunk.
structure Bits where
  bs : ByteArray
  pos : Nat
  stop : Nat

abbrev L := StateT Bits (Except String)

def takeBits (n : Nat) : L Nat := do
  let s ← get
  if s.pos + n > s.stop || n > 24 then throw "unexpected EOF"
  set {s with pos := s.pos + n}
  return (le32 s.bs (s.pos / 8) >>> (s.pos % 8)) % (1 <<< n)

def badCode := "vp8l: invalid Huffman tree"
def invalid := "webp: invalid format"

-- Canonical Huffman codes. Store symbols ordered by length then by value.
structure Huff where
  count : Array Nat
  syms : Array Nat
  deriving Inhabited

def build (lens : Array Nat) : L Huff := do
  let mut count := #[0]
  let mut syms := #[]
  let mut slots := 1
  for k in [1:16] do
    let n := syms.size
    for i in [0:lens.size] do
      if lens[i]? == some k then syms := syms.push i
    let c := syms.size - n
    if c > slots * 2 then throw badCode
    slots := slots * 2 - c
    count := count.push c
  if slots != 0 && syms.size != 1 then throw badCode
  return ⟨count, syms⟩

def symbol (t : Huff) : L Nat := do
  if t.syms.size == 1 then return t.syms[0]?.getD 0
  let mut v := 0
  let mut off := 0
  for k in [1:16] do
    v := v * 2 + (← takeBits 1)
    let n := t.count[k]?.getD 0
    if v < n then return t.syms[off+v]?.getD 0
    v := v - n
    off := off + n
  throw badCode

def readTree (size : Nat) : L Huff := do
  if (← takeBits 1) == 1 then
    let two ← takeBits 1
    let a ← takeBits (if (← takeBits 1) == 1 then 8 else 1)
    if a >= size then throw badCode
    if two == 0 then return ⟨#[], #[a]⟩
    let b ← takeBits 8
    if b >= size || b == a then throw badCode
    return ⟨#[0,2], #[min a b, max a b]⟩
  let order := #[17,18,0,1,2,3,4,5,16,6,7,8,9,10,11,12,13,14,15]
  let mut cl := Array.replicate 19 0
  let n := 4 + (← takeBits 4)
  for i in [0:n] do
    cl := cl.setIfInBounds (order[i]?.getD 0) (← takeBits 3)
  let t ← build cl
  let mut limit := size
  if (← takeBits 1) == 1 then
    limit := 2 + (← takeBits (2 + 2 * (← takeBits 3)))
    if limit > size then throw badCode
  let mut lengths := #[]
  let mut prev := 8
  for _ in [0:limit] do
    if lengths.size == size then break
    let c ← symbol t
    if c < 16 then
      if c != 0 then prev := c
      lengths := lengths.push c
    else
      let copies := (if c == 18 then 11 else 3) +
        (← takeBits (if c == 16 then 2 else if c == 17 then 3 else 7))
      if lengths.size + copies > size then throw badCode
      for _ in [0:copies] do
        lengths := lengths.push (if c == 16 then prev else 0)
  build lengths

def lenValue (c : Nat) : L Nat := do
  if c < 4 then return c + 1
  let n := c / 2 - 1
  return ((2 + c % 2) <<< n) + (← takeBits n) + 1

def offsets : Array Nat := #[
   0x18, 0x07, 0x17, 0x19, 0x28, 0x06, 0x27, 0x29, 0x16, 0x1a,
   0x26, 0x2a, 0x38, 0x05, 0x37, 0x39, 0x15, 0x1b, 0x36, 0x3a,
   0x25, 0x2b, 0x48, 0x04, 0x47, 0x49, 0x14, 0x1c, 0x35, 0x3b,
   0x46, 0x4a, 0x24, 0x2c, 0x58, 0x45, 0x4b, 0x34, 0x3c, 0x03,
   0x57, 0x59, 0x13, 0x1d, 0x56, 0x5a, 0x23, 0x2d, 0x44, 0x4c,
   0x55, 0x5b, 0x33, 0x3d, 0x68, 0x02, 0x67, 0x69, 0x12, 0x1e,
   0x66, 0x6a, 0x22, 0x2e, 0x54, 0x5c, 0x43, 0x4d, 0x65, 0x6b,
   0x32, 0x3e, 0x78, 0x01, 0x77, 0x79, 0x53, 0x5d, 0x11, 0x1f,
   0x64, 0x6c, 0x42, 0x4e, 0x76, 0x7a, 0x21, 0x2f, 0x75, 0x7b,
   0x31, 0x3f, 0x63, 0x6d, 0x52, 0x5e, 0x00, 0x74, 0x7c, 0x41,
   0x4f, 0x10, 0x20, 0x62, 0x6e, 0x30, 0x73, 0x7d, 0x51, 0x5f,
   0x40, 0x72, 0x7e, 0x61, 0x6f, 0x50, 0x71, 0x7f, 0x60, 0x70]

def distance (w code : Nat) : Nat :=
  if code > 120 then code - 120 else
    let p := offsets[code-1]?.getD 0
    max 1 ((p / 16) * w + 8 - p % 16)

def zero := rgb 0 0 0 0

def cachePut (cache : Array Pixel) (bits : Nat) (p : Pixel) : Array Pixel :=
  if bits == 0 then cache else
    let argb := ((p.a * 256 + p.r) * 256 + p.g) * 256 + p.b
    cache.setIfInBounds ((argb * 0x1e35a7bd % 0x100000000) >>> (32-bits)) p

structure Group where
  green : Huff
  red : Huff
  blue : Huff
  alpha : Huff
  dist : Huff
  deriving Inhabited

def tile (map : Raster) (shift x y : Nat) : Pixel :=
  pixel map (x >>> shift) (y >>> shift)

def groupId (p : Pixel) := p.r * 256 + p.g

def body (w h bits shift : Nat) (groupsMap : Raster) : L Raster := do
  let cacheSize := if bits == 0 then 0 else 1 <<< bits
  let mut cache := Array.replicate cacheSize zero
  let groups := 1 + groupsMap.data.foldl (fun m p => max m (groupId p)) 0
  if groups > 4096 then throw invalid
  let mut tabs := #[]
  for _ in [0:groups] do
    let g ← readTree (280 + cacheSize)
    let r ← readTree 256
    let b ← readTree 256
    let a ← readTree 256
    let d ← readTree 40
    tabs := tabs.push (Group.mk g r b a d)
  let mut out := #[]
  for _ in [0:w*h] do
    let i := out.size
    if i == w*h then break
    let id := if shift == 0 then 0 else groupId (tile groupsMap shift (i%w) (i/w))
    let some t := tabs[id]? | throw invalid
    let c ← symbol t.green
    if 256 ≤ c && c < 280 then
      let n ← lenValue (c - 256)
      let back := distance w (← lenValue (← symbol t.dist))
      if back > i || i+n > w*h then throw "vp8l: invalid LZ77 parameters"
      for _ in [0:n] do
        let p := out[out.size-back]?.getD zero
        cache := cachePut cache bits p
        out := out.push p
    else
      let mut p := zero
      if c < 256 then
        let r ← symbol t.red
        let b ← symbol t.blue
        p := rgb r c b (← symbol t.alpha)
      else
        let some hit := cache[c-280]? | throw invalid
        p := hit
      cache := cachePut cache bits p
      out := out.push p
  return ⟨w,h,out⟩

def cacheBits : L Nat := do
  if (← takeBits 1) == 0 then return 0
  let n ← takeBits 4
  if n == 0 || n > 11 then throw "vp8l: invalid color cache parameters"
  return n

def blocks (n shift : Nat) := ((n-1) >>> shift) + 1

-- Transform maps and entropy images have neither transforms nor sub-maps.
def auxImage (w h : Nat) : L Raster := do
  body w h (← cacheBits) 0 default

def image (w h : Nat) : L Raster := do
  let bits ← cacheBits
  if (← takeBits 1) == 0 then body w h bits 0 default
  else
    let s := 2 + (← takeBits 3)
    let groupsMap ← auxImage (blocks w s) (blocks h s)
    body w h bits s groupsMap

def zipPixel (f : Nat → Nat → Nat) (p q : Pixel) : Pixel :=
  rgb (f p.r q.r) (f p.g q.g) (f p.b q.b) (f p.a q.a)

def plus := zipPixel fun a b => (a+b) % 256
def avg := zipPixel fun a b => (a+b) / 2

def sat (n : Int) : Nat := min 255 n.toNat

def diff (p q : Pixel) : Nat :=
  let d := fun (a b : Nat) => max a b - min a b
  d p.r q.r + d p.g q.g + d p.b q.b + d p.a q.a

def full (a b c : Nat) : Nat := min 255 (a+b-c)

def predict (mode : Nat) (l t tl tr : Pixel) : Pixel :=
  match mode with
  | 1 => l
  | 2 => t
  | 3 => tr
  | 4 => tl
  | 5 => avg (avg l tr) t
  | 6 => avg l tl
  | 7 => avg l t
  | 8 => avg tl t
  | 9 => avg t tr
  | 10 => avg (avg l tl) (avg t tr)
  | 11 => if diff t tl < diff l tl then l else t
  | 12 => rgb (full l.r t.r tl.r) (full l.g t.g tl.g)
              (full l.b t.b tl.b) (full l.a t.a tl.a)
  | 13 => zipPixel (fun a b => sat ((a : Int) + Int.tdiv ((a : Int) - b) 2)) (avg l t) tl
  | _ => rgb 0 0 0

def signed (x : Nat) : Int := if x < 128 then x else (x : Int) - 256

def delta (c x : Nat) : Nat := ((signed c * signed x / 32) % 256).toNat

def recolor (p c : Pixel) : Pixel :=
  let r := (p.r + delta c.b p.g) % 256
  rgb r p.g ((p.b + delta c.g p.g + delta c.r r) % 256) p.a

structure Change where
  kind : Nat
  width : Nat
  shift : Nat
  table : Raster

def undo (im : Raster) (ch : Change) : Raster := Id.run do
  let w := ch.width
  let mut out : Array Pixel := #[]
  for i in [0:w*im.h] do
    let x := i % w
    let y := i / w
    if ch.kind == 3 then
      let n := 8 >>> ch.shift
      let g := (pixel im (x >>> ch.shift) y).g
      let idx := (g >>> ((x * n) % 8)) % (1 <<< n)
      out := out.push (pixel ch.table idx 0)
    else
      let p := im.data[i]?.getD zero
      if ch.kind == 2 then
        out := out.push (rgb ((p.r+p.g)%256) p.g ((p.b+p.g)%256) p.a)
      else
        let c := tile ch.table ch.shift x y
        if ch.kind == 1 then
          out := out.push (recolor p c)
        else
          -- Right-edge top-right is the first reconstructed pixel of this row.
          let l := out[i-1]?.getD zero
          let t := out[i-w]?.getD zero
          let pred := if i == 0 then rgb 0 0 0 else if y == 0 then l
            else if x == 0 then t else predict c.g l t
              (out[i-w-1]?.getD zero) (out[i-w+1]?.getD zero)
          out := out.push (plus p pred)
  return ⟨w,im.h,out⟩

def lossless (w h : Nat) : L Raster := do
  let mut changes : List Change := []
  let mut width := w
  for _ in [0:5] do
    if (← takeBits 1) == 0 then break
    let k ← takeBits 2
    if changes.any (fun c => c.kind == k) then throw "vp8l: repeated transform"
    if k == 3 then
      let n := 1 + (← takeBits 8)
      let pal ← auxImage n 1
      let mut arr := #[]
      let mut p := zero
      for q in pal.data do
        p := plus p q
        arr := arr.push p
      let s := if n ≤ 2 then 3 else if n ≤ 4 then 2 else if n ≤ 16 then 1 else 0
      changes := ⟨k,width,s,⟨n,1,arr⟩⟩ :: changes
      width := blocks width s
    else if k == 2 then
      changes := ⟨k,width,0,default⟩ :: changes
    else
      let s := 2 + (← takeBits 3)
      let aux ← auxImage (blocks width s) (blocks h s)
      changes := ⟨k,width,s,aux⟩ :: changes
  let im ← image width h
  return changes.foldl undo im

def readL (bs : ByteArray) (i stop : Nat) : Except String Raster := do
  if stop < i+5 then throw "unexpected EOF"
  if byte bs i != 0x2f then throw "vp8l: invalid header"
  let size := le32 bs (i+1)
  if size >>> 29 != 0 then throw "vp8l: invalid version"
  let w := 1 + size % 16384
  let h := 1 + (size >>> 14) % 16384
  if !validSize w h then throw invalid
  return (← lossless w h ⟨bs,(i+5)*8,stop*8⟩).1

-- VP8 subset: key frames consisting of one DC-only 16x16 macroblock.
-- Binary range coder, most significant bit first, separate token partition.
def unsupported := "webp: unsupported VP8 frame"

structure Coder where
  bs : ByteArray
  pos : Nat
  stop : Nat
  range : Nat
  value : Nat

abbrev V := StateT Coder (Except String)

def vbit (prob : Nat := 128) : V Nat := do
  let s ← get
  let split := 1 + (((s.range - 1)*prob) >>> 8)
  let one := s.value >= split
  let mut r := if one then s.range - split else split
  let mut x := if one then s.value - split else s.value
  let mut i := s.pos
  for _ in [0:7] do
    if r >= 128 then break
    if i >= s.stop then throw "unexpected EOF"
    x := 2*x + (byte s.bs (i/8) >>> (7-i%8)) % 2
    r := r*2
    i := i+1
  set {s with range := r, value := x, pos := i}
  return if one then 1 else 0

def vnum (n : Nat) : V Nat := do
  let mut v := 0
  for _ in [0:n] do v := v*2 + (← vbit 128)
  return v

def vdelta (n : Nat) : V Int := do
  if (← vbit 128) == 0 then return 0
  let x : Int := ↑(← vnum n)
  return if (← vbit 128) == 1 then -x else x

def dcScale : Array Nat := #[
  4,5,6,7,8,9,10,10,11,12,13,14,15,16,17,17,
  18,19,20,20,21,21,22,22,23,23,24,25,25,26,27,28,
  29,30,31,32,33,34,35,36,37,37,38,39,40,41,42,43,
  44,45,46,46,47,48,49,50,51,52,53,54,55,56,57,58,
  59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,
  75,76,76,77,78,79,80,81,82,83,84,85,86,87,88,89,
  91,93,95,96,98,100,101,102,104,106,108,110,112,114,116,118,
  122,124,126,128,130,132,134,136,138,140,143,145,148,151,154,157]

structure Params where
  y : Nat
  uv : Nat
  probs : Array (Array Nat)

def header : V Params := do
  let _ ← vnum 2
  if (← vbit 128) != 0 then throw unsupported
  let _ ← vnum 10
  if (← vbit 128) == 1 then
    if (← vbit 128) == 1 then
      for _ in [0:8] do
        let _ ← vdelta 6
  if (← vnum 2) != 0 then throw unsupported
  let q : Int := ↑(← vnum 7)
  let _ ← vdelta 4
  let dy ← vdelta 4
  let _ ← vdelta 4
  let duv ← vdelta 4
  let _ ← vdelta 4
  let _ ← vbit 128
  -- Fast-forward the unchanged Y1/Y2 probability banks for the
  -- single-block profile. Other header layouts aren't supported.
  let s ← get
  if s.range != 128 || s.value != 0 then throw unsupported
  if s.pos+8 > s.stop then throw "unexpected EOF"
  let pair := 256 * byte s.bs (s.pos/8) + byte s.bs (s.pos/8+1)
  let reg := (pair >>> (8-s.pos%8)) % 256
  if reg >= 217 then throw unsupported
  set {s with range := 217, pos := s.pos+8, value := reg}
  let mut ps := #[#[253,9,248,251,207,208,255,192,128,128,128],
                  #[175,13,224,243,193,185,249,198,255,255,128],
                  #[73,17,171,221,161,179,236,167,254,234,128]]
  let update := #[#[186,251,250], #[234,251,244,254], #[251,251,243,253,254]]
  for i in [0:3] do
    let mut p := ps[i]?.getD #[]
    for j in [0:11] do
      if (← vbit ((update[i]?.getD #[])[j]?.getD 255)) == 1 then
        p := p.setIfInBounds j (← vnum 8)
    ps := ps.setIfInBounds i p
  let scale := fun (d : Int) => dcScale[min 127 (q+d).toNat]?.getD 4
  return ⟨scale dy, min 132 (scale duv), ps⟩

def categories : Array (Array Nat) :=
  #[#[159], #[165,145], #[173,148,140], #[176,155,140,135],
    #[180,157,141,134,130], #[254,254,243,230,196,177,153,140,133,130,129]]

def dc (p : Array Nat) (luma : Bool) : V Int := do
  let b := fun (i : Nat) => vbit (p[i]?.getD 128)
  if (← b 0) == 0 then return 0
  if (← b 1) == 0 then throw unsupported
  let mut n := 1
  if (← b 2) == 1 then
    if (← b 3) == 0 then
      n := 2
      if (← b 4) == 1 then n := 3 + (← b 5)
    else
      let mut c := 0
      if (← b 6) == 0 then c ← b 7
      else
        let h ← b 8
        c := 2 + h*2 + (← b (9+h))
      let mut m := 0
      for prob in categories[c]?.getD #[] do
        m := 2*m + (← vbit prob)
      n := (2 <<< c) + 3 + m
  let neg ← vbit 128
  let eob := if luma then (if n == 1 then 184 else 81) else (if n == 1 then 239 else 155)
  if (← vbit eob) != 0 then throw unsupported
  return if neg == 0 then (n : Int) else -(n : Int)

def chroma (p : Params) : V Int := do
  let x ← dc (p.probs[0]?.getD #[]) false
  for i in [1:4] do
    let ctx := if x == 0 then 0 else if i == 3 then 2 else 1
    if (← dc (p.probs[ctx]?.getD #[]) false) != x then throw unsupported
  return ↑(sat (128 + (x*p.uv+4)/8)) - (128 : Int)

def solid (p : Params) : V Pixel := do
  let c ← dc #[198,35,237,223,193,187,162,160,145,155,62] true
  for _ in [0:16] do
    if (← vbit 253) != 0 then throw unsupported
  let y := sat (128 + ((c*p.y*2+3)/8+4)/8)
  let u ← chroma p
  let v ← chroma p
  let channel := fun (d : Int) => sat ((y*65793 + d)/65536)
  return rgb (channel (91881*v)) (channel (-22554*u-46802*v)) (channel (116130*u))

def readV (bs : ByteArray) (i stop : Nat) : Except String Raster := do
  if stop < i+10 then throw "unexpected EOF"
  let tag := le32 bs i % 16777216
  if tag % 2 != 0 || le32 bs (i+3) % 16777216 != 0x2a019d then throw "vp8: invalid format"
  let w := le16 bs (i+6) % 16384
  let h := le16 bs (i+8) % 16384
  if !validSize w h then throw invalid
  if w > 16 || h > 16 then throw unsupported
  let j := i+10+(tag >>> 5)
  if j >= stop || j ≤ i+10 then throw "unexpected EOF"
  let (params,_) ← header ⟨bs,(i+11)*8,j*8,255,byte bs (i+10)⟩
  let (p,_) ← solid params ⟨bs,(j+1)*8,stop*8,255,byte bs j⟩
  return ⟨w,h,Array.replicate (w*h) p⟩

-- Extended WebP stores alpha separately from VP8, raw or as a
-- headerless lossless image whose green channel holds the residual.
def attachAlpha (im : Raster) (bs : ByteArray) (i stop : Nat) : Except String Raster := do
  if i >= stop then throw "unexpected EOF"
  let flags := byte bs i
  let filter := (flags / 4) % 4
  let mut compressed : Raster := default
  if flags % 4 == 1 then
    compressed := (← lossless im.w im.h ⟨bs,(i+1)*8,stop*8⟩).1
  else if flags % 4 != 0 then throw invalid
  else if i+1+im.data.size > stop then throw "unexpected EOF"
  let mut out : Array Pixel := #[]
  for j in [0:im.data.size] do
    let a := if flags % 4 == 0 then byte bs (i+1+j) else (compressed.data[j]?.getD zero).g
    let l := (out[j-1]?.getD zero).a
    let t := (out[j-im.w]?.getD zero).a
    let tl := (out[j-im.w-1]?.getD zero).a
    let pred := if j == 0 || filter == 0 then 0
      else if j < im.w then l else if j%im.w == 0 then t
      else if filter == 1 then l else if filter == 2 then t else full l t tl
    out := out.push { (im.data[j]?.getD zero) with a := (a+pred)%256 }
  return { im with data := out }

def decode (bs : ByteArray) : Except String Raster := do
  if bs.size < 12 then throw "unexpected EOF"
  if le32 bs 0 != 0x46464952 || le32 bs 8 != 0x50424557 then throw invalid
  let limit := le32 bs 4 + 8
  if limit < 12 then throw "riff: short chunk data"
  let mut pos := 12
  let mut extended := false
  let mut needAlpha := false
  let mut alpha : Option (Nat × Nat) := none
  for _ in [0:bs.size/8] do
    if pos == limit then break
    if pos+8 > min bs.size limit then throw "riff: short chunk header"
    let kind := le32 bs pos
    let n := le32 bs (pos+4)
    let i := pos+8
    let stop := i+n
    if stop > limit then throw "riff: list subchunk too long"
    if stop > bs.size then
      if kind == 0x4c385056 && i < bs.size && byte bs i != 47 then
        throw "vp8l: invalid header"
      if kind == 0x20385056 then
        let firstPartition := (le32 bs i % 16777216) >>> 5
        if [0,3,10,10+firstPartition].contains (bs.size-i) then throw "EOF"
      throw "unexpected EOF"
    match kind with
    | 0x4c385056 => -- VP8L
      if alpha.isSome then throw invalid
      return ← readL bs i stop
    | 0x20385056 => -- VP8
      if needAlpha && alpha.isNone then throw invalid
      let im ← readV bs i stop
      if let some (a,b) := alpha then return ← attachAlpha im bs a b
      return im
    | 0x58385056 => -- VP8X
      if extended || n != 10 then throw invalid
      extended := true
      needAlpha := byte bs i / 16 % 2 == 1
    | 0x48504c41 => -- ALPH
      if !needAlpha || alpha.isSome then throw invalid
      alpha := some (i,stop)
    | _ => pure ()
    pos := stop + n%2
  throw invalid

end Pix.Webp
