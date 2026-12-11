import Art.Base
namespace Art.Paint
open Art.Base

-- ASCII, starting at space; final box is the fallback. One byte per row,
-- top to bottom, with five stroke nodes (bit 4 on the left) and two descender rows.
def glyphs : Array Nat := #[
  0x000000000000000000, 0x040404040400040000, 0x0a0a0a000000000000, 0x0a0a1f0a1f0a0a0000,
  0x040f140e051e040000, 0x191902040813130000, 0x0c12100815120d0000, 0x040404000000000000,
  0x020408080804020000, 0x080402020204080000, 0x0004150e1504000000, 0x0004041f0404000000,
  0x000000000006040800, 0x0000001f0000000000, 0x000000000004040000, 0x010102040810100000,
  0x0e11111511110e0000, 0x040c040404041f0000, 0x0e11010204081f0000, 0x1e01010e01011e0000,
  0x02060a121f02020000, 0x1f10101e01011e0000, 0x0608101e11110e0000, 0x1f0102040808080000,
  0x0e11110e11110e0000, 0x0e11110f01020c0000, 0x000004000004000000, 0x000004000006040800,
  0x000204080402000000, 0x00001f001f00000000, 0x000804020408000000, 0x0e1101020400040000,
  0x0e11171517100e0000, 0x040a11111f11110000, 0x1e11111e11111e0000, 0x0e11101010110e0000,
  0x1c12111111121c0000, 0x1f10101e10101f0000, 0x1f10101e1010100000, 0x0e11101711110e0000,
  0x1111111f1111110000, 0x0e04040404040e0000, 0x0702020202120c0000, 0x111214181412110000,
  0x1010101010101f0000, 0x111b15151111110000, 0x111919151313110000, 0x0e11111111110e0000,
  0x1e11111e1010100000, 0x0e11111115120d0000, 0x1e11111e1412110000, 0x0f10100e01011e0000,
  0x1f0404040404040000, 0x1111111111110e0000, 0x1111110a0a04040000, 0x11111115151b110000,
  0x11110a040a11110000, 0x11110a040404040000, 0x1f01020408101f0000, 0x0e08080808080e0000,
  0x101008040201010000, 0x0e02020202020e0000, 0x040a11000000000000, 0x000000000000001f00,
  0x080400000000000000, 0x00000e010f110f0000, 0x10101e1111111e0000, 0x00000e1110110e0000,
  0x01010f1111110f0000, 0x00000e111f100e0000, 0x0304040f0404040000, 0x00000f1111110f010e,
  0x10101e111111110000, 0x04000c0404040e0000, 0x02000602020202020c, 0x101012141814120000,
  0x0c0404040404030000, 0x00001a151515150000, 0x00001e111111110000, 0x00000e1111110e0000,
  0x00001e1111111e1010, 0x00000f1111110f0101, 0x000016191010100000, 0x00000f100e011e0000,
  0x00081e080808060000, 0x0000111111110f0000, 0x000011110a0a040000, 0x0000111115150a0000,
  0x0000110a040a110000, 0x0000111111110f010e, 0x00001f0204081f0000, 0x030404080404030000,
  0x040404040404040400, 0x180404020404180000, 0x000008150200000000, 0x1f11111111111f0000]

def sq (x : Nat) := x*x
def diff (x y : Nat) := x-y + (y-x)

-- In each grid square, join adjacent nodes, joining diagonally only
-- across empty corners. Fade with squared distance to the nearest stroke.
def ink (g x y : Nat) : Nat := Id.run do
  let u := 40*x + 10
  let v := 36*(y-3)
  let i := u / 90
  let j := v / 90
  let on := fun (p q : Nat) => p > 0 && p ≤ 5 && q ≤ 9 &&
    ((g >>> ((9-q)*8 + (5-p))) &&& 1) == 1
  let a := on i j
  let b := on (i+1) j
  let c := on i (j+1)
  let d := on (i+1) (j+1)
  if !(a || b || c || d) then return 0
  if a && b && c && d then return 255
  let l := u % 90
  let r := 90-l
  let t := v % 90
  let s := 90-t
  let corner := fun (p h k : Bool) (dx dy : Nat) =>
    if !p then 4000 else if h && k then min (sq dx) (sq dy)
    else (if h then 0 else sq dx) + (if k then 0 else sq dy)
  let dist :=
    if a && d && !b && !c then sq (diff l t) / 2
    else if b && c && !a && !d then sq (diff r t) / 2
    else min (min (corner a b c l t) (corner b a d r t))
             (min (corner c d a l s) (corner d c b r s))
  return min 255 ((3050-dist)*255/2700)

def masks := glyphs.map fun g => Id.run do
  let mut m := Array.emptyWithCapacity 392
  for y in [:28] do
    for x in [:14] do m := m.push (ink g x y)
  return m

def coverage (n x y : Nat) : Nat := Id.run do
  if n ≥ 0x2800 && n ≤ 0x28ff then
    let k := #[0,3,1,4,2,5,6,7][2*(y/7)+x/7]?.getD 0
    if ((n >>> k) &&& 1) == 0 then return 0
    let d := sq (diff (x%7) 3) + sq (diff (y%7) 3)
    return min 255 ((8-d)*51)
  if n ≥ 0x2580 && n ≤ 0x259f then
    let z := n - 0x2580
    if z == 0 then return if y < 14 then 255 else 0
    if z ≤ 8 then return min 255 ((7*z-2*(27-y))*128)
    if z ≤ 15 then return min 255 ((7*(16-z)-4*x)*64)
    if z == 16 then return if x ≥ 7 then 255 else 0
    if z ≤ 19 then return 64*(z-16)
    if z == 20 then return min 255 ((7-2*y)*128)
    if z == 21 then return min 255 ((7-4*(13-x))*64)
    let q := #[4,8,1,13,9,7,11,2,6,14][z-22]?.getD 0
    return ((q >>> (y/14*2+x/7)) &&& 1)*255
  if n == 46 then
    return min 255 ((18 - (sq (diff (2*x) 13) + sq (diff (2*y) 40)))*18)
  let idx := if n ≥ 32 && n ≤ 126 then n-32 else 95
  return masks[idx]![14*y+x]!

-- Source-over with straight alpha; postpone rounding until after compositing.
def blend (fg bg : Pixel) (t : Nat) : Pixel :=
  let f := fg.a*t*255
  let b := bg.a*(65025-fg.a*t)
  let a := f+b
  let mix := fun x y => (x*f+y*b+a/2)/a
  ⟨mix fg.r bg.r, mix fg.g bg.g, mix fg.b bg.b, (a+32512)/65025⟩

abbrev Typeface := Nat → Array Nat

def paint (w h : Nat) (cells : Array (Char × Pixel)) (bg : Pixel) (custom : Option Typeface := none) : Image := Id.run do
  let width := w*14+10
  let height := h*28+10
  let mut px := Array.replicate (width*height) bg
  let mut cache : List (Nat × Array Nat) := []
  for i in [:min (w*h) cells.size] do
    let (ch, fg) := cells[i]!
    let n := ch.toNat
    if fg.a == 0 || n ≤ 32 || n == 160 || n == 0x2800 then continue
    let mut mask := #[]
    if let some glyph := custom then
      if let some saved := cache.lookup n then mask := saved
      else
        mask := glyph n
        cache := (n,mask) :: cache
    let base := (5+28*(i/w))*width+5+14*(i%w)
    for y in [:28] do
      for x in [:14] do
        let t := if mask.size == 392 then mask[14*y+x]?.getD 0 else coverage n x y
        if t > 0 then px := px.set! (base+y*width+x) (blend fg bg t)
  return ⟨width,height,px⟩

def append32 (bs : ByteArray) (n : Nat) : ByteArray :=
  (((bs.push (n >>> 24).toUInt8).push (n >>> 16).toUInt8).push
    (n >>> 8).toUInt8).push n.toUInt8

def crcTable : Array UInt32 := Id.run do
  let mut table := Array.emptyWithCapacity 256
  for i in [:256] do
    let mut c := i.toUInt32
    for _ in [:8] do
      c := (c >>> 1) ^^^ (if c &&& 1 == 1 then 0xedb88320 else 0)
    table := table.push c
  return table

def chunk (png : ByteArray) (tag : String) (body : ByteArray) : ByteArray := Id.run do
  let data := tag.toUTF8 ++ body
  let mut c : UInt32 := 0xffffffff
  for b in data do
    let idx := c.toUInt8 ^^^ b
    c := (c >>> 8) ^^^ crcTable[idx.toNat]!
  return append32 (append32 png body.size ++ data) (c ^^^ 0xffffffff).toNat

-- Deflate: a single fixed-Huffman block. The bit queue holds fewer than
-- eight pending bits, and each call adds at most nine.
structure Bits where
  out : ByteArray
  buf : Nat := 0
  count : Nat := 0

def Bits.put (s : Bits) (v n : Nat) : Bits :=
  let b := s.buf ||| (v <<< s.count)
  let k := s.count+n
  if k < 8 then ⟨s.out,b,k⟩
  else if k < 16 then ⟨s.out.push b.toUInt8,b >>> 8,k-8⟩
  else ⟨(s.out.push b.toUInt8).push (b >>> 8).toUInt8,0,0⟩

def codes : Array (Nat × Nat) := Id.run do
  let mut table := Array.emptyWithCapacity 286
  for i in [:286] do
    let (v,n) := if i < 144 then (48+i,8) else if i < 256 then (256+i,9)
      else if i < 280 then (i-256,7) else (192+i-280,8)
    let mut bits := 0
    for j in [:n] do bits := 2*bits + ((v >>> j) &&& 1)
    table := table.push (bits,n)
  return table

def Bits.symbol (s : Bits) (i : Nat) : Bits :=
  let (v,n) := codes[i]!
  s.put v n

def lengths : Array (Nat × Nat × Nat) := Id.run do
  let base := #[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,
                99,115,131,163,195,227,258]
  let mut table := Array.emptyWithCapacity 259
  let mut j := 0
  for n in [:259] do
    if j < 28 && n ≥ base[j+1]! then j := j+1
    table := table.push (257+j,n-base[j]!,if j == 28 then 0 else j/4-1)
  return table

-- Look back one pixel to compress runs. Distances 3 and 4 have reversed
-- five-bit codes 01000 and 11000 respectively, with no extra bits.
def zlib (data : ByteArray) (step : Nat) : ByteArray := Id.run do
  let mut s : Bits := {out := ⟨#[120,1]⟩, buf := 3, count := 3}
  let mut next := 0
  let mut a := 1
  let mut b := 0
  for i in [:data.size] do
    let v := data[i]!
    a := (a+v.toNat)%65521
    b := (b+a)%65521
    if i < next then continue
    let mut n := 0
    if i ≥ step && v == data[i-step]! then
      for j in [i:min (i+258) data.size] do
        if data[j]! != data[j-step]! then break
        n := n+1
    if n < 3 then
      s := s.symbol v.toNat
    else
      let (sym,extra,k) := lengths[n]!
      s := ((s.symbol sym).put extra k).put (if step == 3 then 8 else 24) 5
      next := i+n
  s := (s.symbol 256).put 0 7
  return append32 s.out (b*65536+a)

def encode (im : Image) : ByteArray := Id.run do
  let w := max 1 im.w
  let h := max 1 im.h
  let alpha := im.pixels.size < w*h || im.pixels.any (fun p => p.a != 255)
  let step := if alpha then 4 else 3
  let mut raw := ByteArray.emptyWithCapacity ((w*step+1)*h)
  for y in [:h] do
    raw := raw.push 0
    for x in [:w] do
      let p := im.atXY x y
      raw := ((raw.push p.r.toUInt8).push p.g.toUInt8).push p.b.toUInt8
      if alpha then raw := raw.push p.a.toUInt8
  let sig : ByteArray := ⟨#[137,80,78,71,13,10,26,10]⟩
  let hdr := append32 (append32 ByteArray.empty w) h
  let head := hdr ++ ⟨#[8, if alpha then 6 else 2, 0,0,0]⟩
  let png := chunk sig "IHDR" head
  return chunk (chunk png "IDAT" (zlib raw step)) "IEND" ByteArray.empty

end Art.Paint
