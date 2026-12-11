import Ty.Types
namespace Ty.Raster
open Ty.Types

private def put32 (b : ByteArray) (n : Nat) : ByteArray :=
  (((b.push (n >>> 24).toUInt8).push (n >>> 16).toUInt8).push
    (n >>> 8).toUInt8).push n.toUInt8

private def chunk (out : ByteArray) (tag : String) (data : ByteArray) : ByteArray := Id.run do
  let payload := tag.toUTF8 ++ data
  let mut crc : UInt32 := 0xffffffff
  for byte in payload do
    crc := crc ^^^ byte.toUInt32
    for _ in [:8] do
      crc := (crc >>> 1) ^^^ (if crc &&& 1 == 1 then 0xedb88320 else 0)
  return put32 (put32 out data.size ++ payload) (crc ^^^ 0xffffffff).toNat

-- A single final fixed-Huffman block. Bits within a code are reversed
-- before packing, unlike the little-endian extra bits of a length.
private structure Stream where
  buf : ByteArray := ⟨#[0x78, 1]⟩
  bits : Nat := 3
  used : Nat := 3
  a : Nat := 1
  b : Nat := 0

private def emit (s : Stream) (v n : Nat) : Stream := Id.run do
  let ⟨data, p, k, a, b⟩ := s
  let mut data := data
  let mut bits := p ||| (v <<< k)
  for _ in [:(k+n)/8] do
    data := data.push bits.toUInt8
    bits := bits >>> 8
  return ⟨data, bits, (k+n)%8, a, b⟩

private def code (s : Stream) (sym : Nat) : Stream := Id.run do
  let (v, n) := if sym < 144 then (48 + sym, 8)
    else if sym < 256 then (400 + sym - 144, 9)
    else if sym < 280 then (sym - 256, 7)
    else (192 + sym - 280, 8)
  let mut rev := 0
  for i in [:n] do
    rev := rev * 2 + ((v >>> i) &&& 1)
  return emit s rev n

-- Copy 4..256 bytes at distance four (distance symbol 00011).
private def copyPixels (s : Stream) (len : Nat) : Stream :=
  let t := len - 3
  let e := if t < 8 then 0 else if t < 16 then 1 else if t < 32 then 2
           else if t < 64 then 3 else if t < 128 then 4 else 5
  let sym := 257 + 4*e + (t >>> e)
  emit (emit (code s sym) (t % (1 <<< e)) e) 24 5

-- Sum the Adler contributions of n identical RGBA pixels in closed form.
private def runPixels (s : Stream) (c n : Nat) : Stream := Id.run do
  if n == 0 then return s
  let r := c >>> 24
  let g := (c >>> 16) &&& 255
  let b := (c >>> 8) &&& 255
  let a := c &&& 255
  let d := r+g+b+a
  let sum := (s.b + n*(4*s.a + 4*r+3*g+2*b+a) + 2*n*(n-1)*d) % 65521
  let mut z := { s with a := (s.a + n*d) % 65521, b := sum }
  z := code (code (code (code z r) g) b) a
  for _ in [:(n-1)/64] do z := copyPixels z 256
  let last := (n-1)%64
  if last != 0 then z := copyPixels z (last*4)
  return z

private def finish (s : Stream) : ByteArray :=
  let z := code s 256
  let data := if z.used == 0 then z.buf else z.buf.push z.bits.toUInt8
  put32 data (z.b * 65536 + z.a)

private def hexDigit (ch : Char) : Nat :=
  if ch.isDigit then ch.toNat - 48
  else if 'a' ≤ ch.toLower ∧ ch.toLower ≤ 'f' then ch.toLower.toNat - 87
  else 0

private def rgba (color : String) : Nat := Id.run do
  if color == "none" then return 0
  let digits := (color.toList.dropWhile (· == '#')).take 8
  let mut rgb := 0
  for ch in digits do
    let d := hexDigit ch
    rgb := if digits.length == 3 then rgb * 256 + 17*d else rgb * 16 + d
  return if digits.length == 8 then rgb else rgb * 256 + 255

-- Seven rows, low five bits of each byte, most significant row first.
private def glyph (c : Char) : Nat :=
  match c.toUpper with
  | ' ' => 0
  | 'A' => 0x0e11111f111111
  | 'B' => 0x1e11111e11111e
  | 'C' => 0x0f10101010100f
  | 'D' => 0x1e11111111111e
  | 'E' => 0x1f10101e10101f
  | 'F' => 0x1f10101e101010
  | 'G' => 0x0f10101711110f
  | 'H' => 0x1111111f111111
  | 'I' => 0x0e04040404040e
  | 'J' => 0x0702020202120c
  | 'K' => 0x11121418141211
  | 'L' => 0x1010101010101f
  | 'M' => 0x111b1515111111
  | 'N' => 0x11191513111111
  | 'O' => 0x0e11111111110e
  | 'P' => 0x1e11111e101010
  | 'Q' => 0x0e11111115120d
  | 'R' => 0x1e11111e141211
  | 'S' => 0x0f10100e01011e
  | 'T' => 0x1f040404040404
  | 'U' => 0x1111111111110e
  | 'V' => 0x11111111110a04
  | 'W' => 0x1111111515150a
  | 'X' => 0x11110a040a1111
  | 'Y' => 0x11110a04040404
  | 'Z' => 0x1f01020408101f
  | '0' => 0x0e11131519110e
  | '1' => 0x040c040404040e
  | '2' => 0x0e11010204081f
  | '3' => 0x1e01010e01011e
  | '4' => 0x02060a121f0202
  | '5' => 0x1f10101e01011e
  | '6' => 0x0e10101e11110e
  | '7' => 0x1f010202040408
  | '8' => 0x0e11110e11110e
  | '9' => 0x0e11110f01010e
  | '.' => 0x0606
  | ',' => 0x060408
  | ':' => 0x040400040400
  | '-' => 0x0e000000
  | '_' => 0x1f
  | '+' => 0x04041f040400
  | '=' => 0x1f001f0000
  | '/' => 0x01010204081010
  | '!' => 0x04040404040004
  | '(' => 0x02040808080402
  | ')' => 0x08040202020408
  | '?' => 0x0e110102040004
  | _ => 0x1f11111111111f

private def drawText (row : Array Nat) (line : String) (margin size dy : Nat) :
    Array Nat := Id.run do
  let step := max 1 ((size*6+4)/8)
  let ink := max 1 ((step*5)/6)
  let mut x := margin
  let mut row := row
  for ch in line do
    if x ≥ row.size then break
    let bits := glyph ch >>> ((6 - dy*7/size)*8)
    for i in [:min ink (row.size-x)] do
      if bits &&& (1 <<< (4 - i*5/ink)) != 0 then
        row := row.setIfInBounds (x+i) 255
    x := x + step
  return row

private def encodeRow (s : Stream) (row : Array Nat) : Stream := Id.run do
  let mut z := s
  let mut prev := 0
  let mut count := 0
  for px in row do
    if px != prev then
      z := runPixels z prev count
      count := 0
      prev := px
    count := count + 1
  return runPixels z prev count

def png (width height : Nat) (bg : String)
    (rects : List (Nat × Nat × Nat × Nat × String)) (lines : List String)
    (margin size : Nat) : String := Id.run do
  let width := min 8192 (max 1 width)
  let height := min (min 8192 (16777216 / width)) (max 1 height)
  let header := put32 (put32 ByteArray.empty width) height ++
    (⟨#[8,6,0,0,0]⟩ : ByteArray)
  let out := chunk ⟨#[137,80,78,71,13,10,26,10]⟩ "IHDR" header
  let paper := rgba bg
  let shapes := rects.filterMap fun (x,y,w,h,c) =>
    if x ≥ width || y ≥ height || w == 0 || h == 0 || c == "none" then none
    else some (x,y,min (x+w) width,min (y+h) height,rgba c)
  let pitch := max 1 (size + size / 4)
  let text := (lines.take ((height - margin) / pitch + 1)).toArray
  let mut z : Stream := {}
  for y in [:height] do
    -- PNG filter byte zero; no row buffer needed on blank scanlines.
    z := code {z with b := (z.a + z.b) % 65521} 0
    let mut row : Array Nat := #[]
    for (x,top,right,bottom,c) in shapes do
      if top ≤ y && y < bottom then
        if row.isEmpty then row := Array.replicate width paper
        for i in [x:right] do row := row.setIfInBounds i c
    let dy := (y-margin) % pitch
    if y ≥ margin && dy < size && margin < width then
      let line := text[(y-margin)/pitch]?.getD ""
      if !line.isEmpty then
        if row.isEmpty then row := Array.replicate width paper
        row := drawText row line margin size dy
    z := if row.isEmpty then runPixels z paper width else encodeRow z row
  let data := chunk (chunk out "IDAT" (finish z)) "IEND" ByteArray.empty
  let mut result := "\x00BIN\x00"
  for b in data do result := result.push (Char.ofNat b.toNat)
  return result

end Ty.Raster


