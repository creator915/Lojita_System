import Pix.Types
namespace Pix.Tiff
open Pix.Types

private def bad (s : String) := "tiff: invalid format: " ++ s
private def unsupported (s : String) := "tiff: unsupported feature: " ++ s
private def shortData := bad "not enough pixel data"

-- Classic TIFF: leave vectors such as StripOffsets as views into the input.
private structure Field where
  pos : Nat := 0
  count : Nat := 0
  stride : Nat := 0
  deriving Inhabited

private structure Directory where
  bs : ByteArray
  little : Bool
  fields : Array Field

private def Directory.field (d : Directory) (tag : Nat) : Field :=
  d.fields[tag]?.getD {}

private def Directory.val (d : Directory) (tag : Nat) (idx : Nat := 0) : Nat :=
  let f := d.field tag
  if idx >= f.count then 0 else
  let p := f.pos + idx * f.stride
  if f.stride == 1 then byte d.bs p
  else if f.stride == 2 then (if d.little then le16 else be16) d.bs p
  else (if d.little then le32 else be32) d.bs p

private def readDirectory (bs : ByteArray) : Except String Directory := do
  if bs.size < 8 then throw "unexpected EOF"
  let little := be32 bs 0 == 0x49492a00
  if !little && be32 bs 0 != 0x4d4d002a then throw (bad "malformed header")
  let u16 := (if little then le16 else be16) bs
  let u32 := (if little then le32 else be32) bs
  let start := u32 4
  if start + 2 > bs.size then throw (if bs.size == 8 then "EOF" else "unexpected EOF")
  let n := u16 start
  if start + 2 + 12 * n > bs.size then
    throw (if max 8 (start+2) == bs.size then "EOF" else "unexpected EOF")
  let mut fields : Array Field := Array.replicate 340 {}
  let mut prev := 0
  for i in [0:n] do
    let p := start + 2 + i * 12
    let tag := u16 p
    if tag <= prev then throw (bad "tags are not sorted in ascending order")
    prev := tag
    if ![256,257,258,259,262,266,273,277,278,279,284,317,320,322,323,324,325,338,339].contains tag then
      continue
    let stride ← match u16 (p+2) with
      | 1 => pure 1
      | 3 => pure 2
      | 4 => pure 4
      | _ => throw (bad "data type")
    let count := u32 (p+4)
    let len := count * stride
    let pos := if len <= 4 then p+8 else u32 (p+8)
    if pos + len > bs.size then throw "EOF"
    fields := fields.setIfInBounds tag ⟨pos,count,stride⟩
  return ⟨bs,little,fields⟩

-- PackBits runs and TIFF LZW are both bounded by the decoded block size.
private def unpack (src : ByteArray) (need : Nat) : Except String ByteArray := do
  let mut out := ByteArray.empty
  let mut i := 0
  for _ in [0:src.size] do
    if out.size == need || i >= src.size then break
    let h := byte src i
    i := i+1
    if h < 128 then
      if i+h+1 > src.size then throw "unexpected EOF"
      for j in [0:min (h+1) (need-out.size)] do
        out := out.push (src[i+j]?.getD 0)
      i := i+h+1
    else if h > 128 then
      if i >= src.size then throw "unexpected EOF"
      let v := src[i]?.getD 0
      i := i+1
      for _ in [0:min (257-h) (need-out.size)] do
        out := out.push v
  if out.size < need then throw shortData
  return out

-- Entries refer to spans of decoded output. The new entry is the previous
-- span extended by the first byte of this one, contiguous by construction.
private def lzw (src : ByteArray) (need : Nat) : Except String ByteArray := do
  let mut out := ByteArray.empty
  let mut pos := 0
  let mut width := 9
  let mut table : Array (Nat × Nat) := #[]
  let mut prev := 0
  for _ in [0:src.size+1] do
    if out.size == need then return out
    if pos + width > src.size * 8 then throw "unexpected EOF"
    let i := pos / 8
    let window := be16 src i * 256 + byte src (i+2)
    let code := (window >>> (24 - pos%8 - width)) % (1 <<< width)
    pos := pos + width
    if code == 257 then break
    if code == 256 then
      table := #[]
      width := 9
      prev := out.size
      continue
    let start := out.size
    if code < 256 then
      out := out.push (UInt8.ofNat code)
    else
      let (off,len) ← match table[code-258]? with
        | some entry => pure entry
        | none =>
          if code == table.size+258 && prev < start then
            pure (prev, start-prev+1)
          else throw "lzw: invalid code"
      -- When code is the next dictionary index, the copy overlaps by one.
      for j in [0:min len (need-start)] do
        let b := out[off+j]?.getD 0
        out := out.push b
    if prev < start && table.size < 4096-258 then
      table := table.push (prev, start-prev+1)
      -- TIFF increases the width one code earlier than GIF.
      if width < 12 && table.size+259 == (1 <<< width) then width := width+1
    prev := start
  throw shortData

private structure Layout where
  w : Nat
  h : Nat
  photo : Nat
  depth : Nat
  samples : Nat
  little : Bool
  reverseBits : Bool
  predict : Bool
  premul : Bool
  palette : Array Pixel

private def layout (d : Directory) : Except String Layout := do
  let w := d.val 256
  let h := d.val 257
  if !validSize w h then throw (bad "invalid dimensions")
  if d.val 284 > 1 then throw (unsupported "planar configuration")
  let nf := (d.field 339).count
  if nf > 4 then throw (unsupported "sample format")
  for i in [0:nf] do
    if d.val 339 i != 1 then throw (unsupported "sample format")
  let photo := d.val 262
  let bits := (d.field 258).count
  let depth := if bits == 0 then 1 else d.val 258
  let mut samples := 1
  let mut palette := #[]
  if photo == 2 then
    if depth != 8 && depth != 16 then throw (unsupported "non-8/16-bit RGB image")
    if bits != 3 && bits != 4 then throw (bad "wrong number of samples for RGB")
    for i in [1:bits] do
      if d.val 258 i != depth then throw (unsupported "varying BitsPerSample")
    if bits == 4 && d.val 338 != 1 && d.val 338 != 2 then
      throw (bad "wrong number of samples for RGB")
    samples := bits
  else if photo == 0 || photo == 1 || photo == 3 then
    if d.val 277 > 1 then throw (unsupported "extra samples")
    if ![1,2,4,8,16].contains depth then throw (unsupported "bit depth")
    if photo == 3 then
      let n := (d.field 320).count
      if n == 0 || n%3 != 0 || n > 768 || depth > 8 then throw (bad "bad ColorMap length")
      let colors := n/3
      for i in [0:colors] do
        palette := palette.push (rgb (d.val 320 i / 256) (d.val 320 (colors+i) / 256)
          (d.val 320 (2*colors+i) / 256))
  else throw (unsupported "color model")
  let predict := d.val 317 == 2
  if predict && depth < 8 then throw (unsupported "horizontal predictor")
  return ⟨w,h,photo,depth,samples,d.little,d.val 266 == 2,predict,d.val 338 == 1,palette⟩

private def flipByte (b : Nat) : Nat :=
  let x := (b &&& 85)*2 + (b &&& 170)/2
  let y := (x &&& 51)*4 + (x &&& 204)/4
  (y%16)*16 + y/16

-- Sub-byte samples restart on a whole-byte boundary each row. Endianness
-- applies to words, not the sequence of channels.
private def sample (l : Layout) (block : ByteArray) (row i : Nat) : Nat :=
  if l.depth == 8 then byte block (row+i)
  else if l.depth == 16 then
    (if l.little then le16 else be16) block (row+2*i)
  else
    let bit := i*l.depth
    let b := byte block (row+bit/8)
    let x := if l.reverseBits then flipByte b else b
    (x >>> (8 - bit%8 - l.depth)) % (1 <<< l.depth)

private def channel (l : Layout) (v : Nat) := if l.depth == 16 then v/256 else v

private def makeRGB (l : Layout) (r g b a : Nat) : Pixel :=
  if l.samples == 3 then rgb (channel l r) (channel l g) (channel l b)
  else if l.premul then
    if a == 0 then rgb 0 0 0 0 else
    let f := fun (c : Nat) => min 255 (c*65535/a/256)
    rgb (f r) (f g) (f b) (channel l a)
  else rgb (channel l r) (channel l g) (channel l b) (channel l a)

private def drawBlock (l : Layout) (tiled : Bool) (x0 y0 bw bh stride : Nat)
    (raw : ByteArray) (dest : Array Pixel) : Except String (Array Pixel) := do
  let modulus := 1 <<< l.depth
  let mut dst := dest
  for y in [0:min bh (l.h-y0)] do
    let row := y*stride
    let mut r := 0
    let mut g := 0
    let mut b := 0
    let mut a := 0
    for x in [0:min bw (l.w-x0)] do
      let off := l.samples*x
      let read := fun (j prev : Nat) =>
        let v := sample l raw row (off+j)
        if l.predict then (v+prev)%modulus else v
      r := read 0 r
      let px ← if l.photo == 2 then do
          g := read 1 g
          b := read 2 b
          if l.samples == 4 then a := read 3 a
          pure (makeRGB l r g b a)
        else if l.photo == 3 then
          match l.palette[r]? with
          | some c => pure c
          | none => throw (bad "color index out of range")
        else
          let v := if l.photo == 0 then modulus-1-r else r
          let c := if l.depth < 8 then v*255/(modulus-1) else channel l v
          pure (rgb c c c)
      if tiled then
        dst := dst.setIfInBounds ((y0+y)*l.w + x0+x) px
      else
        dst := dst.push px
  return dst

private def decompress (inflate : ByteArray → Nat → Except String ByteArray)
    (compression : Nat) (src : ByteArray) (need : Nat) : Except String ByteArray :=
  match compression with
  | 0 | 1 => pure src
  | 5 => lzw src need
  | 8 | 32946 => inflate src need
  | 32773 => unpack src need
  | _ => throw (unsupported ("compression value " ++ toString compression))

-- Decode the first IFD only. The zlib callback receives the compressed
-- payload and the maximum expected output length for this strip or tile.
def decodeWith (inflate : ByteArray → Nat → Except String ByteArray)
    (bs : ByteArray) : Except String Raster := do
  let d ← readDirectory bs
  let l ← layout d
  let compression := d.val 259
  let tiled := d.val 322 != 0
  let offsets := if tiled then 324 else 273
  let counts := if tiled then 325 else 279
  let rows := d.val 278
  let bw := if tiled then d.val 322 else l.w
  let bh := if tiled then d.val 323 else if rows == 0 then l.h else min rows l.h
  if tiled && (bw < 8 || bh < 8) then throw (bad "tile size is too small")
  let nx := (l.w+bw-1)/bw
  let ny := (l.h+bh-1)/bh
  let blocks := nx*ny
  let implicitSize := blocks == 1 && (d.field counts).count == 0
  if (d.field offsets).count < blocks || (!implicitSize && (d.field counts).count < blocks) then
    throw (bad "inconsistent header")
  -- Bound padded tile area and aggregate compressed reads independently.
  -- In particular, offset vectors may point to the same bytes many times.
  if tiled && bw*bh*blocks > 33554432 then throw (bad "invalid dimensions")
  let stride := (bw*l.samples*l.depth+7)/8
  let mut budget := 268435456
  let mut pixels := #[]
  for k in [0:blocks] do
    let x := (k%nx)*bw
    let y := (k/nx)*bh
    let height := if tiled then bh else min bh (l.h-y)
    let need := stride*height
    let pos := d.val offsets k
    let len := if implicitSize then bs.size-pos else d.val counts k
    let n := if compression <= 1 then min len need else len
    if n > budget then throw (bad "inconsistent header")
    budget := budget - n
    if pos+n > bs.size then throw "EOF"
    let raw ← decompress inflate compression (bs.extract pos (pos+n)) need
    if raw.size < need then throw shortData
    if tiled && k == 0 then pixels := Array.replicate (l.w*l.h) (rgb 0 0 0 0)
    pixels ← drawBlock l tiled x y bw height stride raw pixels
  return ⟨l.w,l.h,pixels⟩

-- Standalone entry point for data not requiring zlib.
def decode (bs : ByteArray) : Except String Raster :=
  decodeWith (fun _ _ => throw (unsupported "Deflate compression")) bs

end Pix.Tiff

