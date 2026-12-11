import Pix.Types
namespace Pix.Bitmap
open Pix.Types

def unsupported : String := "bmp: unsupported BMP image"

-- A 40-byte DIB uses BGRX, even if the fourth byte happens to be nonzero.
-- Only BITMAPV4HEADER and BITMAPV5HEADER can supply alpha here.
def bmp (bs : ByteArray) : Except String Raster := do
  if bs.size < 18 then throw "unexpected EOF"
  let off := le32 bs 10
  let dib := le32 bs 14
  if dib != 40 && dib != 108 && dib != 124 then throw unsupported
  let base := 14 + dib
  if bs.size < base then throw (if bs.size == 18 then "EOF" else "unexpected EOF")
  let w := le32 bs 18
  let rawH := le32 bs 22
  let topDown := rawH >= 2147483648
  let h := if topDown then 4294967296 - rawH else rawH
  if !validSize w h || le16 bs 26 != 1 then throw unsupported
  let bits := le16 bs 28
  let kind := le32 bs 30
  let masks := kind == 3 && dib > 40 && le32 bs 54 == 0xff0000 &&
    le32 bs 58 == 0xff00 && le32 bs 62 == 0xff && le32 bs 66 == 0xff000000
  if kind != 0 && !masks then throw unsupported
  if bits != 8 && bits != 24 && bits != 32 then throw unsupported
  let used := le32 bs 46
  let colors := if bits != 8 then 0 else if used == 0 then 256 else used
  if colors > 256 || off != base + 4 * colors then throw unsupported
  if bs.size < off then throw (if bs.size == base then "EOF" else "unexpected EOF")
  let step := bits / 8
  let stride := (w * step + 3) / 4 * 4
  if off + stride * h > bs.size then
    let part := (bs.size - off) % stride
    throw (if part == 0 || (bits == 8 && part == w) then "EOF" else "unexpected EOF")
  let mut data : Array Pixel := Array.emptyWithCapacity (w*h)
  for y in [:h] do
    let row := off + stride * (if topDown then y else h - 1 - y)
    for x in [:w] do
      let pos := row + x * step
      let idx := if bits == 8 then byte bs pos else 0
      if bits == 8 && idx >= colors then throw "bmp: invalid palette index"
      let p := if bits == 8 then base + 4 * idx else pos
      let a := if bits == 32 && dib > 40 then byte bs (p+3) else 255
      data := data.push (rgb (byte bs (p+2)) (byte bs (p+1)) (byte bs p) a)
  return ⟨w, h, data⟩

def shortGif : String := "gif: not enough image data"
def longGif : String := "gif: too much image data"
def badLzw : String := "gif: reading image data: lzw: invalid code"
def truncatedGif : String := "gif: reading image data: unexpected EOF"

-- Read GIF data sub-blocks directly, carrying leftover low-order bits across
-- boundaries. The dictionary stores offsets into the output: entry k spans
-- phrase k AND the first byte of phrase k+1. For k = hi the forward copy
-- therefore reads its own first byte on its last iteration (KwKwK).
def gifLzw (bs : ByteArray) (start count : Nat) : Except String ByteArray := do
  if start >= bs.size then throw truncatedGif
  let lit := byte bs start
  if lit < 2 || lit > 8 then
    throw ("gif: pixel size in bits out of range: " ++ toString lit)
  let clear := 1 <<< lit
  let stop := clear + 1
  let mut width := lit + 1
  let mut hi := stop
  let mut offsets := Array.replicate 4097 0
  let mut out := ByteArray.emptyWithCapacity count
  let mut pos := start + 1
  let mut limit := pos
  let mut left := 0
  let mut buf := 0
  -- Each iteration takes a byte or consumes at least three bits.
  for _ in [:4 * (bs.size - start) + 1] do
    if left < width then
      if pos == limit then
        if pos >= bs.size then throw truncatedGif
        let len := byte bs pos
        pos := pos + 1
        if len == 0 then
          -- A missing LZW stop is tolerated once every pixel was read.
          if out.size == count then return out
          throw shortGif
        limit := pos + len
        if limit > bs.size then throw truncatedGif
      buf := buf + (byte bs pos <<< left)
      left := left + 8
      pos := pos + 1
    else
      let code := buf % (1 <<< width)
      buf := buf >>> width
      left := left - width
      if code == clear then
        width := lit + 1
        hi := stop
      else if code == stop then
        if out.size != count then throw shortGif
        -- Discard unused bytes of the final sub-block. With an exactly
        -- consumed block, Go also tolerates one more nonempty block.
        if limit >= bs.size then throw truncatedGif
        if byte bs limit != 0 then
          if pos != limit then throw longGif
          let next := limit + 1 + byte bs limit
          if next >= bs.size then throw truncatedGif
          if byte bs next != 0 then throw longGif
        return out
      else
        let old := out.size
        if code < clear then
          if old >= count then throw longGif
          out := out.push code.toUInt8
        else
          if code > hi then throw badLzw
          let first := offsets[code]?.getD old
          let last := if code == hi then old else offsets[code+1]?.getD old
          if first >= old || first > last || last > old then throw badLzw
          if old + (last - first) + 1 > count then throw longGif
          for i in [first:last+1] do
            let b := byte out i
            out := out.push b.toUInt8
        if hi < 4096 then
          hi := hi + 1
          offsets := offsets.setIfInBounds hi old
          if width < 12 && hi == (1 <<< width) then width := width + 1
  throw truncatedGif

-- Input row corresponding to output row y in the four GIF interlace passes.
def gifRow (y h : Nat) : Nat :=
  if y % 2 == 1 then (h + 1) / 2 + y / 2
  else if y % 4 == 2 then (h + 3) / 4 + y / 4
  else if y % 8 == 4 then (h + 7) / 8 + y / 8
  else y / 8

def tableCount (flags : Nat) : Nat :=
  if flags < 128 then 0 else 2 <<< (flags % 8)

def badTable : String := "gif: reading color table: unexpected EOF"

-- As in gif.Decode, keep only the first image rectangle; its screen offset
-- is used for validation but does not add rows or columns to the raster.
def gifFrame (bs : ByteArray) (p globalCount transparent : Nat) : Except String Raster := do
  if p + 9 > bs.size then throw "gif: reading image descriptor: unexpected EOF"
  let w := le16 bs (p+4)
  let h := le16 bs (p+6)
  if le16 bs p + w > le16 bs 6 || le16 bs (p+2) + h > le16 bs 8 then
    throw "gif: frame bounds larger than image bounds"
  if !validSize w h then throw "gif: invalid image size"
  let flags := byte bs (p+8)
  let interlaced := flags &&& 64 != 0
  let localCount := tableCount flags
  let colors := if localCount > 0 then localCount else globalCount
  if colors == 0 then throw "gif: no color table"
  let table := if localCount > 0 then p+9 else 13
  let start := p + 9 + 3 * localCount
  if start > bs.size then throw badTable
  let indices ← gifLzw bs start (w*h)
  -- 256 means no transparency. Real indices outside the supplied table
  -- extend it with transparent black through the requested index.
  let size := if transparent < 256 then max colors (transparent+1) else colors
  let blank := rgb 0 0 0 0
  let mut palette : Array Pixel := Array.emptyWithCapacity size
  for i in [:size] do
    let j := table + 3*i
    if i == transparent || i >= colors then
      palette := palette.push blank
    else
      palette := palette.push (rgb (byte bs j) (byte bs (j+1)) (byte bs (j+2)))
  let mut data : Array Pixel := Array.emptyWithCapacity (w*h)
  for y in [:h] do
    let row := w * (if interlaced then gifRow y h else y)
    for x in [:w] do
      let some px := palette[byte indices (row+x)]? | throw "gif: invalid pixel value"
      data := data.push px
  return ⟨w, h, data⟩

def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

def hexByte (n : Nat) : String :=
  String.ofList [hexDigit (n / 16), hexDigit (n % 16)]

-- Extension payloads use length-prefixed sub-blocks and a zero terminator.
def skipBlocks (bs : ByteArray) (start : Nat) : Except String Nat := do
  let mut pos := start
  for _ in [:bs.size - start + 1] do
    if pos >= bs.size then throw "gif: reading block size: unexpected EOF"
    let n := byte bs pos
    pos := pos + 1 + n
    if pos > bs.size then throw "gif: reading block: unexpected EOF"
    if n == 0 then return pos
  throw "gif: reading block size: unexpected EOF"

def gif (bs : ByteArray) : Except String Raster := do
  if bs.size < 13 then throw "gif: reading header: unexpected EOF"
  let version := byte bs 4
  if byte bs 3 != 56 || (version != 55 && version != 57) || byte bs 5 != 97 then
    throw "gif: can't recognize format"
  let globalCount := tableCount (byte bs 10)
  let mut pos := 13 + 3 * globalCount
  if pos > bs.size then throw badTable
  let mut transparent := 256
  for _ in [:bs.size - pos + 1] do
    if pos >= bs.size then throw "gif: reading frames: unexpected EOF"
    let tag := byte bs pos
    pos := pos + 1
    if tag == 0x2c then return ← gifFrame bs pos globalCount transparent
    if tag == 0x3b then throw "gif: missing image data"
    if tag != 0x21 then throw ("gif: unknown block type: 0x" ++ hexByte tag)
    if pos >= bs.size then throw "gif: reading extension: unexpected EOF"
    let label := byte bs pos
    pos := pos + 1
    if label == 0xf9 then
      if pos+6 > bs.size then throw "gif: reading graphic control: unexpected EOF"
      if byte bs pos != 4 then
        throw ("gif: invalid graphic control extension block size: " ++ toString (byte bs pos))
      if byte bs (pos+1) % 2 == 1 then transparent := byte bs (pos+4)
      if byte bs (pos+5) != 0 then
        throw ("gif: invalid graphic control extension block terminator: " ++ toString (byte bs (pos+5)))
      pos := pos + 6
    else
      if label == 0x01 then
        pos := pos + 13
      else if label == 0xff then
        if pos >= bs.size then throw "gif: reading extension: unexpected EOF"
        pos := pos + 1 + byte bs pos
      else if label != 0xfe then
        throw ("gif: unknown extension 0x" ++ hexByte label)
      if pos > bs.size then throw "gif: reading extension: unexpected EOF"
      pos ← skipBlocks bs pos
  throw "gif: reading frames: unexpected EOF"

def decode (bs : ByteArray) : Except String Raster := do
  if byte bs 0 == 66 && byte bs 1 == 77 then return ← bmp bs
  if byte bs 0 == 71 && byte bs 1 == 73 && byte bs 2 == 70 then return ← gif bs
  throw "image: unknown format"

end Pix.Bitmap
