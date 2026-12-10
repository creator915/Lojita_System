import Std
namespace Tmd.Picture

private def pixelLimit : Nat := 2000000

-- Limit prefix scanning as well as decoded size; trailing animation frames need not fit.
private def scanLimit : Nat := 64 * 1024 * 1024

private def dimensions (w h : Nat) : Bool :=
  w != 0 && h != 0 && w <= pixelLimit && h <= pixelLimit && w * h <= pixelLimit

private structure Raster where
  w : Nat
  h : Nat
  pixels : Array Nat

-- Used only within checked input spans (including the initial format sniff).
private def octet (bs : ByteArray) (i : Nat) : Nat :=
  (bs[i]?.getD 0).toNat

private def le16 (bs : ByteArray) (i : Nat) : Nat :=
  octet bs i + 256 * octet bs (i+1)

private def le32 (bs : ByteArray) (i : Nat) : Nat :=
  le16 bs i + 65536 * le16 bs (i+2)

private def rgb (r g b : Nat) := (r * 256 + g) * 256 + b

private def channel (n m : Nat) := (n * 255 + m / 2) / m

private def decodeBmp (bs : ByteArray) : Option Raster := do
  guard (bs.size >= 26)
  let dib := le32 bs 14
  let core := dib == 12
  guard (core || dib == 40 || dib == 52 || dib == 56 || dib == 108 || dib == 124)
  guard (14 + dib <= bs.size)
  let offset := le32 bs 10
  let w := if core then le16 bs 18 else le32 bs 18
  let rawH := if core then le16 bs 20 else le32 bs 22
  let topDown := !core && rawH >= 2147483648
  let h := if topDown then 4294967296 - rawH else rawH
  guard (dimensions w h)
  guard (le16 bs (if core then 22 else 26) == 1)
  guard (core || le32 bs 30 == 0)
  let bits := le16 bs (if core then 24 else 28)
  guard (bits == 1 || bits == 4 || bits == 8 || bits == 16 || bits == 24 || bits == 32)
  let indexed := bits <= 8
  let used := if core then 0 else le32 bs 46
  let count := if indexed && used == 0 then 2^bits else used
  guard (!indexed || count <= 2^bits)
  let entrySize := if core then 3 else 4
  guard (14 + dib + count * entrySize <= offset)
  let stride := 4 * ((w * bits + 31) / 32)
  let limit := offset + h * stride
  let fileSize := le32 bs 2
  guard (limit <= bs.size && (fileSize == 0 || (limit <= fileSize && fileSize <= bs.size)))
  let mut pixels := Array.emptyWithCapacity (w*h)
  for y in [0:h] do
    let row := offset + (if topDown then y else h-1-y) * stride
    for x in [0:w] do
      let p := row + x * bits / 8
      if indexed then
        let k := (octet bs p >>> (8 - bits - (x * bits % 8))) % (2^bits)
        guard (k < count)
        let q := 14 + dib + k * entrySize
        pixels := pixels.push (rgb (octet bs (q+2)) (octet bs (q+1)) (octet bs q))
      else if bits == 16 then
        let v := le16 bs p
        pixels := pixels.push (rgb (channel (v / 1024 % 32) 31)
          (channel (v / 32 % 32) 31) (channel (v % 32) 31))
      else
        pixels := pixels.push (rgb (octet bs (p+2)) (octet bs (p+1)) (octet bs p))
  return ⟨w,h,pixels⟩

private def space (b : Nat) : Bool := b == 32 || (9 <= b && b <= 13)
private def digit (b : Nat) : Bool := 48 <= b && b <= 57

private def skipSpace (bs : ByteArray) : Nat → Nat → Bool → Nat
  | 0, p, _ => p
  | n+1, p, comment =>
    let b := octet bs p
    if comment then skipSpace bs n (p+1) (b != 10 && b != 13)
    else if b == 35 then skipSpace bs n (p+1) true
    else if space b then skipSpace bs n (p+1) false
    else p

private def lineEnd (bs : ByteArray) : Nat → Nat → Nat
  | 0, p => p
  | n+1, p => if octet bs p == 10 || octet bs p == 13 then p else lineEnd bs n (p+1)

private def digits (bs : ByteArray) (cap : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, p, v => some (v,p)
  | n+1, p, v =>
    let b := octet bs p
    if !digit b then some (v,p) else
      let next := 10*v + (b-48)
      if next > cap then none else digits bs cap n (p+1) next

private def number (bs : ByteArray) (stop p cap : Nat) : Option (Nat × Nat) := do
  let i := skipSpace bs (stop-p) p false
  guard (i < stop && digit (octet bs i))
  let (v,j) ← digits bs cap (stop-i) i 0
  guard (j == bs.size || (j < stop && (space (octet bs j) || octet bs j == 35)))
  return (v,j)

private def decodePpm (bs : ByteArray) (binary : Bool) : Option Raster := do
  let stop := min bs.size scanLimit
  guard (stop > 2 && (space (octet bs 2) || octet bs 2 == 35))
  let (w,p) ← number bs stop 2 pixelLimit
  let (h,p) ← number bs stop p pixelLimit
  guard (dimensions w h)
  let (m,p) ← number bs stop p 65535
  guard (m > 0)
  let n := w*h
  if binary then
    let p := if octet bs p == 35 then lineEnd bs (stop-p) p else p
    guard (p < stop && space (octet bs p))
    -- Exactly one separator: the next byte may itself be a space, LF, or '#'.
    let start := p+1
    let wide := m >= 256
    let step := if wide then 2 else 1
    guard (start + n*3*step <= stop)
    let sample := fun q => if wide then 256 * octet bs q + octet bs (q+1) else octet bs q
    let mut pixels := Array.emptyWithCapacity n
    for i in [0:n] do
      let q := start + i*3*step
      let r := sample q
      let g := sample (q+step)
      let b := sample (q+2*step)
      guard (r <= m && g <= m && b <= m)
      pixels := pixels.push (rgb (channel r m) (channel g m) (channel b m))
    return ⟨w,h,pixels⟩
  else
    guard (3*n <= stop-p)
    let mut pos := p
    let mut pixels := Array.emptyWithCapacity n
    for _ in [0:n] do
      let (r,q) ← number bs stop pos m
      let (g,q) ← number bs stop q m
      let (b,q) ← number bs stop q m
      pixels := pixels.push (rgb (channel r m) (channel g m) (channel b m))
      pos := q
    return ⟨w,h,pixels⟩

-- GIF data are length-prefixed sub-blocks, not a concatenated byte string.
-- Skip a sequence including its mandatory terminator without copying payloads.
private def skipBlocks (bs : ByteArray) (stop : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, p => do
    guard (p < stop)
    let n := octet bs p
    let next := p+1+n
    guard (next <= stop)
    if n == 0 then return next else skipBlocks bs stop fuel next

private def gifTable (bs : ByteArray) (stop p flags : Nat) : Option (Array Nat × Nat) := do
  if flags < 128 then return (#[], p)
  let n := 2^((flags % 8)+1)
  guard (p+3*n <= stop)
  let mut colors := Array.emptyWithCapacity n
  for i in [0:n] do
    let q := p+3*i
    colors := colors.push (rgb (octet bs q) (octet bs (q+1)) (octet bs (q+2)))
  return (colors,p+3*n)

-- Returns the first image descriptor and the transparency in scope for it.
private def imageBlock (bs : ByteArray) (stop : Nat) :
    Nat → Nat → Option Nat → Option (Nat × Option Nat)
  | 0, _, _ => none
  | fuel+1, p, trans => do
    guard (p < stop)
    let tag := octet bs p
    if tag == 0x2c then return (p+1,trans)
    guard (tag == 0x21 && p+2 < stop)
    let label := octet bs (p+1)
    if label == 0xf9 then
      guard (p+8 <= stop && octet bs (p+2) == 4 && octet bs (p+7) == 0)
      let t := if octet bs (p+3) % 2 == 1 then some (octet bs (p+6)) else none
      imageBlock bs stop fuel (p+8) t
    else
      let next ← skipBlocks bs stop (stop-(p+2)) (p+2)
      -- Plain text, unlike a comment or an application extension, consumes a GCE.
      imageBlock bs stop fuel next (if label == 1 then none else trans)

private structure BitStream where
  pos : Nat          -- next payload byte, or next length byte when left = 0
  left : Nat
  bits : Nat         -- low nbits bits are live, least significant bit first
  nbits : Nat

private def feed (bs : ByteArray) (stop : Nat) (s : BitStream) : Option BitStream := do
  let (p,n) ← if s.left == 0 then do
      guard (s.pos < stop)
      let n := octet bs s.pos
      guard (n > 0 && s.pos+1+n <= stop)
      pure (s.pos+1,n)
    else pure (s.pos,s.left)
  guard (p < stop)
  return ⟨p+1,n-1,s.bits + (octet bs p <<< s.nbits),s.nbits+8⟩

private def readCode (bs : ByteArray) (stop width : Nat) (s : BitStream) :
    Option (Nat × BitStream) := do
  -- width <= 12, so at most two bytes are needed, even across sub-blocks.
  let s ← if s.nbits < width then feed bs stop s else some s
  let s ← if s.nbits < width then feed bs stop s else some s
  guard (s.nbits >= width)
  return (s.bits % (1 <<< width), { s with bits := s.bits >>> width, nbits := s.nbits-width })

-- A dictionary phrase is a span of the output already written. In particular
-- prevPhrase ++ [first currPhrase] is contiguous there. No recursive expansion
-- stack and no array of eagerly copied phrase strings are needed.
private def emit (clear code want prevLen : Nat) (dict : Array (Nat × Nat))
    (out : ByteArray) : Option ByteArray := do
  if code < clear then
    guard (out.size < want)
    return out.push code.toUInt8
  let (start,len) ← if code == clear+2+dict.size then do
      -- KwKwK: the last read overlaps the first byte just appended.
      guard (prevLen > 0 && prevLen <= out.size)
      pure (out.size-prevLen,prevLen+1)
    else dict[code-(clear+2)]?
  guard (out.size + len <= want)
  let mut buf := out
  for i in [0:len] do
    let v ← buf[start+i]?
    buf := buf.push v
  return buf

private def lzw (bs : ByteArray) (stop want initWidth clear : Nat) :
    Nat → BitStream → Nat → Nat → Array (Nat × Nat) → ByteArray → Option ByteArray
  | 0, _, _, _, _, _ => none
  | fuel+1, s, width, prevLen, dict, out => do
    let (code,s) ← readCode bs stop width s
    if code == clear then
      lzw bs stop want initWidth clear fuel s initWidth 0 #[] out
    else if code == clear+1 then
      guard (out.size == want)
      -- Don't interpret padding as another code. Still require a complete
      -- chain of image data blocks, not a truncated purported first frame.
      let next := s.pos + s.left
      let _ ← skipBlocks bs stop (stop-next) next
      return out
    else
      let pos := out.size
      let out ← emit clear code want prevLen dict out
      let next := clear+2+dict.size
      if prevLen != 0 && next < 4096 then
        let dict := dict.push (pos-prevLen,prevLen+1)
        let w := if width < 12 && next+1 == 1 <<< width then width+1 else width
        lzw bs stop want initWidth clear fuel s w (out.size-pos) dict out
      else
        -- Once full, the table stays frozen until an explicit clear.
        lzw bs stop want initWidth clear fuel s width (out.size-pos) dict out

-- Position of display row y in a GIF's serialized four-pass raster.
private def passRow (h y : Nat) : Nat :=
  if y % 8 == 0 then y/8
  else if y % 8 == 4 then (h+7)/8 + y/8
  else if y % 2 == 0 then (h+7)/8 + (h+3)/8 + y/4
  else (h+7)/8 + (h+3)/8 + (h+1)/4 + y/2

private def decodeGif (bs : ByteArray) : Option Raster := do
  let stop := min bs.size scanLimit
  guard (stop >= 13 && octet bs 2 == 70 && octet bs 3 == 56 &&
    (octet bs 4 == 55 || octet bs 4 == 57) && octet bs 5 == 97)
  let w := le16 bs 6
  let h := le16 bs 8
  guard (dimensions w h)
  let (globalTable,p) ← gifTable bs stop 13 (octet bs 10)
  let bg ← if globalTable.isEmpty then pure 0 else globalTable[octet bs 11]?
  let (d,trans) ← imageBlock bs stop (stop-p) p none
  guard (d+9 <= stop)
  let x0 := le16 bs d
  let y0 := le16 bs (d+2)
  let iw := le16 bs (d+4)
  let ih := le16 bs (d+6)
  guard (dimensions iw ih && x0+iw <= w && y0+ih <= h)
  let flags := octet bs (d+8)
  let interlace := flags / 64 % 2 == 1
  let (localTable,p) ← gifTable bs stop (d+9) flags
  let colors := if localTable.isEmpty then globalTable else localTable
  guard (!colors.isEmpty && p < stop)
  let m := octet bs p
  guard (2 <= m && m <= 8)
  let want := iw*ih
  -- One clear per pixel is fine; bound runs of gratuitous clears separately
  -- from output size. Later frames need not be scanned or decoded.
  let indices ← lzw bs stop want (m+1) (1 <<< m) (2*want+4096)
    ⟨p+1,0,0,0⟩ (m+1) 0 #[] (ByteArray.emptyWithCapacity want)
  let mut pixels := Array.emptyWithCapacity (w*h)
  for y in [0:h] do
    let fy := y-y0
    let row := (if interlace then passRow ih fy else fy) * iw
    for x in [0:w] do
      if y >= y0 && fy < ih && x >= x0 && x < x0+iw then
        let v ← indices[row+(x-x0)]?
        let c ← colors[v.toNat]?
        pixels := pixels.push (if trans == some v.toNat then bg else c)
      else pixels := pixels.push bg
  return ⟨w,h,pixels⟩

-- Fit in *pixel* coordinates first, so the last (possibly half-full) row
-- doesn't distort the aspect ratio. No enlargement or cropping.
private def fit (w h mw mh : Nat) : Nat × Nat :=
  if mw * h <= mh * w then (mw, max 1 (h*mw/w)) else (max 1 (w*mh/h), mh)

private def render (im : Raster) (width height : Nat) : Option (Array (Array (Nat × Nat))) := do
  let (w,h) := fit im.w im.h (min im.w width) (min im.h (2 * min height pixelLimit))
  let padded := 2*((h+1)/2)
  let (w,h) := if w * padded <= pixelLimit then (w,h)
    else fit im.w im.h (pixelLimit / padded) h
  let nr := (h+1)/2
  guard (w > 0 && h > 0 && w <= width && nr <= height && 2*w*nr <= pixelLimit)
  let mut rows := Array.emptyWithCapacity nr
  for row in [0:nr] do
    let ya := (4*row+1)*im.h/(2*h)
    let yb := (2 * min (2*row+1) (h-1) + 1)*im.h/(2*h)
    let mut cells := Array.emptyWithCapacity w
    for col in [0:w] do
      let x := (2*col+1)*im.w/(2*w)
      let a ← im.pixels[ya*im.w+x]?
      let b ← im.pixels[yb*im.w+x]?
      cells := cells.push (a,b)
    rows := rows.push cells
  return rows

/-- Decode the first GIF87a/89a image, a BI_RGB/CORE BMP, or a P3/P6 PPM.
Each output pair is (top 0xRRGGBB, bottom 0xRRGGBB) for one half-block cell.
Fits in the given terminal rectangle without enlargement, using nearest pixel
centers; repeats the final sample row for odd heights. Transparent GIF pixels
retain the logical background (black without a global palette).

Returns none for empty bounds, an unsupported format, or invalid/over-budget
first-image data. Both the source area and the output including its padding
are limited to 2,000,000 pixels. GIF and PPM only inspect the first 64 MiB. -/
def thumbnail (bs : ByteArray) (width height : Nat) : Option (Array (Array (Nat × Nat))) := do
  guard (width > 0 && height > 0 && bs.size >= 2)
  let im ← match octet bs 0, octet bs 1 with
    | 71, 73 => decodeGif bs
    | 66, 77 => decodeBmp bs
    | 80, 54 => decodePpm bs true
    | 80, 51 => decodePpm bs false
    | _, _ => none
  render im width height

end Tmd.Picture

