import Std
namespace Tmd.Png

-- Bounds apply before allocating scanlines or output rows.
private def pixelLimit : Nat := 2000000
private def fileLimit : Nat := 32 * 1024 * 1024
private def blockLimit : Nat := 32768
private def chunkLimit : Nat := 65536

private def octet (b : ByteArray) (i : Nat) : Nat := (b[i]?.getD 0).toNat

private def be16 (b : ByteArray) (i : Nat) : Nat :=
  (octet b i <<< 8) + octet b (i+1)

private def be32 (b : ByteArray) (i : Nat) : Nat :=
  (be16 b i <<< 16) + be16 b (i+2)

-- Bit positions are absolute in the concatenated zlib stream. The limit
-- excludes the Adler trailer. A lookup may peek ahead, but not *consume*
-- trailer bits: every successful read checks its actual code length.
private structure Bits where
  data : ByteArray
  stop : Nat

private def peek (r : Bits) (p : Nat) : Nat :=
  let i := p / 8
  (octet r.data i + (octet r.data (i+1) <<< 8) + (octet r.data (i+2) <<< 16)) >>> (p % 8)

private def mask (n : Nat) : Nat := (1 <<< n) - 1

private def field (r : Bits) (p n : Nat) : Option (Nat × Nat) := do
  guard (p + n ≤ r.stop)
  return (peek r p &&& mask n, p+n)

private def reverseLow (x n : Nat) : Nat := Id.run do
  let mut a := 0
  for i in [:n] do
    a := a * 2 + ((x >>> i) &&& 1)
  return a

private structure Codes where
  longest : Nat
  shortMask : Nat
  quick : Array Nat
  first : Array Nat
  count : Array Nat
  offset : Array Nat
  symbols : Array Nat

-- Canonical codes, grouped by length then by symbol. Entries in the
-- short-prefix lookup pack (symbol, length); zero is a miss, not symbol 0.
private def mkCodes (lens : Array Nat) (needFull allowEmpty : Bool) : Option Codes := do
  let mut count := Array.replicate 16 0
  let mut longest := 0
  let mut used := 0
  for len in lens do
    guard (len ≤ 15)
    if len != 0 then
      count := count.set! len (count[len]! + 1)
      longest := max longest len
      used := used+1
  guard (used > 0 || allowEmpty)
  let mut first := Array.replicate 16 0
  let mut offset := Array.replicate 16 0
  let mut code := 0
  let mut slot := 0
  for len in [1:longest+1] do
    code := (code + count[len-1]!) * 2
    guard (code + count[len]! ≤ 1 <<< len)
    first := first.set! len code
    offset := offset.set! len slot
    slot := slot + count[len]!
  if used != 0 then
    guard (code + count[longest]! == 1 <<< longest ||
      (!needFull && longest == 1 && used == 1))
  let k := min 9 longest
  let mut quick := Array.replicate (1 <<< k) 0
  let mut symbols := Array.replicate used 0
  let mut next := offset
  for sym in [:lens.size] do
    let len := lens[sym]!
    if len != 0 then
      let i := next[len]!
      symbols := symbols.set! i sym
      next := next.set! len (i+1)
      if len ≤ k then
        let low := reverseLow (first[len]! + i - offset[len]!) len
        for j in [:(1 <<< (k-len))] do
          quick := quick.set! (low + (j <<< len)) ((sym <<< 4) + len)
  return ⟨longest, mask k, quick, first, count, offset, symbols⟩

private def symbol (t : Codes) (r : Bits) (p : Nat) : Option (Nat × Nat) := do
  let w := peek r p
  let entry := t.quick[w &&& t.shortMask]!
  if entry != 0 then
    let q := p + (entry &&& 15)
    guard (q ≤ r.stop)
    return (entry >>> 4, q)
  let mut code := 0
  for i in [:t.longest] do
    let n := i+1
    code := code*2 + ((w >>> i) &&& 1)
    let lo := t.first[n]!
    if lo ≤ code && code < lo + t.count[n]! then
      guard (p+n ≤ r.stop)
      return (t.symbols[t.offset[n]! + code - lo]!, p+n)
  none

private def fixedTrees : Option (Codes × Codes) := do
  let lens := (Array.replicate 144 8 ++ Array.replicate 112 9 ++
    Array.replicate 24 7 ++ Array.replicate 8 8)
  return (← mkCodes lens true false, ← mkCodes (Array.replicate 32 5) true false)

private def lengthOrder : Array Nat :=
  #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

private def dynamicTrees (r : Bits) (p : Nat) : Option ((Codes × Codes) × Nat) := do
  let (hl, p) ← field r p 5
  let (hd, p) ← field r p 5
  let (hc, p) ← field r p 4
  guard (hl ≤ 29)
  let nl := hl+257
  let total := nl + hd+1
  let mut cl := Array.replicate 19 0
  let mut pos := p
  for i in [:hc+4] do
    let (len, q) ← field r pos 3
    cl := cl.set! lengthOrder[i]! len
    pos := q
  let ct ← mkCodes cl true false
  let mut lens : Array Nat := #[]
  for _ in [:total] do
    if lens.size == total then break
    let (s,q) ← symbol ct r pos
    pos := q
    if s < 16 then
      lens := lens.push s
    else
      let (value, base, extra) ←
        if s == 16 then do
          let prev ← lens.back?
          pure (prev, 3, 2)
        else if s == 17 then pure (0, 3, 3)
        else pure (0, 11, 7)
      let (n,q') ← field r pos extra
      guard (lens.size + base+n ≤ total)
      for _ in [:base+n] do lens := lens.push value
      pos := q'
  guard (lens.size == total && lens[256]! != 0)
  let lt ← mkCodes (lens.extract 0 nl) false false
  let dt ← mkCodes (lens.extract nl total) false true
  return ((lt,dt), pos)

private def matchLen (s : Nat) (r : Bits) (p : Nat) : Option (Nat × Nat) := do
  guard (257 ≤ s && s ≤ 285)
  if s ≤ 264 then return (s-254, p)
  if s == 285 then return (258, p)
  let e := (s-261)/4
  let (x,q) ← field r p e
  return (3 + ((4 + (s-265)%4) <<< e) + x, q)

private def matchDist (s : Nat) (r : Bits) (p : Nat) : Option (Nat × Nat) := do
  guard (s < 30)
  if s < 4 then return (s+1, p)
  let e := s/2-1
  let (x,q) ← field r p e
  return (1 + ((2 + s%2) <<< e) + x, q)

-- Each iteration emits at least one byte or returns at end-of-block.
-- A copy reads from the growing output, including overlapping matches.
private def codedBlock (trees : Codes × Codes) (r : Bits) (p : Nat)
    (buf : ByteArray) (expected window : Nat) : Option (ByteArray × Nat) := do
  let mut out := buf
  let mut pos := p
  for _ in [:expected-buf.size+1] do
    let (s,q) ← symbol trees.1 r pos
    if s == 256 then return (out,q)
    if s < 256 then
      guard (out.size < expected)
      out := out.push (UInt8.ofNat s)
      pos := q
    else
      let (len,q) ← matchLen s r q
      let (ds,q) ← symbol trees.2 r q
      let (dist,q) ← matchDist ds r q
      guard (dist ≤ out.size && dist ≤ window && out.size+len ≤ expected)
      for _ in [:len] do
        let b := out[out.size-dist]?.getD 0
        out := out.push b
      pos := q
  none

private def storedBlock (r : Bits) (p : Nat) (out : ByteArray) (expected : Nat) :
    Option (ByteArray × Nat) := do
  let i := (p+7)/8
  guard ((i+4)*8 ≤ r.stop)
  let len := octet r.data i + (octet r.data (i+1) <<< 8)
  let inv := octet r.data (i+2) + (octet r.data (i+3) <<< 8)
  let q := (i+4+len)*8
  guard (len+inv == 65535 && q ≤ r.stop && out.size+len ≤ expected)
  return (r.data.copySlice (i+4) out out.size len false, q)

private def adler (bs : ByteArray) : Nat := Id.run do
  let mut a := 1
  let mut b := 0
  for x in bs do
    a := a + x.toNat
    if a ≥ 65521 then a := a-65521
    b := b+a
    if b ≥ 65521 then b := b-65521
  return (b <<< 16) + a

private def inflate (z : ByteArray) (expected : Nat) : Option ByteArray := do
  guard (z.size ≥ 6)
  let cmf := octet z 0
  guard (cmf % 16 == 8 && cmf / 16 ≤ 7 && (octet z 1 &&& 32) == 0 && be16 z 0 % 31 == 0)
  let window := 1 <<< (cmf/16 + 8)
  let r : Bits := ⟨z, (z.size-4)*8⟩
  let mut out := ByteArray.emptyWithCapacity expected
  let mut pos := 16
  for _ in [:blockLimit] do
    let (hdr,q) ← field r pos 3
    let (out',q') ← match hdr >>> 1 with
      | 0 => storedBlock r q out expected
      | 1 => do
        let t ← fixedTrees
        codedBlock t r q out expected window
      | 2 => do
        let (t,q) ← dynamicTrees r q
        codedBlock t r q out expected window
      | _ => none
    if hdr % 2 == 1 then
      guard ((q'+7)/8 == z.size-4 && out'.size == expected)
      guard (adler out' == be32 z (z.size-4))
      return out'
    out := out'
    pos := q'
  none

private def crcTable : Array Nat := Id.run do
  let mut t := #[]
  for i in [:256] do
    let mut v := i
    for _ in [:8] do
      v := if v % 2 == 0 then v >>> 1 else (v >>> 1) ^^^ 0xedb88320
    t := t.push v
  return t

private def chunkCRC (bs : ByteArray) (start stop : Nat) : Nat := Id.run do
  let mut c := 0xffffffff
  for i in [start:stop] do
    c := crcTable[(c ^^^ octet bs i) &&& 255]! ^^^ (c >>> 8)
  return c ^^^ 0xffffffff

private def rgb (r g b : Nat) : Nat := (r <<< 16) + (g <<< 8) + b

private def onBlack (v a : Nat) : Nat :=
  if a == 255 then v else if a == 0 then 0 else
    let dim := fun x => (x*a+127)/255
    rgb (dim (v >>> 16)) (dim ((v >>> 8) &&& 255)) (dim (v &&& 255))

private structure Format where
  w : Nat
  h : Nat
  depth : Nat
  color : Nat
  stride : Nat    -- PNG's filter bpp, rounded up to whole bytes
  rowBytes : Nat  -- excludes the per-row filter tag

private def header (bs : ByteArray) : Option Format := do
  guard (33 ≤ bs.size && bs.size ≤ fileLimit)
  guard (be32 bs 0 == 0x89504e47 && be32 bs 4 == 0x0d0a1a0a)
  guard (be32 bs 8 == 13 && be32 bs 12 == 0x49484452 && chunkCRC bs 12 29 == be32 bs 29)
  let w := be32 bs 16
  let h := be32 bs 20
  guard (w > 0 && h > 0 && w*h ≤ pixelLimit)
  let depth := octet bs 24
  let color := octet bs 25
  let channels ← match color with
    | 0 | 3 => pure 1
    | 2 => pure 3
    | 4 => pure 2
    | 6 => pure 4
    | _ => none
  guard (depth == 8 || ((color == 0 || color == 3) && (depth == 1 || depth == 2 || depth == 4)))
  guard (octet bs 26 == 0 && octet bs 27 == 0 && octet bs 28 == 0)
  return ⟨w,h,depth,color,(channels*depth+7)/8,(w*channels*depth+7)/8⟩

private def letter (x : Nat) : Bool := (65 ≤ x && x ≤ 90) || (97 ≤ x && x ≤ 122)

private def ancillary (bs : ByteArray) (i : Nat) : Bool :=
  let a := octet bs i
  let c := octet bs (i+2)
  97 ≤ a && a ≤ 122 && letter (octet bs (i+1)) && 65 ≤ c && c ≤ 90 && letter (octet bs (i+3))

private structure Chunks where
  palette : Array Nat
  key : Option Nat
  zlib : ByteArray

private def chunks (bs : ByteArray) (f : Format) : Option Chunks := do
  let mut p := 33
  let mut palette := #[]
  let mut key := none
  let mut hasAlpha := false
  let mut started := false
  let mut ended := false
  let mut z := ByteArray.empty
  for _ in [:min chunkLimit ((bs.size-33)/12)] do
    guard (p+12 ≤ bs.size)
    let n := be32 bs p
    let kind := be32 bs (p+4)
    let s := p+8
    let e := s+n
    guard (e+4 ≤ bs.size)
    guard (chunkCRC bs (p+4) e == be32 bs e)
    p := e+4
    if kind == 0x49444154 then -- IDAT
      guard (!ended && (f.color != 3 || !palette.isEmpty))
      started := true
      z := bs.copySlice s z z.size n false
    else
      ended := started
      if kind == 0x49454e44 then -- IEND
        guard (started && n == 0 && p == bs.size)
        return ⟨palette,key,z⟩
      else if kind == 0x504c5445 then -- PLTE
        guard (!started && !hasAlpha && palette.isEmpty && f.color != 0 && f.color != 4)
        guard (n != 0 && n ≤ 768 && n % 3 == 0)
        guard (f.color != 3 || n/3 ≤ 1 <<< f.depth)
        for i in [:n/3] do
          let k := s+3*i
          palette := palette.push (rgb (octet bs k) (octet bs (k+1)) (octet bs (k+2)))
      else if kind == 0x74524e53 then -- tRNS
        guard (!started && !hasAlpha)
        hasAlpha := true
        if f.color == 3 then
          guard (n > 0 && n ≤ palette.size)
          for i in [:n] do
            palette := palette.set! i (onBlack palette[i]! (octet bs (s+i)))
        else if f.color == 0 then
          guard (n == 2 && be16 bs s ≤ mask f.depth)
          key := some (be16 bs s)
        else if f.color == 2 then
          guard (n == 6)
          let r := be16 bs s
          let g := be16 bs (s+2)
          let b := be16 bs (s+4)
          guard (r ≤ 255 && g ≤ 255 && b ≤ 255)
          key := some (rgb r g b)
        else failure
      else
        -- Unknown ancillary chunks do not affect sample layout. Unknown
        -- critical chunks (including a repeated IHDR) cannot be ignored.
        guard (ancillary bs (s-4))
  none

private def gap (x y : Nat) : Nat := if x ≥ y then x-y else y-x

private def paeth (a b c : Nat) : Nat :=
  let pa := gap b c
  let pb := gap a c
  let pc := gap (a+b) (c+c)
  if pa ≤ pb && pa ≤ pc then a else if pb ≤ pc then b else c

private def unfilter (f : Format) (raw : ByteArray) : Option ByteArray := do
  guard (raw.size == (1+f.rowBytes)*f.h)
  let mut out := ByteArray.emptyWithCapacity (f.rowBytes*f.h)
  for y in [:f.h] do
    let p := y*(1+f.rowBytes)
    let tag := octet raw p
    if tag == 0 then
      out := raw.copySlice (p+1) out out.size f.rowBytes false
    else
      guard (tag ≤ 4)
      for j in [:f.rowBytes] do
        let i := out.size
        let left := if j ≥ f.stride then octet out (i-f.stride) else 0
        let up := if y != 0 then octet out (i-f.rowBytes) else 0
        let v := match tag with
          | 1 => left
          | 2 => up
          | 3 => (left+up)/2
          | _ =>
            let ul := if y != 0 && j ≥ f.stride then octet out (i-f.rowBytes-f.stride) else 0
            paeth left up ul
        out := out.push (UInt8.ofNat (octet raw (p+1+j) + v))
  return out

-- For single-channel data, packed samples start at the most significant
-- bit. Each new row starts at a byte boundary, even at odd source widths.
private def sample (b : ByteArray) (f : Format) (row x : Nat) : Nat :=
  if f.depth == 8 then octet b (row+x) else
    let bit := x*f.depth
    (octet b (row+bit/8) >>> (8-f.depth-bit%8)) &&& mask f.depth

private def paletteOK (b : ByteArray) (f : Format) (n : Nat) : Bool := Id.run do
  if f.color == 3 && n < 1 <<< f.depth then
    for y in [:f.h] do
      for x in [:f.w] do
        if sample b f (y*f.rowBytes) x ≥ n then return false
  return true

private def pixel (b : ByteArray) (f : Format) (ch : Chunks) (row x : Nat) : Nat :=
  let i := row+x*f.stride
  match f.color with
  | 0 =>
    let s := sample b f row x
    if ch.key == some s then 0 else (s*255/mask f.depth)*0x010101
  | 2 =>
    let v := rgb (octet b i) (octet b (i+1)) (octet b (i+2))
    if ch.key == some v then 0 else v
  | 3 => ch.palette[sample b f row x]!
  | 4 => onBlack ((octet b i)*0x010101) (octet b (i+1))
  | _ => onBlack (rgb (octet b i) (octet b (i+1)) (octet b (i+2))) (octet b (i+3))

private def render (b : ByteArray) (f : Format) (ch : Chunks) (width height : Nat) :
    Array (Array (Nat × Nat)) := Id.run do
  let mut rows := Array.emptyWithCapacity height
  for y in [:height] do
    let row0 := (y*f.h/height)*f.rowBytes
    let row1 := ((2*y+1)*f.h/(2*height))*f.rowBytes
    let mut cells := Array.emptyWithCapacity width
    for x in [:width] do
      let sx := x*f.w/width
      cells := cells.push (pixel b f ch row0 sx, pixel b f ch row1 sx)
    rows := rows.push cells
  return rows

/-- Decode a non-interlaced PNG to exactly `height` rows of `width` terminal
cells. Top and bottom samples are nearest-neighbor RGB24, with alpha composited
onto black. Supports 8-bit gray, RGB, indexed, gray+alpha and RGBA, and
1/2/4-bit gray and indexed images. Does not apply display/gamma metadata.
Returns `none` for invalid/unsupported image data, zero dimensions, or limits
exceeded (2M source or sampled pixels, 32 MiB input, 65536 post-IHDR chunks,
32768 DEFLATE blocks). Ancillary metadata other than tRNS is ignored. -/
def thumbnail (bs : ByteArray) (width height : Nat) : Option (Array (Array (Nat × Nat))) := do
  guard (width > 0 && height > 0 && width ≤ pixelLimit/2/height)
  let f ← header bs
  let ch ← chunks bs f
  let raw ← inflate ch.zlib ((f.rowBytes+1)*f.h)
  let b ← unfilter f raw
  guard (paletteOK b f ch.palette.size)
  return render b f ch width height

end Tmd.Png

