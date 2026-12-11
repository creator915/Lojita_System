import Art.Base
namespace Art.Bmp
open Art.Base

def decode (bs : ByteArray) : Except String Image := do
  let bad := "bmp: unsupported BMP image"
  if bs.size < 18 then throw "unexpected EOF"
  if !matchesAt bs 0 "BM" then throw "bmp: invalid format"
  let off := le32 bs 10
  let n := le32 bs 14
  unless n == 40 || n == 108 || n == 124 do throw bad
  if bs.size < 14+n then throw "unexpected EOF"
  let w := le32 bs 18
  let ht := le32 bs 22
  let top := ht >= 2147483648
  let h := if top then 4294967296-ht else ht
  let bits := le16 bs 28
  let comp := le32 bs 30
  -- Only accept BITFIELDS when its masks describe the usual BGRA layout.
  let masks := n > 40 && comp == 3 && le32 bs 54 == 0xff0000 &&
    le32 bs 58 == 0xff00 && le32 bs 62 == 255 && le32 bs 66 == 0xff000000
  if w >= 2147483648 || le16 bs 26 != 1 || (comp != 0 && !masks) then throw bad
  unless bits == 8 || bits == 24 || bits == 32 do throw bad
  let used := le32 bs 46
  let count := if bits != 8 then 0 else if used == 0 then 256 else used
  if count > 256 || off != 14+n+4*count || w*h > 67108864 then throw bad
  let stride := (w*bits+31)/32*4
  if off+stride*h > bs.size then throw "unexpected EOF"
  if w == 0 then return ⟨w,h,#[]⟩
  let mut px := Array.emptyWithCapacity (w*h)
  for y in [:h] do
    let row := off + (if top then y else h-1-y)*stride
    for x in [:w] do
      let p := row+x*(bits/8)
      let i := if bits == 8 then 14+n+4*byte bs p else p
      -- The old 40-byte header describes BGRX, not BGRA.
      let a := if bits == 32 && n > 40 then byte bs (i+3) else 255
      if bits == 8 && i >= off then throw "bmp: invalid format"
      px := px.push (⟨byte bs (i+2),byte bs (i+1),byte bs i,a⟩ : Pixel)
  return ⟨w,h,px⟩

def invalid (s : String) := "tiff: invalid format: " ++ s
def unsupported (s : String) := "tiff: unsupported feature: " ++ s
def shortData := invalid "not enough pixel data"

def unpack (bs : ByteArray) (limit : Nat) : Except String ByteArray := do
  let mut out := ByteArray.empty
  let mut i := 0
  for _ in [:bs.size] do
    if i >= bs.size || out.size >= limit then break
    let b := byte bs i
    i := i+1
    if b < 128 then
      if i+b+1 > bs.size then throw "unexpected EOF"
      out := out ++ bs.extract i (i+b+1)
      i := i+b+1
    else if b > 128 then
      if i >= bs.size then throw "unexpected EOF"
      let v := bs[i]?.getD 0
      i := i+1
      for _ in [:257-b] do out := out.push v
  return out

-- TIFF LZW codes are MSB-first; increase width one code early.
def lzw (bs : ByteArray) (limit : Nat) : Except String ByteArray := do
  let mut out := ByteArray.empty
  let mut dict : Array ByteArray := #[]
  let mut prev := ByteArray.empty
  let mut pos := 0
  let mut width := 9
  for _ in [:bs.size] do
    if out.size >= limit then break
    if pos+width > bs.size*8 then throw "unexpected EOF"
    let i := pos/8
    let bits := be16 bs i*256 + byte bs (i+2)
    let code := (bits >>> (24-pos%8-width)) % (1 <<< width)
    pos := pos+width
    if code == 257 then break
    if code == 256 then
      dict := #[]
      prev := ByteArray.empty
      width := 9
      continue
    let next := 258+dict.size
    let word ← if code < 256 then pure (ByteArray.empty.push code.toUInt8)
      else if code < next then pure (dict[code-258]?.getD ByteArray.empty)
      else if code == next && prev.size > 0 then pure (prev.push (prev[0]?.getD 0))
      else throw "lzw: invalid code"
    out := out ++ word
    if prev.size > 0 && next < 4096 then
      dict := dict.push (prev.push (word[0]?.getD 0))
      if next+2 == 1 <<< width && width < 12 then width := width+1
    prev := word
  return out

-- Read numeric fields from the first image directory. Short values may
-- reside in the entry itself, with byte order still applying per element.
def directory (bs : ByteArray) (little : Bool) : Except String (Nat → Array Nat) := do
  let u16 := if little then le16 bs else be16 bs
  let u32 := if little then le32 bs else be32 bs
  let start := u32 4
  let n := u16 start
  if start < 8 || start+2+12*n > bs.size then throw (invalid "bad IFD offset")
  let mut fields : Array (Array Nat) := Array.replicate 340 #[]
  for i in [:n] do
    let p := start+2+12*i
    let k := u16 p
    unless [256,257,258,259,262,273,277,278,279,284,317,320,322,323,324,325,338,339].contains k do
      continue
    let size := match u16 (p+2) with
      | 1 => 1
      | 3 => 2
      | 4 => 4
      | _ => 0
    let cnt := u32 (p+4)
    let q := if cnt*size <= 4 then p+8 else u32 (p+8)
    if size == 0 || q+size*cnt > bs.size || cnt > 1048576 then throw (invalid "bad IFD entry")
    if !(fields[k]?.getD #[]).isEmpty then throw (invalid "duplicate tag")
    let mut vals := Array.emptyWithCapacity cnt
    for j in [:cnt] do
      let idx := q+j*size
      vals := vals.push (if size == 1 then byte bs idx else if size == 2 then u16 idx else u32 idx)
    fields := fields.set! k vals
  return fun k => fields[k]?.getD #[]

-- The inflater receives one complete zlib stream for each Deflate strip or tile.
def tiffWith (inflate : ByteArray → Except String ByteArray) (bs : ByteArray) :
    Except String Image := do
  if bs.size < 8 then throw "unexpected EOF"
  let little := matchesAt bs 0 "II"
  if !(if little then le16 bs 2 == 42 else matchesAt bs 0 "MM" && be16 bs 2 == 42) then
    throw (invalid "malformed header")
  let tag ← directory bs little
  let val := fun (k d : Nat) => (tag k)[0]?.getD d
  let w := val 256 0
  let h := val 257 0
  if w == 0 || h == 0 then throw (invalid "no image data")
  if w*h > 67108864 then throw (unsupported "image too large")
  let bits := val 258 1
  let color := val 262 0
  let spp := val 277 (max 1 (tag 258).size)
  let comp := val 259 1
  let extra := val 338 0
  let pred := val 317 1
  if color > 3 then throw (unsupported "color model")
  if val 284 1 != 1 then throw (unsupported "planar configuration")
  if pred != 1 && pred != 2 then throw (unsupported "predictor")
  if (tag 339).any (· != 1) then throw (unsupported "sample format")
  unless [1,2,4,8,16].contains bits && (tag 258).all (· == bits) do
    throw (unsupported "bits per sample")
  let channels := if color == 2 then 3 else 1
  if spp != channels && spp != channels+1 then throw (invalid "wrong number of samples")
  let alpha := spp > channels && extra != 0
  let levels := 1 <<< bits
  let palette := tag 320
  if color == 3 && palette.size != 3*levels then throw (invalid "bad ColorMap length")
  let down := fun (v : Nat) => if bits == 16 then v/256 else v*255/(levels-1)
  let tiled := !(tag 324).isEmpty
  let bw := if tiled then val 322 0 else w
  let bh := if tiled then val 323 0 else val 278 h
  if bw == 0 || bh == 0 then throw (invalid "invalid block size")
  let offsets := tag (if tiled then 324 else 273)
  let counts := tag (if tiled then 325 else 279)
  let across := (w+bw-1)/bw
  let blocks := across*((h+bh-1)/bh)
  if offsets.size < blocks || counts.size < blocks then throw shortData
  let stride := (bw*spp*bits+7)/8
  let mut pixels : Array Pixel := #[]
  for i in [:blocks] do
    let x := i%across*bw
    let y := i/across*bh
    let rows := min bh (h-y)
    let need := stride*(if tiled then bh else rows)
    let start := offsets[i]?.getD 0
    let stop := start + counts[i]?.getD 0
    if stop > bs.size || need > 536870912 then throw shortData
    let chunk := bs.extract start stop
    let data ← match comp with
      | 1 => pure chunk
      | 5 => lzw chunk need
      | 8 | 32946 => inflate chunk
      | 32773 => unpack chunk need
      | _ => throw (unsupported ("compression value " ++ toString comp))
    if data.size < need then throw shortData
    if i == 0 then pixels := Array.replicate (w*h) clear
    for dy in [:rows] do
      let row := dy*stride
      let read := fun (j : Nat) =>
        if bits == 8 then byte data (row+j)
        else if bits == 16 then (if little then le16 else be16) data (row+2*j)
        else (byte data (row+j*bits/8) >>> (8-bits-j*bits%8)) % levels
      -- Horizontal differences use the original sample precision, reset per row.
      let mut prev := clear
      for dx in [:min bw (w-x)] do
        let sample := fun (k v : Nat) =>
          let n := read (dx*spp+k)
          if pred == 2 then (n+v)%levels else n
        let r := sample 0 prev.r
        let g := if color == 2 then sample 1 prev.g else r
        let b := if color == 2 then sample 2 prev.b else r
        let a := if alpha then sample channels prev.a else levels-1
        prev := ⟨r,g,b,a⟩
        let adjust := fun (v : Nat) =>
          if alpha && extra == 1 then min 255 (v*255/a) else down v
        let px : Pixel := if color == 3 then
            let lut := fun (k : Nat) => (palette[r+k*levels]?.getD 0)/256
            ⟨lut 0,lut 1,lut 2,down a⟩
          else if color == 2 then ⟨adjust r,adjust g,adjust b,down a⟩
          else
            let v := adjust (if color == 0 then levels-1-r else r)
            ⟨v,v,v,down a⟩
        pixels := pixels.set! ((y+dy)*w+x+dx) px
  return ⟨w,h,pixels⟩

def tiff (bs : ByteArray) : Except String Image :=
  tiffWith (fun _ => .error (unsupported "deflate compression")) bs

end Art.Bmp
