import Caesium.Types
import Caesium.Zlib
namespace Caesium.Gif
open Caesium.Types

def bytes (a : Array UInt8) : ByteArray := ⟨a⟩

def badGif := "Format error decoding Gif: malformed GIF data [10403]"
def badTiff := "Format error decoding Tiff: malformed TIFF data [10403]"

-- GIF codes are least-significant-bit first. TIFF uses MSB first
-- and advances to the next code width one entry earlier.
def expandCodes (src : ByteArray) (bits limit : Nat) (tiff : Bool) :
    Except String ByteArray := do
  let err := if tiff then badTiff else badGif
  if bits < 1 || bits > 8 then throw err
  let clear := 1 <<< bits
  let mut base := #[]
  for i in [:clear+2] do
    base := base.push (bytes #[byte i])
  let mut dict := base
  let mut prev := ByteArray.empty
  let mut out := ByteArray.empty
  let mut width := bits + 1
  let mut pos := 0
  for _ in [:src.size * 8 / (bits+1) + 1] do
    if out.size == limit then return out
    if pos + width > src.size * 8 then break
    let i := pos / 8
    let chunk := if tiff then u16be src i * 256 + read8 src (i+2)
                 else u16le src i + read8 src (i+2) * 65536
    let shift := if tiff then 24 - width - pos % 8 else pos % 8
    let code := (chunk >>> shift) % (1 <<< width)
    pos := pos + width
    if code == clear + 1 then break
    if code == clear then
      dict := base
      prev := ByteArray.empty
      width := bits + 1
    else
      if code > dict.size || (code == dict.size && prev.size == 0) then throw err
      let entry := if code == dict.size then prev.push (byte (read8 prev 0))
                   else dict[code]?.getD ByteArray.empty
      if prev.size != 0 && dict.size < 4096 then
        dict := dict.push (prev.push (byte (read8 entry 0)))
        if width < 12 && dict.size + (if tiff then 1 else 0) >= 1 <<< width then
          width := width + 1
      prev := entry
      out := out ++ entry
  if out.size < limit then throw err
  return out.extract 0 limit

structure BitBuf where
  data : ByteArray := ByteArray.empty
  held : Nat := 0
  n : Nat := 0

def putCode (b : BitBuf) (code width : Nat) : BitBuf := Id.run do
  let v := b.held + (code <<< b.n)
  let n := b.n + width
  if n < 8 then return ⟨b.data, v, n⟩
  let d := b.data.push (byte v)
  if n < 16 then return ⟨d, v >>> 8, n-8⟩
  return ⟨d.push (byte (v >>> 8)), v >>> 16, n-16⟩

-- Prefix code + next byte identifies a dictionary entry.
def packCodes (src : ByteArray) (bits : Nat) : ByteArray := Id.run do
  let clear := 1 <<< bits
  let mut width := bits+1
  let mut b := putCode {} clear width
  let mut dict : Array (List (Nat × Nat)) := Array.replicate 8191 []
  let mut next := clear+2
  let mut curr := read8 src 0
  for i in [1:src.size] do
    let v := read8 src i
    let k := curr * 256 + v
    let j := k % 8191
    let bucket := dict[j]?.getD []
    if let some p := bucket.find? (fun p => p.1 == k) then
      curr := p.2
    else
      b := putCode b curr width
      if next >= 1 <<< width && width < 12 then width := width+1
      if next < 4096 then
        dict := dict.set! j ((k,next) :: bucket)
        next := next+1
      else
        b := putCode b clear width
        width := bits+1
        next := clear+2
        dict := Array.replicate 8191 []
      curr := v
  if src.size > 0 then
    b := putCode b curr width
    if next >= 1 <<< width && width < 12 then width := width+1
  b := putCode b (clear+1) width
  return if b.n > 0 then b.data.push (byte b.held) else b.data

def readBlocks (src : ByteArray) (pos : Nat) : Except String (ByteArray × Nat) := do
  let mut i := pos
  let mut buf := ByteArray.empty
  for _ in [:src.size-pos] do
    let n := read8 src i
    i := i+1
    if n == 0 then return (buf, i)
    if i+n > src.size then break
    buf := buf ++ src.extract i (i+n)
    i := i+n
  throw badGif

def writeBlocks (dst : ByteArray) (bits : Nat) (indices : ByteArray) : ByteArray := Id.run do
  let packed := packCodes indices bits
  let mut out := dst.push (byte bits)
  for i in [:packed.size:255] do
    let n := min 255 (packed.size-i)
    out := (out.push (byte n)) ++ packed.extract i (i+n)
  return out.push 0

def paletteSize (packed : Nat) : Nat :=
  if packed < 128 then 0 else 6 <<< (packed % 8)

-- Count image descriptors, skipping palettes, code bytes and sub-blocks.
def isAnimated (src : ByteArray) : Bool := Id.run do
  let mut i := 13 + paletteSize (read8 src 10)
  let mut seen := false
  for _ in [:src.size] do
    if read8 src i == 44 then
      if seen then return true
      seen := true
      i := i + 11 + paletteSize (read8 src (i+9))
    else if read8 src i == 33 then i := i+2
    else break
    match readBlocks src i with
    | .ok (_,stop) => i := stop
    | .error _ => break
  return false

def tooLarge (w h : Nat) : Bool := w == 0 || h == 0 || w*h > 134217728

-- A GIF image is drawn over a transparent logical screen, possibly
-- with its own palette and four interlaced passes.
def draw (sw sh left top w h : Nat) (interlace : Bool)
    (pal ix : ByteArray) (transparent : Nat) : Image := Id.run do
  let mut pixels := Array.replicate (sw*sh*4) (0 : UInt8)
  let passes := if interlace then [(0,8),(4,8),(2,4),(1,2)] else [(0,1)]
  let mut k := 0
  for (start,step) in passes do
    for row in [:(h-start+step-1)/step] do
      let y := start+row*step
      if top+y < sh then
        for x in [:min w (sw-left)] do
          let j := read8 ix (k+x)
          let atPix := ((top+y)*sw + (left+x))*4
          for c in [:3] do
            pixels := pixels.set! (atPix+c) (byte (read8 pal (3*j+c)))
          pixels := pixels.set! (atPix+3) (if j == transparent then 0 else 255)
      k := k+w
  return ⟨sw,sh,bytes pixels,"Rgba8"⟩

def indexWidth (largest : Nat) : Nat := Id.run do
  for i in [2:8] do
    if largest < 1 <<< i then return i
  return 8

-- In rewrite mode retain animation timing, frame placement, disposal,
-- application extensions (including loop counts) and original palettes.
def scanGif (src : ByteArray) (rewrite keepComments : Bool) :
    Except String (Image × ByteArray) := do
  let sig := src.extract 0 6
  if sig.data != "GIF87a".toUTF8.data && sig.data != "GIF89a".toUTF8.data then
    throw "Format error decoding Gif: malformed GIF header [10403]"
  let sw := u16le src 6
  let sh := u16le src 8
  let mut i := 13 + paletteSize (read8 src 10)
  if tooLarge sw sh || i >= src.size then throw badGif
  let globalPal := src.extract 13 i
  let mut dst := src.extract 0 i
  let mut trans := 256
  let mut seen := false
  for _ in [:src.size] do
    if i >= src.size || read8 src i == 59 then break
    if read8 src i == 33 then
      let label := read8 src (i+1)
      let (ext, stop) ← readBlocks src (i+2)
      if label == 249 then
        trans := if read8 ext 0 % 2 == 1 then read8 ext 3 else 256
      if rewrite && (label != 254 || keepComments) then dst := dst ++ src.extract i stop
      i := stop
    else if read8 src i == 44 then
      let w := u16le src (i+5)
      let h := u16le src (i+7)
      let flags := read8 src (i+9)
      let start := i+10+paletteSize flags
      if tooLarge w h || start >= src.size then throw badGif
      let pal := if flags < 128 then globalPal else src.extract (i+10) start
      if pal.size == 0 then throw "Format error decoding Gif: no color table available for current frame [10403]"
      let (buf,stop) ← readBlocks src (start+1)
      let idx ← expandCodes buf (read8 src start) (w*h) false
      if !rewrite then
        let im := draw sw sh (u16le src (i+1)) (u16le src (i+3)) w h
          (flags % 128 >= 64) pal idx trans
        return (im, ByteArray.empty)
      let largest := idx.data.foldl (fun k x => max k x.toNat) 0
      let newData := writeBlocks ByteArray.empty (indexWidth largest) idx
      dst := dst ++ src.extract i start
      dst := dst ++ (if newData.size < stop-start then newData else src.extract start stop)
      trans := 256
      i := stop
      seen := true
    else throw badGif
  if !seen then throw "Format error decoding Gif: no image data found [10403]"
  return (default, dst.push 59)

def decodeGif (src : ByteArray) : DecodeResult := do
  return (← scanGif src false false).1

def compressGif (o : Options) (src : ByteArray) : EncodeResult := do
  return (← scanGif src true o.exif).2

def colorKey (im : Image) (i : Nat) : Nat :=
  let rgb := u16be im.pixels i * 256 + read8 im.pixels (i+2)
  rgb * 256 + (if read8 im.pixels (i+3) == 0 then 0 else 255)

-- Exact palettes are sorted lexicographically by RGBA.
def exactColors (im : Image) : Option (Array Nat) := Id.run do
  let mut colors := #[]
  let mut table : Array (List Nat) := Array.replicate 1021 []
  for i in [:im.w*im.h*4:4] do
    let k := colorKey im i
    let j := k % 1021
    let bucket := table[j]?.getD []
    if !bucket.contains k then
      if colors.size == 256 then return none
      colors := colors.push k
      table := table.set! j (k :: bucket)
  return some (colors.qsort (· < ·))

def colorIndex (colors : Array Nat) (k : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := colors.size
  for _ in [:9] do
    if lo >= hi then break
    let m := (lo+hi)/2
    if (colors[m]?.getD 0) < k then lo := m+1 else hi := m
  return lo

-- Larger images use the centroid of each populated RGB bucket.
-- Reserve a separate slot for transparent pixels.
def quantize (im : Image) : ByteArray × ByteArray × Nat := Id.run do
  let mut indices := ByteArray.empty
  let mut palette := ByteArray.empty
  let mut trans := 256
  if let some colors := exactColors im then
    for k in colors do
      palette := ((palette.push (byte (k >>> 24))).push (byte (k >>> 16))).push (byte (k >>> 8))
    for i in [:im.w*im.h*4:4] do
      let k := colorKey im i
      let idx := colorIndex colors k
      if k % 256 == 0 then trans := idx
      indices := indices.push (byte idx)
  else
    let mut groups : Array (Nat × Nat × Nat × Nat) := Array.replicate 256 (0,0,0,0)
    for i in [:im.w*im.h*4:4] do
      let r := read8 im.pixels i
      let g := read8 im.pixels (i+1)
      let b := read8 im.pixels (i+2)
      let clear := read8 im.pixels (i+3) == 0
      let j := if clear then 255 else min 254 ((r/32)*32+(g/32)*4+b/64)
      if clear then trans := 255
      let (n,x,y,z) := groups[j]?.getD (0,0,0,0)
      groups := groups.set! j (n+1,x+r,y+g,z+b)
      indices := indices.push (byte j)
    for (n,r,g,b) in groups do
      palette := ((palette.push (byte (r/n))).push (byte (g/n))).push (byte (b/n))
  return (palette, indices, trans)

def unsupported (fmt color : String) : String :=
  "The encoder or decoder for " ++ fmt ++ " does not support the color type `" ++ color ++ "` [10404]"

def encodeGif (_o : Options) (im : Image) : EncodeResult := do
  if im.color != "Rgb8" && im.color != "Rgba8" then throw (unsupported "Gif" im.color)
  if tooLarge im.w im.h || im.w > 65535 || im.h > 65535 then
    throw "The Image's dimensions are either too small or too large [10404]"
  let (pal,idx,tr) := quantize im
  let dim := le16 im.w ++ le16 im.h
  let head := "GIF89a".toUTF8 ++ dim ++ bytes #[128,0,0,0,0,0,0,0,0]
  let head := head ++ bytes #[33,254,7] ++ "gif.ski".toUTF8 ++ bytes #[0]
  let gce := bytes #[33,249,4,(if tr == 256 then 4 else 9),2,0,byte tr,0]
  let pal := if tr == 256 then pal else pal.extract 0 (tr*3) ++ "GPL".toUTF8 ++ pal.extract (tr*3+3) pal.size
  let bits := indexWidth (pal.size / 3 - 1)
  let tableBits := if pal.size <= 6 then 1 else bits
  let desc := bytes #[44,0,0,0,0] ++ dim ++ bytes #[byte (127+tableBits)]
  let pad := if pal.size == 3 then "ski".toUTF8 else bytes (Array.replicate (3*(1 <<< tableBits) - pal.size) 0)
  return (writeBlocks (head ++ gce ++ desc ++ pal ++ pad) bits idx).push 59

-- Baseline TIFF. Entries with a payload of at most four bytes store
-- it inline; all other values are addressed from the file origin.
structure Directory where
  src : ByteArray
  little : Bool
  start : Nat
  count : Nat

def word (le : Bool) := if le then u16le else u16be
def longWord (le : Bool) := if le then u32le else u32be

def tagValues (d : Directory) (tag : Nat) (cap : Nat := 1) : Array Nat := Id.run do
  for j in [:d.count] do
    let i := d.start + j*12
    if word d.little d.src i == tag then
      let kind := word d.little d.src (i+2)
      let n := longWord d.little d.src (i+4)
      let sz := match kind with | 1 => 1 | 3 => 2 | 4 => 4 | _ => 0
      let start := if sz*n <= 4 then i+8 else longWord d.little d.src (i+8)
      if sz == 0 || start+sz*n > d.src.size then return #[]
      let mut a := #[]
      for k in [:min cap n] do
        let p := start+k*sz
        let value := match sz with
          | 1 => read8 d.src p
          | 2 => word d.little d.src p
          | _ => longWord d.little d.src p
        a := a.push value
      return a
  return #[]

def field (d : Directory) (tag : Nat) (fallback : Nat := 0) : Nat :=
  (tagValues d tag)[0]?.getD fallback

def unpackRuns (src : ByteArray) (n : Nat) : Except String ByteArray := do
  let mut out := ByteArray.empty
  let mut i := 0
  for _ in [:src.size] do
    if out.size >= n || i >= src.size then break
    let b := read8 src i
    i := i+1
    if b < 128 then
      if i+b+1 > src.size then throw badTiff
      out := out ++ src.extract i (i+b+1)
      i := i+b+1
    else if b > 128 then
      if i >= src.size then throw badTiff
      out := out ++ bytes (Array.replicate (257-b) (byte (read8 src i)))
      i := i+1
  if out.size < n then throw badTiff
  return out.extract 0 n

def readStrips (d : Directory) (h stride : Nat) : Except String ByteArray := do
  let rows := field d 278 h
  if rows == 0 then throw badTiff
  let n := (h+rows-1)/rows
  let offsets := tagValues d 273 n
  let lengths := tagValues d 279 n
  let compression := field d 259 1
  if offsets.size != n then throw badTiff
  let mut out := ByteArray.empty
  for j in [:n] do
    let start := offsets[j]?.getD 0
    let wanted := stride * min rows (h-j*rows)
    let stop := start + (lengths[j]?.getD wanted)
    if stop > d.src.size then throw badTiff
    let block := d.src.extract start stop
    match compression with
    | 1 =>
      if block.size < wanted then throw badTiff
      out := out ++ block.extract 0 wanted
    | 5 => out := out ++ (← expandCodes block 8 wanted true)
    | 32773 => out := out ++ (← unpackRuns block wanted)
    | _ => throw "Format error decoding Tiff: unsupported compression [10403]"
  return out

def decodeTiff (src : ByteArray) : DecodeResult := do
  let little := u16le src 0 == 0x4949
  if (!little && u16le src 0 != 0x4d4d) || word little src 2 != 42 then
    throw "Format error decoding Tiff: TIFF signature not found [10403]"
  let base := longWord little src 4
  let count := word little src base
  if base+6+12*count > src.size then throw badTiff
  let d : Directory := ⟨src,little,base+2,count⟩
  let w := field d 256
  let h := field d 257
  let bits := field d 258 1
  let photo := field d 262 1
  let samples := field d 277 1
  let predictor := field d 317 1
  if tooLarge w h || field d 284 1 != 1 || field d 339 1 != 1 ||
      (predictor != 1 && predictor != 2) then throw badTiff
  if ![1,2,4,8,16].contains bits || (bits < 8 && samples != 1) then throw badTiff
  let color ← match photo, samples with
    | 0, 1 | 1, 1 => pure "L8"
    | 0, 2 | 1, 2 => pure "La8"
    | 2, 3 | 3, 1 | 5, 4 => pure "Rgb8"
    | 2, 4 => pure "Rgba8"
    | _, _ => throw badTiff
  let levels := 1 <<< bits
  let pal := tagValues d 320 (levels*3)
  if photo == 3 && pal.size != levels*3 then throw badTiff
  let stride := (w*bits*samples+7)/8
  let data ← readStrips d h stride
  let mut rgba := ByteArray.empty
  for y in [:h] do
    let mut prev := #[0,0,0,0]
    for x in [:w] do
      let mut px := #[0,0,0,255]
      for c in [:samples] do
        let off := (x*samples+c)*bits
        let p := y*stride+off/8
        let v := if bits == 16 then word little data p
                 else (read8 data p >>> (8-bits-off%8)) % levels
        let u := if predictor == 2 then (v+prev[c]?.getD 0) % levels else v
        prev := prev.set! c u
        px := px.set! c ((u*255 + (levels-1)/2)/(levels-1))
      let a := px[0]?.getD 0
      let b := px[1]?.getD 0
      let c := px[2]?.getD 0
      let e := px[3]?.getD 255
      let (r,g,bl,alpha) := match photo with
        | 2 => (a,b,c,e)
        | 3 =>
          let j := prev[0]?.getD 0
          let get := fun k => (pal[j+k*levels]?.getD 0)/257
          (get 0,get 1,get 2,255)
        | 5 =>
          let convert := fun k => ((255-k)*(255-e)+127)/255
          (convert a,convert b,convert c,255)
        | _ =>
          let grey := if photo == 0 then 255-a else a
          (grey,grey,grey,if samples == 1 then 255 else b)
      rgba := (((rgba.push (byte r)).push (byte g)).push (byte bl)).push (byte alpha)
  return ⟨w,h,rgba,color⟩

def tagEntry (id kind count value : Nat) : ByteArray :=
  le16 id ++ le16 kind ++ le32 count ++ le32 value

def shortTag (id value : Nat) := tagEntry id 3 1 value
def longTag (id value : Nat) := tagEntry id 4 1 value

def encodeTiff (_o : Options) (im : Image) : EncodeResult := do
  let channels ← match im.color with
    | "L8" => throw "Unsupported TIFF color type (L8) [20506] [10405]"
    | "Rgb8" => pure 3
    | "Rgba8" => pure 4
    | _ => throw (unsupported "Tiff" im.color)
  if tooLarge im.w im.h then throw "The Image's dimensions are either too small or too large [10404]"
  let rowBytes := im.w*channels
  let rows := (1000000+rowBytes-1)/rowBytes
  let n := (im.h+rows-1)/rows
  let mut payload := ByteArray.empty
  let mut offsets := ByteArray.empty
  let mut sizes := ByteArray.empty
  for i in [:n] do
    let mut raw := ByteArray.empty
    for j in [i*rows*im.w:min (im.w*im.h) ((i+1)*rows*im.w)] do
      for c in [:channels] do raw := raw.push (byte (read8 im.pixels (j*4+c)))
    let compressed := Caesium.Zlib.deflate raw 6
    offsets := offsets ++ le32 (payload.size+8)
    sizes := sizes ++ le32 compressed.size
    payload := payload ++ compressed
  let bps := 8+payload.size
  for _ in [:channels] do payload := payload ++ le16 8
  let arrayPos := 8+payload.size
  if n > 1 then payload := payload ++ offsets ++ sizes
  let res := 8 + payload.size
  for _ in [:4] do payload := payload ++ le32 1
  for _ in [:channels] do payload := payload ++ le16 1
  let mut tags := longTag 256 im.w ++ longTag 257 im.h
  tags := tags ++ tagEntry 258 3 channels bps ++ shortTag 259 8 ++ shortTag 262 2
  tags := tags ++ tagEntry 273 4 n (if n == 1 then 8 else arrayPos)
  tags := tags ++ shortTag 277 channels ++ longTag 278 rows
  tags := tags ++ tagEntry 279 4 n (if n == 1 then bps-8 else arrayPos+4*n)
  tags := tags ++ tagEntry 282 5 1 res ++ tagEntry 283 5 1 (res+8)
  tags := tags ++ shortTag 296 1 ++ tagEntry 339 3 channels (res+16)
  return bytes #[73,73,42,0] ++ le32 (payload.size+8) ++ payload ++
    le16 (tags.size/12) ++ tags ++ le32 0

end Caesium.Gif

