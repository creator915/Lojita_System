import Caesium.Types
import Caesium.PngRead
import Caesium.Zlib
namespace Caesium.PngWrite
open Caesium.Types Caesium.PngRead Caesium.Zlib

def chunk (name : String) (data : ByteArray) : ByteArray :=
  let x := name.toUTF8 ++ data
  be32 data.size ++ x ++ be32 (crc32 x)

def header (im : Image) (depth kind : Nat) : ByteArray :=
  signature ++ chunk "IHDR" (be32 im.w ++ be32 im.h ++ ⟨#[byte depth,byte kind,0,0,0]⟩)

-- PNG filter selection by row, with fixed-filter candidates for lossless optimization.
def filtered (data : ByteArray) (len stride h mode : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity ((len+1)*h)
  for y in [:h] do
    let start := y*len
    let mut cost := 256*len + 1
    let mut best := 0
    let mut row := ByteArray.empty
    for f in [:5] do
      if mode < 5 && mode != f then continue
      let mut sum := if mode == 5 then f else 0
      let mut buf := ByteArray.emptyWithCapacity len
      for x in [:len] do
        let i := start+x
        let v := read8 data i
        let a := if x < stride then 0 else read8 data (i-stride)
        let b := if y == 0 then 0 else read8 data (i-len)
        let c := if x < stride || y == 0 then 0 else read8 data (i-stride-len)
        let z := (256 + v - predict f a b c) % 256
        sum := sum + (if f == 0 && mode == 5 then z else min z ((if mode == 5 then 255 else 256)-z))
        buf := buf.push (byte z)
        if sum >= cost then break
      if sum < cost then
        cost := sum
        best := f
        row := buf
      if cost == 0 then break
    out := out.push (byte best) ++ row
  return out

-- Recognize smaller color spaces, including uniform transparency.
structure Analysis where
  colors : Array Nat := #[]
  grayscale : Bool := true
  alpha : Bool := false
  depth : Nat := 1
  deriving Inhabited

def code (im : Image) (i : Nat) (clean : Bool) : Nat :=
  let k := u32be im.pixels (4*i)
  if clean && k % 256 == 0 then 0 else k

def depthFor (g : Nat) : Nat :=
  if g == 0 || g == 255 then 1 else if g%85 == 0 then 2 else if g%17 == 0 then 4 else 8

def analyze (im : Image) (clean : Bool) : Analysis := Id.run do
  let mut colors : Array Nat := #[]
  let mut grayscale := true
  let mut alpha := false
  let mut depth := 1
  for i in [:im.w*im.h] do
    let k := code im i clean
    if colors.size <= 256 && !colors.contains k then colors := colors.push k
    if k%256 != 255 then alpha := true
    if grayscale then
      if (k >>> 8) % 65793 != 0 then grayscale := false
      depth := max depth (depthFor (k >>> 24))
    if alpha && !grayscale && colors.size > 256 then break
  return ⟨colors,grayscale,alpha,depth⟩

def packRows (vals : ByteArray) (w h d : Nat) : ByteArray := Id.run do
  if d == 8 then return vals
  let mut out := ByteArray.emptyWithCapacity ((w*d+7)/8*h)
  for y in [:h] do
    let mut v := 0
    let mut bits := 0
    for x in [:w] do
      v := (v <<< d) + read8 vals (y*w+x)
      bits := bits+d
      if bits == 8 then
        out := out.push (byte v)
        v := 0
        bits := 0
    if bits != 0 then out := out.push (byte (v <<< (8-bits)))
  return out

def rawPixels (im : Image) (kind depth : Nat) (clean : Bool) : ByteArray := Id.run do
  let mut buf := ByteArray.emptyWithCapacity (im.w * im.h * channels kind)
  for i in [:im.w*im.h] do
    let k := code im i clean
    buf := buf.push (byte (k >>> (32-depth)))
    if kind == 2 || kind == 6 then buf := (buf.push (byte (k >>> 16))).push (byte (k >>> 8))
    if kind == 4 || kind == 6 then buf := buf.push (byte k)
  return packRows buf im.w im.h depth

def palette (colors : Array Nat) : ByteArray := Id.run do
  let mut pal := ByteArray.empty
  let mut tr := ByteArray.empty
  let mut m := 0
  for k in colors do
    pal := ((pal.push (byte (k >>> 24))).push (byte (k >>> 16))).push (byte (k >>> 8))
    tr := tr.push (byte k)
    if k%256 != 255 then m := tr.size
  let buf := chunk "PLTE" pal
  return if m == 0 then buf else buf ++ chunk "tRNS" (tr.extract 0 m)

def indexed (im : Image) (colors : Array Nat) (clean : Bool) : ByteArray := Id.run do
  let mut indices := ByteArray.emptyWithCapacity (im.w*im.h)
  for i in [:im.w*im.h] do
    indices := indices.push (byte (colors.idxOf (code im i clean)))
  return indices

def channel (k c : Nat) : Nat := (k >>> (24-c*8)) &&& 255

-- A color histogram is exact for small alphabets. Bound its memory for
-- true-color inputs by using a 16-bit address in RGBA or RGB565 space.
def slot (k : Nat) (alpha : Bool) :=
  if alpha then
    ((k >>> 28) <<< 12) + (((k >>> 20) % 16) <<< 8) + (((k >>> 12) % 16) <<< 4) + ((k >>> 4) % 16)
  else
    ((k >>> 27) <<< 11) + (((k >>> 18) % 64) <<< 5) + ((k >>> 11) % 32)

structure Sample where
  index : Nat
  rgba : Nat
  count : Nat
  deriving Inhabited

structure Group where
  samples : Array Sample
  mass : Nat
  axis : Nat
  error : Nat
  center : Nat
  deriving Inhabited

-- Choose the channel with greatest weighted variance. Account for darker
-- colors' smaller absolute changes in linear light, and prioritize alpha.
def group (ps : Array Sample) : Group := Id.run do
  let n := ps.foldl (fun s p => s+p.count) 0
  let mut axis := 0
  let mut top := 0
  let mut cost := 0
  let mut center := 0
  for c in [:4] do
    let mut sum := 0
    let mut sum2 := 0
    for p in ps do
      let x := channel p.rgba c
      sum := sum+x*p.count
      sum2 := sum2+x*x*p.count
    let mean := sum/n
    let light := if c == 3 then 128 else min 192 (32+mean)
    let weight := if c == 0 then 3 else if c == 1 then 6 else if c == 2 then 1 else 10
    let e := (n*sum2-sum*sum)*weight*light*light / n
    if e > top then
      axis := c
      top := e
    cost := cost+e
    center := 256*center + (sum + (n-1)/2)/n
  return ⟨ps,n,axis,cost,center⟩

def splitGroup (g : Group) : Group × Group := Id.run do
  let c := g.axis
  let ps := g.samples.qsort (fun a b => channel a.rgba c < channel b.rgba c)
  let mut best := 0
  let mut dist := g.mass
  let mut mass := 0
  for i in [1:ps.size] do
    mass := mass + ps[i-1]!.count
    if channel ps[i-1]!.rgba c == channel ps[i]!.rgba c then continue
    let delta := (g.mass-2*mass)+(2*mass-g.mass)
    if delta < dist then
      dist := delta
      best := i
  return (group (ps.extract 0 best), group (ps.extract best ps.size))

-- Successively halve the worst color group at its weighted median, until
-- the quality-dependent distortion budget or the palette capacity is met.
def quantize (im : Image) (a : Analysis) (quality : Nat) : Option (Array Nat × ByteArray) := Id.run do
  let exact := a.colors.size <= 256
  if exact && (quality == 100 || a.colors.size <= 2) then return none
  let size := if exact then a.colors.size else 65536
  let mut bins := Array.replicate (size*5) 0
  let mut keys := Array.emptyWithCapacity (im.w*im.h)
  for i in [:im.w*im.h] do
    let k := code im i true
    let j := if exact then a.colors.idxOf k else slot k a.alpha
    keys := keys.push j
    bins := bins.modify (j*5+4) (·+1)
    if !exact then
      for c in [:4] do bins := bins.modify (j*5+c) (· + channel k c)
  let mut ps := #[]
  for j in [:size] do
    let n := bins[j*5+4]!
    if n == 0 then continue
    let mut k := 0
    if exact then k := a.colors[j]!
    else
      for c in [:4] do k := k*256 + (bins[j*5+c]! + n/2)/n
    ps := ps.push (Sample.mk j k n)
  let budget := (100-quality)^2 * 3072 * im.w * im.h
  let mut gs := #[group ps]
  let mut total := gs[0]!.error
  for _ in [1:256] do
    if gs.size >= 2 && (quality == 0 || total <= budget) then break
    let mut j := 0
    for i in [1:gs.size] do
      if gs[i]!.error > gs[j]!.error then j := i
    let g := gs[j]!
    if g.error == 0 then break
    let (l,r) := splitGroup g
    total := total - g.error + l.error + r.error
    gs := (gs.set! j l).push r
  if exact && gs.size == ps.size then return none
  let mut table := Array.replicate size (0 : UInt8)
  let mut colors : Array Nat := #[]
  for g in gs do
    for p in g.samples do table := table.set! p.index (byte colors.size)
    colors := colors.push g.center
  return some (colors, ⟨keys.map (fun j => table[j]!)⟩)

def remap (im : Image) (colors : Array Nat) (idx : ByteArray) : Image := Id.run do
  let mut buf := ByteArray.emptyWithCapacity im.pixels.size
  for i in idx.data do
    let k := colors[i.toNat]!
    for c in [:4] do buf := buf.push (byte (channel k c))
  return {im with pixels := buf}

def palDepth (n : Nat) := if n <= 2 then 1 else if n <= 4 then 2 else if n <= 16 then 4 else 8

def make (im : Image) (o : Options) (depth kind : Nat) (extra bytes : ByteArray) : ByteArray := Id.run do
  let bits := depth * channels kind
  let stride := (bits+7)/8
  let len := (bits*im.w+7)/8
  let level := if !o.lossless then 9 else if o.zopfli then 11 else 10
  let filters := if !o.lossless then [if depth < 8 || kind == 3 then 0 else 5]
    else if kind == 3 then [0]
    else if o.zopfli && im.w*im.h < 20 then [1]
    else if depth < 8 then [0]
    else if o.zopfli then [1,0,5,4]
    else if o.pngOptLevel == 0 then [0]
    else if o.pngOptLevel == 1 then [0,6]
    else if o.pngOptLevel == 2 then [0,1,6]
    else if o.pngOptLevel >= 5 then [0,1,2,3,4,6]
    else [0,6,2,4]
  let mut best := ByteArray.empty
  for mode in filters do
    let raw := filtered bytes len stride im.h mode
    let minBlock := match o.pngOptLevel with
      | 0 => 40
      | 1 => 24
      | 5 | 6 => 8
      | _ => 11
    let stream := if level != 10 then deflate raw level
      else if raw.size < minBlock then (deflate raw 0).set! 1 218
      else deflate raw (if raw.size < 11 then 11 else level)
    let data := if level == 10 && o.pngOptLevel == 0 then stream.set! 1 94 else stream
    if best.size == 0 || data.size < best.size then best := data
    if best.size <= 10 then break
  return header im depth kind ++ extra ++ chunk "IDAT" best ++ chunk "IEND" ByteArray.empty

def lessColor (a b : Nat) : Bool :=
  if a%256 != b%256 then a%256 < b%256 else
  let score := fun k => channel k 0 * 299 + channel k 1 * 587 + channel k 2 * 114
  score a > score b

def fromPalette (im : Image) (o : Options) (colors : Array Nat) (idx extra : ByteArray) : ByteArray :=
  let d := palDepth colors.size
  make im o d 3 (extra ++ palette colors) (packRows idx im.w im.h d)

def metadata (src : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut i := 8
  for _ in [:src.size/12+1] do
    if i+12 > src.size then break
    let tag := chunkName src i
    let stop := i + 12 + u32be src i
    if stop > src.size || tag == "IEND" then break
    if !["IHDR","IDAT","PLTE","tRNS","bKGD","hIST","sBIT"].contains tag then
      out := out ++ src.extract i stop
    i := stop
  return out

def encode (o : Options) (im : Image) (src : ByteArray := ByteArray.empty) : EncodeResult := do
  let clean := !o.lossless
  let a := analyze im clean
  let original := src.size >= 33 && u32be src 16 == im.w && u32be src 20 == im.h &&
    (!o.lossless || o.noUpscale || o.width + o.height + o.longEdge + o.shortEdge == 0)
  if o.lossless && original && (read8 src 24 == 16 || chunkName src 33 == "acTL") then return src
  let usePal := a.colors.size <= 256 && im.w * im.h >= 2*a.colors.size
  let mut colors := a.colors
  if clean && o.quality == 100 then
    colors := colors.qsort (· < ·)
  else if clean && colors.size == 4 && !a.alpha then
    let order := (colors.toList.mergeSort lessColor).toArray
    colors := #[order[3]!,order[2]!,order[0]!,order[1]!]
  else if a.colors.size == 2 && !o.lossless && im.h > 1 then
    colors := (a.colors.toList.mergeSort lessColor).toArray
  else if o.lossless || a.alpha then
    colors := (a.colors.toList.mergeSort lessColor).toArray
  let extra := if o.lossless && original then metadata src else ByteArray.empty
  let kind := (if a.grayscale then 0 else 2) + (if a.alpha then 4 else 0)
  if clean then
    if let some (pal,idx) := quantize im a o.quality then
      let (pal,idx) := if pal.size == 2 && im.h > 1 && lessColor pal[1]! pal[0]! then
          (pal.reverse, (⟨idx.data.map (fun i => 1-i)⟩ : ByteArray))
        else (pal,idx)
      if 2*pal.size <= im.w*im.h && (kind != 0 || pal.size <= 16) then
        return fromPalette im o pal idx extra
      return make im o 8 kind extra (rawPixels (remap im pal idx) kind 8 clean)
    if usePal && (kind != 0 || colors.size <= 16) then
      return fromPalette im o colors (indexed im colors true) extra
  let mut best := make im o 8 kind extra (rawPixels im kind 8 clean)
  if !clean then
    if kind == 0 && a.depth < 8 && im.w > 1 && (im.w > 8 || im.w*im.h < 20 || o.pngOptLevel == 0) then
      let alt := make im o a.depth kind extra (rawPixels im kind a.depth clean)
      if alt.size <= best.size || (im.w >= 2 && im.w*im.h < 20 && !o.zopfli) then best := alt
    if usePal && (kind != 0 || a.depth > 1) then
      let alt := fromPalette im o colors (indexed im colors false) extra
      let fast := o.pngOptLevel == 0 && !o.zopfli && 2*im.w*im.h >= 256
      if alt.size <= best.size || (fast && alt.size <= best.size+10) then best := alt
    if original && src.size <= best.size then return src
  return best

end Caesium.PngWrite
