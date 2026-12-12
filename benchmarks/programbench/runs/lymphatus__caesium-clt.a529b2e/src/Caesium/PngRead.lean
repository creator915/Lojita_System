import Caesium.Types
import Caesium.Zlib
namespace Caesium.PngRead
open Caesium.Types Caesium.Zlib

def signature : ByteArray := ⟨#[137,80,78,71,13,10,26,10]⟩

def paeth (a b c : Nat) : Nat :=
  let pa := (b-c)+(c-b)
  let pb := (a-c)+(c-a)
  let pc := (a+b-2*c)+(2*c-(a+b))
  if pa ≤ pb && pa ≤ pc then a else if pb ≤ pc then b else c

def predict (mode a b c : Nat) : Nat :=
  match mode with
  | 1 => a
  | 2 => b
  | 3 => (a + b)/2
  | 4 => paeth a b c
  | _ => 0

def channels : Nat → Nat
  | 0 | 3 => 1
  | 2 => 3
  | 4 => 2
  | 6 => 4
  | _ => 0

structure Info where
  w : Nat
  h : Nat
  depth : Nat
  kind : Nat
  interlaced : Bool
  palette : ByteArray
  trns : ByteArray
  deriving Inhabited

def sample (row : ByteArray) (depth i : Nat) : Nat :=
  if depth == 8 then read8 row i
  else if depth == 16 then u16be row (i*2)
  else (read8 row (i*depth/8) >>> (8-depth-i*depth%8)) &&& ((1 <<< depth)-1)

def pixel (p : Info) (row : ByteArray) (col : Nat) : Nat × Nat × Nat × Nat :=
  let atC := fun c => sample row p.depth (col * channels p.kind + c)
  let norm := fun v => if p.depth == 16 then v/256 else if p.depth == 8 then v
      else v * 255 / ((1 <<< p.depth) - 1)
  let x := atC 0
  if p.kind == 3 then
    (read8 p.palette (3*x), read8 p.palette (3*x+1), read8 p.palette (3*x+2),
     if p.trns.size > x then read8 p.trns x else 255)
  else if p.kind == 0 || p.kind == 4 then
    let a := if p.kind == 4 then norm (atC 1)
      else if p.trns.size >= 2 && x == u16be p.trns 0 then 0 else 255
    (norm x, norm x, norm x, a)
  else
    let g := atC 1
    let b := atC 2
    let a := if p.kind == 6 then norm (atC 3)
      else if p.trns.size >= 6 && x == u16be p.trns 0 && g == u16be p.trns 2 && b == u16be p.trns 4
           then 0 else 255
    (norm x, norm g, norm b, a)

def rows (p : Info) (raw : ByteArray) : DecodeResult := do
  let bpp := p.depth * channels p.kind
  let stride := (bpp+7)/8
  let mut pos := 0
  let mut dst : ByteArray := ⟨Array.replicate (p.w*p.h*4) 0⟩
  let passes := if p.interlaced then
    [(0,0,8,8),(4,0,8,8),(0,4,4,8),(2,0,4,4),(0,2,2,4),(1,0,2,2),(0,1,1,2)] else [(0,0,1,1)]
  for (x0,y0,dx,dy) in passes do
    if x0 >= p.w || y0 >= p.h then continue
    let w := (p.w - x0 + dx - 1)/dx
    let h := (p.h - y0 + dy - 1)/dy
    let len := (w*bpp+7)/8
    let mut prev := ByteArray.empty
    for j in [:h] do
      if pos + len + 1 > raw.size then throw "size of the decompressed IDAT data does not match the expected size [20204]"
      let f := read8 raw pos
      if f > 4 then throw "illegal PNG filter type encountered [20204]"
      let mut row := ByteArray.emptyWithCapacity len
      for x in [:len] do
        let a := if x < stride then 0 else read8 row (x-stride)
        let b := read8 prev x
        let c := if x < stride then 0 else read8 prev (x-stride)
        row := row.push (byte (read8 raw (pos+x+1) + predict f a b c))
      pos := pos + len + 1
      for i in [:w] do
        let (r,g,b,a) := pixel p row i
        let off := ((y0+j*dy)*p.w+x0+i*dx)*4
        dst := dst.set! off (byte r)
        dst := dst.set! (off+1) (byte g)
        dst := dst.set! (off+2) (byte b)
        dst := dst.set! (off+3) (byte a)
      prev := row
  let gray := p.kind == 0 || p.kind == 4
  let alpha := p.kind >= 4 || p.trns.size != 0
  let color := (if gray then (if alpha then "La" else "L") else (if alpha then "Rgba" else "Rgb")) ++
    (if p.depth == 16 then "16" else "8")
  return ⟨p.w,p.h,dst,color⟩

def hex (n : Nat) : String := Id.run do
  let mut out := ""
  for i in [:8] do
    let k := (n >>> ((7-i)*4)) &&& 15
    if k != 0 || !out.isEmpty || i == 7 then
      out := out.push (Char.ofNat (k + (if k < 10 then 48 else 87)))
  return "0x" ++ out

def chunkDesc (tag : String) : String :=
  let t := tag.toUTF8
  let flag := fun i => (read8 t i &&& 32) != 0
  "ChunkType { type: " ++ tag ++ ", critical: " ++ toString (!(flag 0)) ++
    ", private: " ++ toString (flag 1) ++ ", reserved: " ++ toString (flag 2) ++
    ", safecopy: " ++ toString (flag 3) ++ " }"

def chunkName (src : ByteArray) (i : Nat) : String :=
  (String.fromUTF8? (src.extract (i+4) (i+8))).getD "????"

def decode (o : Options) (src : ByteArray) : DecodeResult := do
  let conv := o.format != "original"
  let resize := o.width + o.height + o.longEdge + o.shortEdge != 0
  let viaImage := conv || resize
  let code := if conv then " [10403]" else " [10301]"
  let trunc := if viaImage then "unexpected end of file" ++ code
    else if o.lossless then "Missing data in the file; the file is truncated [20210]"
    else "jumped past memory while inflating [20204]"
  if !viaImage && !o.lossless && src.size < 33 then
    throw "PNG file is smaller than a PNG header [20204]"
  if src.extract 0 8 != signature then
    if viaImage then throw ("The image format could not be determined" ++ code)
    if o.lossless then throw "Invalid header detected; Not a PNG file [20210]"
    throw "incorrect PNG signature, it's no PNG or corrupted [20204]"
  let w := u32be src 16
  let h := u32be src 20
  let d := read8 src 24
  let kind := read8 src 25
  let mut pal := ByteArray.empty
  let mut trans := ByteArray.empty
  let mut compressed := ByteArray.empty
  let mut i := 8
  let mut finished := false
  for _ in [:src.size/12+1] do
    if i+8 > src.size then break
    let n := u32be src i
    let tag := chunkName src i
    if i == 8 && tag != "IHDR" && (viaImage || !o.lossless) then
      if viaImage then throw ("Format error decoding Png: " ++ chunkDesc tag ++ " chunk appeared before IHDR chunk" ++ code)
      throw "first chunk is not the header chunk [20204]"
    let start := i + 8
    let stop := start + n
    if stop + 4 > src.size then
      if !viaImage && !o.lossless then
        throw "the length of the END symbol 256 in the Huffman tree is 0 [20204]"
      throw trunc
    let expected := u32be src stop
    let actual := crc32 (src.extract (i+4) stop)
    if expected != actual && (["IDAT","IHDR","PLTE","IEND","tRNS"].contains tag || o.lossless) then
      if viaImage then throw ("Format error decoding Png: CRC error: expected " ++ hex expected ++
        " have " ++ hex actual ++ " while decoding " ++ chunkDesc tag ++ " chunk." ++ code)
      if o.lossless then throw ("CRC Mismatch in " ++ tag ++ " chunk; May be recoverable by using --fix [20210]")
      if tag == "IDAT" then
        match inflate (src.extract start stop) with
        | .error _ => throw "end of in buffer memory reached while inflating [20204]"
        | _ => pure ()
      throw "invalid CRC encountered (checking CRC can be disabled) [20204]"
    if tag == "IDAT" then compressed := compressed ++ src.extract start stop
    if tag == "PLTE" then pal := src.extract start stop
    if tag == "tRNS" then trans := src.extract start stop
    if tag == "IEND" then
      finished := true
      break
    i := stop+4
  if !finished then throw trunc
  if w*h == 0 || w*h > 67108864 then throw "invalid image size [20204]"
  if ![1,2,4,8,16].contains d || channels kind == 0 then throw "illegal bit depth or color type [20204]"
  let raw ← match inflate compressed with
    | .ok raw => pure raw
    | .error e =>
      if o.lossless then throw "Invalid data while decompressing [20210]"
      else if e == "bad Adler checksum" then throw "invalid ADLER32 encountered (checking ADLER32 can be disabled) [20204]"
      else throw "end of in buffer memory reached while inflating [20204]"
  rows ⟨w,h,d,kind,read8 src 28 == 1,pal,trans⟩ raw

end Caesium.PngRead
