import Jp.Types
import Jp.Inverse
import Jp.Entropy
namespace Jp.Jpeg
open Jp.Types Jp.Entropy

def hex (n : Nat) : String :=
  let digit := fun i => Char.ofNat (if i < 10 then i + 48 else i + 87)
  String.ofList [digit (n/16%16), digit (n%16)]

@[inline] def byte (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then b[i].toNat else if (i - b.size) % 2 == 0 then 255 else 217

def word (b : ByteArray) (i : Nat) : Nat :=
  byte b i * 256 + byte b (i+1)

structure Frame where
  width : Nat := 0
  height : Nat := 0
  h : Nat := 1
  v : Nat := 1
  planes : Array Plane := #[]
  quant : Array (Array Nat) := Array.replicate 4 #[]
  huff : Array Huff := Array.replicate 8 default
  progressive : Bool := false
  restart : Nat := 0
  jfif : Bool := false
  adobe : Option Nat := none
  scanned : Bool := false
  warning : String := ""

def ceilDiv (a b : Nat) := (a+b-1) / b

def badLength := "Bogus marker length\n"
def early := "Premature end of JPEG file\n"

def readFrame (b : ByteArray) (pos size : Nat) (f : Frame) (prog : Bool) :
    Except String Frame := do
  if !f.planes.isEmpty then throw "Invalid JPEG file structure: two SOF markers\n"
  let bits := byte b pos
  let height := word b (pos+1)
  let width := word b (pos+3)
  let count := byte b (pos+5)
  if width == 0 || height == 0 || count == 0 then
    throw "Empty JPEG image (DNL not supported)\n"
  if size != 6 + count * 3 then throw badLength
  if bits != 8 then throw s!"Unsupported JPEG data precision {bits}\n"
  if count > 10 then throw s!"Too many color components: {count}, max 10\n"
  if width > 65500 || height > 65500 then throw "Maximum supported image dimension is 65500 pixels\n"
  let mut planes : Array Plane := #[]
  let mut h := 1
  let mut v := 1
  for i in [:count] do
    let j := pos+6+3*i
    let id := byte b j
    let hv := byte b (j+1)
    let x := hv / 16
    let y := hv % 16
    if x == 0 || y == 0 || x > 4 || y > 4 then throw "Bogus sampling factors\n"
    h := max x h
    v := max y v
    planes := planes.push { id, h := x, v := y, qt := byte b (j+2) }
  return { f with width, height, planes, h, v, progressive := prog }

def readQuant (b : ByteArray) (pos size : Nat) (f : Frame) : Except String Frame := do
  let mut i := pos
  let mut qt := f.quant
  for _ in [:size] do
    if i ≥ pos+size then break
    let k := byte b i
    let t := k % 16
    if t > 3 then throw s!"Bogus DQT index {t}\n"
    let step := if k < 16 then 1 else 2
    i := i + 1
    if i + 64*step > pos+size then throw badLength
    let mut a := Array.replicate 64 0
    for j in [:64] do
      a := a.set! zigzag[j]! (if step == 1 then byte b i else word b i)
      i := i + step
    qt := qt.set! t a
  return { f with quant := qt }

def readHuff (b : ByteArray) (pos size : Nat) (f : Frame) : Except String Frame := do
  let mut i := pos
  let mut tables := f.huff
  for _ in [:size] do
    if i ≥ pos+size then break
    if i + 17 > pos+size then throw badLength
    let index := byte b i
    let mut lengths := #[]
    let mut values := #[]
    let mut n := 0
    for j in [:16] do
      let len := byte b (i+j+1)
      n := n + len
      lengths := lengths.push len
    i := i + 17
    if n > 256 || i+n > pos+size then throw "Bogus Huffman table definition\n"
    if index / 16 > 1 || index%16 > 3 then throw s!"Bogus DHT index {if index &&& 16 != 0 then index-16 else index}\n"
    for j in [:n] do values := values.push (byte b (i+j))
    i := i + n
    tables := tables.set! (index % 16 + (index / 16)*4) { lengths, values }
  return { f with huff := tables }

def alloc (f : Frame) : Except String (Array Plane) := do
  let cols := ceilDiv f.width (8*f.h)
  let rows := ceilDiv f.height (8*f.v)
  let mut len := 0
  let mut a := #[]
  for p in f.planes do
    let stride := cols*p.h
    let sz := rows*p.v*stride*64
    len := len + sz
    if len > 60000000 then throw "Insufficient memory (case 4)\n"
    a := a.push { p with stride, coeff := Array.replicate sz 0 }
  return a

-- Default Huffman coding for abbreviated sequential streams (JPEG Annex K).
def standard : Nat → Huff
  | 0 => ⟨#[0,1,5,1,1,1,1,1,1,0,0,0,0,0,0,0], Array.range 12⟩
  | 1 => ⟨#[0,3,1,1,1,1,1,1,1,1,1,0,0,0,0,0], Array.range 12⟩
  | 4 => ⟨#[0,2,1,3,3,2,4,3,5,5,4,4,0,0,1,125], #[
      0x01,0x02,0x03,0x00,0x04,0x11,0x05,0x12,0x21,0x31,0x41,0x06,
      0x13,0x51,0x61,0x07,0x22,0x71,0x14,0x32,0x81,0x91,0xa1,0x08,
      0x23,0x42,0xb1,0xc1,0x15,0x52,0xd1,0xf0,0x24,0x33,0x62,0x72,
      0x82,0x09,0x0a,0x16,0x17,0x18,0x19,0x1a,0x25,0x26,0x27,0x28,
      0x29,0x2a,0x34,0x35,0x36,0x37,0x38,0x39,0x3a,0x43,0x44,0x45,
      0x46,0x47,0x48,0x49,0x4a,0x53,0x54,0x55,0x56,0x57,0x58,0x59,
      0x5a,0x63,0x64,0x65,0x66,0x67,0x68,0x69,0x6a,0x73,0x74,0x75,
      0x76,0x77,0x78,0x79,0x7a,0x83,0x84,0x85,0x86,0x87,0x88,0x89,
      0x8a,0x92,0x93,0x94,0x95,0x96,0x97,0x98,0x99,0x9a,0xa2,0xa3,
      0xa4,0xa5,0xa6,0xa7,0xa8,0xa9,0xaa,0xb2,0xb3,0xb4,0xb5,0xb6,
      0xb7,0xb8,0xb9,0xba,0xc2,0xc3,0xc4,0xc5,0xc6,0xc7,0xc8,0xc9,
      0xca,0xd2,0xd3,0xd4,0xd5,0xd6,0xd7,0xd8,0xd9,0xda,0xe1,0xe2,
      0xe3,0xe4,0xe5,0xe6,0xe7,0xe8,0xe9,0xea,0xf1,0xf2,0xf3,0xf4,
      0xf5,0xf6,0xf7,0xf8,0xf9,0xfa]⟩
  | 5 => ⟨#[0,2,1,2,4,4,3,4,7,5,4,4,0,1,2,119], #[
      0x00,0x01,0x02,0x03,0x11,0x04,0x05,0x21,0x31,0x06,0x12,0x41,
      0x51,0x07,0x61,0x71,0x13,0x22,0x32,0x81,0x08,0x14,0x42,0x91,
      0xa1,0xb1,0xc1,0x09,0x23,0x33,0x52,0xf0,0x15,0x62,0x72,0xd1,
      0x0a,0x16,0x24,0x34,0xe1,0x25,0xf1,0x17,0x18,0x19,0x1a,0x26,
      0x27,0x28,0x29,0x2a,0x35,0x36,0x37,0x38,0x39,0x3a,0x43,0x44,
      0x45,0x46,0x47,0x48,0x49,0x4a,0x53,0x54,0x55,0x56,0x57,0x58,
      0x59,0x5a,0x63,0x64,0x65,0x66,0x67,0x68,0x69,0x6a,0x73,0x74,
      0x75,0x76,0x77,0x78,0x79,0x7a,0x82,0x83,0x84,0x85,0x86,0x87,
      0x88,0x89,0x8a,0x92,0x93,0x94,0x95,0x96,0x97,0x98,0x99,0x9a,
      0xa2,0xa3,0xa4,0xa5,0xa6,0xa7,0xa8,0xa9,0xaa,0xb2,0xb3,0xb4,
      0xb5,0xb6,0xb7,0xb8,0xb9,0xba,0xc2,0xc3,0xc4,0xc5,0xc6,0xc7,
      0xc8,0xc9,0xca,0xd2,0xd3,0xd4,0xd5,0xd6,0xd7,0xd8,0xd9,0xda,
      0xe2,0xe3,0xe4,0xe5,0xe6,0xe7,0xe8,0xe9,0xea,0xf2,0xf3,0xf4,
      0xf5,0xf6,0xf7,0xf8,0xf9,0xfa]⟩
  | _ => default

def checkTable (f : Frame) (k : Nat) (ac : Bool) (needed : Bool) : Except String Huff := do
  let idx := if ac then k+4 else k
  let t := f.huff[idx]?.getD default
  if !needed then return t
  let t := if t.values.isEmpty && !f.progressive then standard idx else t
  if k > 3 || t.values.isEmpty then throw s!"Huffman table 0x{hex k} was not defined\n"
  let mut slots := 1
  for count in t.lengths do
    slots := 2*slots
    if count ≥ slots then throw "Bogus Huffman table definition\n"
    slots := slots-count
  if !ac && t.values.any (· > 15) then throw "Bogus Huffman table definition\n"
  return t

def readScan (b : ByteArray) (pos size : Nat) (f : Frame) :
    Except String (Frame × Nat) := do
  let n := byte b pos
  if n == 0 || n > 4 || size != 4 + 2*n then throw badLength
  let endPos := pos+size
  let ss := byte b (endPos-3)
  let se := byte b (endPos-2)
  let ah := byte b (endPos-1) / 16
  let al := byte b (endPos-1) % 16
  let mut warn := f.warning
  if f.progressive then
    if (ss == 0 && se != 0) || (ss != 0 && (n != 1 || se < ss || se > 63)) ||
        (ah != 0 && ah != al+1) || al > 13 then
      throw s!"Invalid progressive parameters Ss={ss} Se={se} Ah={ah} Al={al}\n"
  else if (ss != 0 || se != 63 || ah != 0 || al != 0) && warn.isEmpty then
    warn := "Invalid SOS parameters for sequential JPEG\n"
  let (ss,se,ah,al) := if f.progressive then (ss,se,ah,al) else (0,63,0,0)
  let mut sel : Array Selector := #[]
  let mut cols := ceilDiv f.width (8*f.h)
  let mut rows := ceilDiv f.height (8*f.v)
  for i in [:n] do
    let cid := byte b (pos+1+2*i)
    let ids := byte b (pos+2+2*i)
    let some plane := f.planes.findIdx? (·.id == cid)
      | throw s!"Invalid component ID {cid} in SOS\n"
    let p := f.planes[plane]!
    if n == 1 then
      cols := ceilDiv (f.width*p.h) (8*f.h)
      rows := ceilDiv (f.height*p.v) (8*f.v)
    if (f.quant[p.qt]?.getD #[]).isEmpty then
      throw s!"Quantization table 0x{hex p.qt} was not defined\n"
    let dc ← checkTable f (ids/16) false (ss == 0 && ah == 0)
    let ac ← checkTable f (ids%16) true (se != 0)
    sel := sel.push { plane, dc, ac }
  let planes ← if f.scanned then pure f.planes else alloc f
  let (result, off, warning) := decodeScan b endPos planes sel cols rows f.restart ss se ah al
  return ({ f with planes := result, scanned := true, warning := if !warn.isEmpty then warn else if off == b.size then early else warning }, off)

-- Locate the next unstuffed marker; byte pairs in compressed scans
-- themselves are handled by the entropy reader.
def nextMarker (b : ByteArray) (start : Nat) : Nat × Nat × Nat := Id.run do
  let mut ff := false
  let mut junk := 0
  for i in [start:b.size] do
    let v := byte b i
    if v == 255 then ff := true
    else if ff && v != 0 then return (v,i+1,junk)
    else
      junk := junk + (if ff then 2 else 1)
      ff := false
  return (217,b.size+1,junk)

def readSegment (b : ByteArray) (m pos size : Nat) (f : Frame) : Except String (Frame × Nat) := do
  if m == 218 then return ← readScan b pos size f
  let g ← match m with
    | 192 | 193 | 194 => readFrame b pos size f (m == 194)
    | 196 => readHuff b pos size f
    | 219 => readQuant b pos size f
    | 221 => if size == 2 then pure { f with restart := word b pos } else throw badLength
    | 224 => pure { f with jfif := f.jfif || (size ≥ 5 && word b pos == 0x4a46 && word b (pos+2) == 0x4946) }
    | 238 => if size ≥ 12 && word b pos == 0x4164 && word b (pos+2) == 0x6f62 then
               pure { f with adobe := some (byte b (pos+11)) }
             else pure f
    | _ => pure f
  return (g,pos+size)

def header (b : ByteArray) : Except String Frame := do
  if b.size == 0 then throw "Empty input file\n"
  if byte b 0 != 255 || byte b 1 != 216 then
    let w := if b.size < 2 then early else ""
    throw (w ++ s!"Not a JPEG file: starts with 0x{hex (byte b 0)} 0x{hex (byte b 1)}\n")
  let mut atPos := 2
  let mut f : Frame := {}
  for _ in [:b.size+1] do
    let (m,k,junk) := nextMarker b atPos
    let mut warn := f.warning
    if k > b.size && warn.isEmpty then warn := early
    if junk > 0 && warn.isEmpty then
      warn := s!"Corrupt JPEG data: {junk} extraneous bytes before marker 0x{hex m}\n"
    if m == 217 then
      if f.scanned then return { f with warning := warn }
      if f.planes.isEmpty then throw (warn ++ "JPEG datastream contains no image\n")
      throw (warn ++ "Invalid JPEG file structure: missing SOS marker\n")
    if m == 216 then throw (warn ++ "Invalid JPEG file structure: two SOI markers\n")
    if m == 218 && f.planes.isEmpty then
      throw (warn ++ "Invalid JPEG file structure: SOS before SOF\n")
    if m == 1 || (208 ≤ m && m ≤ 215) then
      atPos := k
      f := { f with warning := warn }
      continue
    if [195,197,198,199,201,202,203,205,206,207].contains m then
      throw (warn ++ s!"Unsupported JPEG process: SOF type 0x{hex m}\n")
    if !(m ≥ 224 && m ≤ 239) && ![192,193,194,196,204,218,219,220,221,254].contains m then
      throw (warn ++ s!"Unsupported marker type 0x{hex m}\n")
    let size := word b k - 2
    let short := if m == 196 && size < 17 then k+2 > b.size
      else if m == 219 && size > 0 then k+3 > b.size || (byte b (k+2)%16 < 4 && k+67 > b.size)
      else k+2+size > b.size || (m ≤ 194 && k+8 > b.size)
    if short && warn.isEmpty then warn := early
    if word b k < 2 && [196,219].contains m then throw (warn ++ badLength)
    if m == 224 && size ≥ 14 && word b (k+2) == 0x4a46 && word b (k+4) == 0x4946 then
      let major := byte b (k+7)
      let minor := byte b (k+8)
      if major != 1 && major != 2 && warn.isEmpty then
        let pad := if minor < 10 then "0" else ""
        warn := s!"Warning: unknown JFIF revision number {major}.{pad}{minor}\n"
    match readSegment b m (k+2) size { f with warning := warn } with
    | .error s => throw (warn ++ s)
    | .ok (g,next) =>
      f := g
      atPos := next
  throw "JPEG datastream contains no image\n"

structure Channel where
  samples : ByteArray
  width : Nat
  height : Nat
  pitch : Nat
  hRatio : Nat
  vRatio : Nat
  deriving Inhabited

def channel (f : Frame) (p : Plane) : Channel :=
  { samples := Jp.Inverse.inverse p (f.quant[p.qt]?.getD #[])
    width := ceilDiv (f.width*p.h) f.h
    height := ceilDiv (f.height*p.v) f.v
    pitch := p.stride*8
    hRatio := f.h/p.h
    vRatio := f.v/p.v }

@[inline] def atChannel (a : Channel) (x y : Nat) : Nat :=
  a.samples[y*a.pitch+x]!.toNat

-- Triangle interpolation of subsampled chroma at pixel centers.
def interpolate (a : Channel) (x y : Nat) : Nat :=
  let i := x / a.hRatio
  let j := y / a.vRatio
  let v := atChannel a i j
  let right := x%2 == 1
  let k := if right then min (i+1) (a.width-1) else i-1
  let l := if y%2 == 1 then min (j+1) (a.height-1) else j-1
  if a.hRatio == 2 && a.width > 2 && a.vRatio == 2 then
    (9*v + 3*atChannel a k j + 3*atChannel a i l + atChannel a k l + (if right then 7 else 8)) / 16
  else if a.hRatio == 2 && a.width > 2 && a.vRatio == 1 then
    (3*v + atChannel a k j + (if right then 2 else 1)) / 4
  else if a.hRatio == 1 && a.vRatio == 2 then
    (3*v + atChannel a i l + (if y%2 == 1 then 2 else 1)) / 4
  else v

@[inline] def shifted (y d : Int) : UInt8 :=
  UInt8.ofNat (min 255 (y + (d+32768)/65536).toNat)

def compose (f : Frame) : Image := Id.run do
  let planes := f.planes.map (channel f)
  let n := planes.size
  let rgb := !f.jfif && (f.adobe == some 0 ||
    (f.adobe.isNone && (f.planes.map (·.id)) == #[82,71,66]))
  let mut out := ByteArray.emptyWithCapacity (f.width*f.height*n)
  for y in [:f.height] do
    for x in [:f.width] do
      if n == 3 && !rgb then
        let lum := Int.ofNat (interpolate planes[0]! x y)
        let cb := Int.ofNat (interpolate planes[1]! x y) - 128
        let cr := Int.ofNat (interpolate planes[2]! x y) - 128
        out := out.push (shifted lum (91881*cr))
        out := out.push (shifted lum (-22554*cb-46802*cr))
        out := out.push (shifted lum (116130*cb))
      else
        for p in planes do
          out := out.push (UInt8.ofNat (interpolate p x y))
  return ⟨f.width,f.height,n,out⟩

def decode (data : ByteArray) : Except String (Image × String) := do
  let f ← header data
  return (compose f, f.warning)

end Jp.Jpeg
