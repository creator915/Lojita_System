import Caesium.Types
import Caesium.Photo
namespace Caesium.Jpeg
open Caesium.Types

private def bytes (xs : List Nat) : ByteArray :=
  ⟨(xs.map byte).toArray⟩

private def segment (tag : Nat) (payload : ByteArray) : ByteArray :=
  bytes [255,tag] ++ be16 (payload.size + 2) ++ payload

private def jfif := segment 224 (bytes [74,70,73,70,0,1,1,0,0,1,0,1,0,0])

-- Zigzag position to row-major frequency index.
private def zz : Array Nat := #[
   0, 1, 8,16, 9, 2, 3,10,
  17,24,32,25,18,11, 4, 5,
  12,19,26,33,40,48,41,34,
  27,20,13, 6, 7,14,21,28,
  35,42,49,56,57,50,43,36,
  29,22,15,23,30,37,44,51,
  58,59,52,45,38,31,39,46,
  53,60,61,54,47,55,62,63]

-- Robidoux frequency weights, scaled by JPEG quality.
private def weights : Array Nat := #[
  16,16,16,18,25,37,56,85,
  16,17,20,27,34,40,53,75,
  16,20,24,31,43,62,91,135,
  18,27,31,40,53,74,106,156,
  25,34,43,53,69,94,131,189,
  37,40,62,74,94,124,169,238,
  56,53,91,106,131,169,226,311,
  85,75,135,156,189,238,311,418]

private def quant (quality : Nat) : Array Nat :=
  let q := max 1 (min 100 quality)
  let scale := if q < 50 then 5000 / q else 200 - 2*q
  zz.map fun i => min 32767 (max 1 ((weights[i]! * scale + 50) / 100))

private def sampling (o : Options) (gray : Bool) : Nat × Nat :=
  if gray then (1,1) else
  match o.chroma.toLower.replace ":" "" with
  | "444" => (1,1)
  | "422" => (2,1)
  | "440" => (1,2)
  | "411" => (4,1)
  | "420" => (2,2)
  | _ => if o.lossless then (1,1) else (2,2)

-- Fixed-point RGB -> centered Y, Cb, Cr. Alpha is not part of JPEG.
private def sample (im : Image) (x y c : Nat) : Int :=
  let i := (min y (im.h-1) * im.w + min x (im.w-1)) * 4
  let r : Int := read8 im.pixels i
  let g : Int := read8 im.pixels (i+1)
  let b : Int := read8 im.pixels (i+2)
  match c with
  | 0 => (19595*r + 38470*g + 7471*b + 32768) / 65536 - 128
  | 1 => (-11059*r - 21709*g + 32768*b + 32767) / 65536
  | _ => (32768*r - 27439*g - 5329*b + 32767) / 65536

private def downsample (im : Image) (x y c sx sy : Nat) : Int := Id.run do
  if sx == 1 && sy == 1 then return sample im x y c
  let mut sum : Int := 0
  for j in [:sy] do
    for i in [:sx] do
      sum := sum + sample im (x*sx+i) (y*sy+j) c
  -- Alternate tie direction to avoid accumulating a half-sample bias.
  let n := sx * sy
  return (sum + Int.ofNat (n/2 - 1 + x%2)) / Int.ofNat n

-- Two-pass integer DCT. Row values retain two fractional bits;
-- the column pass leaves the common factor of eight for quantization.
private def transform (a : Array Int) (k step : Nat) (row : Bool) : Array Int :=
  let x0 := a[k]!
  let x1 := a[k+step]!
  let x2 := a[k+2*step]!
  let x3 := a[k+3*step]!
  let x4 := a[k+4*step]!
  let x5 := a[k+5*step]!
  let x6 := a[k+6*step]!
  let x7 := a[k+7*step]!
  let t0 := x0+x7
  let t1 := x1+x6
  let t2 := x2+x5
  let t3 := x3+x4
  let t4 := x3-x4
  let t5 := x2-x5
  let t6 := x1-x6
  let t7 := x0-x7
  let fast := fun (v : Int) => if row then v*4 else (v+2)/4
  let rot := fun (v : Int) => if row then (v+1024)/2048 else (v+16384)/32768
  let even := (t1-t2+t0-t3)*4433
  let u := (t4+t7)*(-7373)
  let v := (t5+t6)*(-20995)
  let w := (t4+t6+t5+t7)*9633
  let p := (t4+t6)*(-16069) + w
  let q := (t5+t7)*(-3196) + w
  #[fast (t0+t1+t2+t3), rot (t7*12299+u+q),
    rot (even+(t0-t3)*6270), rot (t6*25172+v+p),
    fast (t0-t1-t2+t3), rot (t5*16819+v+q),
    rot (even-(t1-t2)*15137), rot (t4*2446+u+p)]

-- Sparse run-coded AC data. The Huffman alphabet is determined later,
-- once the scan order and progressive end-of-band runs are known.
private structure AC where
  sym : Nat
  size : Nat := 0
  bits : Nat := 0
  deriving Inhabited

private def amplitude (run : Nat) (v : Int) : AC :=
  let n := v.natAbs
  let s := if n == 0 then 0 else n.log2 + 1
  ⟨run*16+s, s, if v < 0 then (1 <<< s) - 1 - n else n⟩

private structure Block where
  dc : Int
  ac : Array AC := #[]
  eob : Bool := true
  deriving Inhabited

private def block (im : Image) (qt : Array Nat) (c sx sy bx blockY : Nat) : Block := Id.run do
  let mut a := Array.emptyWithCapacity 64
  for y in [:8] do
    for x in [:8] do
      a := a.push (downsample im (bx*8+x) (blockY*8+y) c sx sy)
  let mut rows := Array.emptyWithCapacity 64
  for y in [:8] do
    rows := rows ++ transform a (8*y) 1 true
  let mut cols := Array.emptyWithCapacity 64
  for x in [:8] do
    cols := cols ++ transform rows x 8 false
  let mut dc := 0
  let mut ac := #[]
  let mut run := 0
  for i in [:64] do
    let j := zz[i]!
    let v := cols[j%8*8+j/8]!
    let d := qt[i]! * 8
    let n := Int.ofNat ((v.natAbs + d/2)/d)
    let value := if v < 0 then -n else n
    if i == 0 then
      dc := if qt[i]! == 1 && value == -1024 then -1023 else if qt[i]! >= 800 && v.natAbs*5 < 3*d then 0 else value
    else if n == 0 then
      run := run + 1
    else
      for _ in [:run/16] do
        ac := ac.push { sym := 240 }
      ac := ac.push (amplitude (run%16) value)
      run := 0
  return ⟨dc, ac, run != 0⟩

private structure Plane where
  width : Nat
  height : Nat
  blocks : Array Block
  deriving Inhabited

private def plane (im : Image) (qt : Array Nat) (c sx sy : Nat) : Plane := Id.run do
  let nx := (im.w-1)/(8*sx) + 1
  let ny := (im.h-1)/(8*sy) + 1
  let mut blocks := Array.emptyWithCapacity (nx*ny)
  for y in [:ny] do
    for x in [:nx] do
      blocks := blocks.push (block im qt c sx sy x y)
  return ⟨nx, ny, blocks⟩

-- Optimized canonical Huffman trees. Equal frequencies choose the
-- higher index first; reserve a dummy leaf for the forbidden all-ones code.
private def least (f : Array Nat) (skip : Nat) : Nat := Id.run do
  let mut k := 257
  for i in [:257] do
    if i != skip && f[i]! != 0 && (k == 257 || f[i]! <= f[k]!) then k := i
  return k

private def lengths (hist : Array Nat) : Array Nat := Id.run do
  let mut f := hist.push 1
  let mut groups := (Array.range 257).map fun k => [k]
  let mut sizes := Array.replicate 257 0
  for _ in [:256] do
    let i := least f 257
    let j := least f i
    if j == 257 then break
    f := f.set! i (f[i]! + f[j]!)
    f := f.set! j 0
    let group := groups[i]! ++ groups[j]!
    for k in group do
      sizes := sizes.set! k (sizes[k]!+1)
    groups := groups.set! i group
  return sizes

private structure Book where
  header : ByteArray
  code : Array (Nat × Nat)
  deriving Inhabited

private def book (hist : Array Nat) (table : Nat) : Book := Id.run do
  let sizes := lengths hist
  let mut count := Array.replicate 257 0
  let mut depth := 0
  for size in sizes do
    count := count.set! size (count[size]! + 1)
    depth := max depth size
  let mut symbols := ByteArray.empty
  for size in [1:depth+1] do
    for i in [:256] do
      if sizes[i]! == size then symbols := symbols.push (byte i)
  -- Replace deepest sibling pairs by a parent and split a shorter
  -- leaf to compensate. This retains both the leaf count and Kraft sum.
  for k in [:depth-16] do
    let i := depth - k
    for _ in [:count[i]!/2] do
      let mut j := i-2
      for _ in [:i] do
        if count[j]! > 0 then break
        j := j-1
      count := count.set! i (count[i]!-2)
      count := count.set! (i-1) (count[i-1]!+1)
      count := count.set! j (count[j]!-1)
      count := count.set! (j+1) (count[j+1]!+2)
  for k in [:16] do
    let i := 16-k
    if count[i]! != 0 then
      count := count.set! i (count[i]!-1)
      break
  let mut header := bytes [table/2 * 16 + table%2]
  let mut code := Array.replicate 256 (0,0)
  let mut val := 0
  let mut pos := 0
  for size in [1:17] do
    header := header.push (byte count[size]!)
    for _ in [:count[size]!] do
      code := code.set! (read8 symbols pos) (size,val)
      pos := pos + 1
      val := val + 1
    val := val*2
  return ⟨header ++ symbols, code⟩

-- Table slots: 0/1 DC luminance/chrominance, 2/3 AC.
private structure Token where
  table : Nat
  data : AC

private def interleave (planes : Array Plane) (hs vs : Nat) (baseline : Bool) :
    Array Token := Id.run do
  let mut prev := #[0,0,0]
  let mut toks := #[]
  for my in [:(planes[0]!.height + vs-1)/vs] do
    for mx in [:(planes[0]!.width + hs-1)/hs] do
      for c in [:planes.size] do
        let p := planes[c]!
        let h := if c == 0 then hs else 1
        let v := if c == 0 then vs else 1
        let t := min c 1
        for j in [:v] do
          for i in [:h] do
            let x := mx*h+i
            let y := my*v+j
            -- Padded blocks extend the predictor without any AC energy.
            let b : Block := if x < p.width && y < p.height then
              p.blocks[y*p.width+x]! else { dc := prev[c]! }
            toks := toks.push (Token.mk t (amplitude 0 (b.dc-prev[c]!)))
            prev := prev.set! c b.dc
            if baseline then
              for a in b.ac do
                toks := toks.push ⟨t+2,a⟩
              if b.eob then toks := toks.push ⟨t+2,{ sym := 0 }⟩
  return toks

private def eobRun (t n : Nat) : Token :=
  let s := n.log2
  ⟨t, ⟨s*16, s, n - (1 <<< s)⟩⟩

private def spectral (p : Plane) (t : Nat) : Array Token := Id.run do
  let mut toks := #[]
  let mut run := 0
  for b in p.blocks do
    if !b.ac.isEmpty then
      if run > 0 then toks := toks.push (eobRun t run)
      run := 0
      for a in b.ac do
        toks := toks.push (Token.mk t a)
    if b.eob then run := run + 1
    if run == 32767 then
      toks := toks.push (eobRun t run)
      run := 0
  if run > 0 then toks := toks.push (eobRun t run)
  return toks

private def stuffed (out : ByteArray) (v : Nat) : ByteArray :=
  let b := byte v
  let a := out.push b
  if b == 255 then a.push 0 else a

private def scan (out : ByteArray) (sos : List Nat) (tables : List Nat)
    (toks : Array Token) : ByteArray := Id.run do
  let mut freq := Array.replicate 1024 0
  for tok in toks do
    let i := tok.table*256 + tok.data.sym
    freq := freq.set! i (freq[i]!+1)
  let mut out := out
  let mut books := Array.replicate 4 (default : Book)
  let mut codes := ByteArray.empty
  for t in tables do
    let b := book (freq.extract (256*t) (256*t+256)) t
    codes := codes ++ b.header
    books := books.set! t b
  out := out ++ segment 196 codes ++ segment 218 (bytes sos)
  let mut buf := 0
  let mut len := 0
  for tok in toks do
    let a := tok.data
    let (s,v) := books[tok.table]!.code[a.sym]!
    buf := (((buf <<< s) + v) <<< a.size) + a.bits
    len := len + s + a.size
    for _ in [:len/8] do
      len := len - 8
      out := stuffed out (buf >>> len)
    buf := buf % (1 <<< len)
  if len > 0 then out := stuffed out (((buf+1) <<< (8-len))-1)
  return out

-- Standard 3:1 quantization tables for the lossless conversion intermediate.
private def luma75 : Array Nat := #[8,6,6,7,6,5,8,7,7,7,9,9,8,10,12,20,13,12,11,11,12,25,18,19,15,20,29,26,31,30,29,26,28,28,32,36,46,39,32,34,44,35,28,28,40,55,41,44,48,49,52,52,52,31,39,57,61,56,50,60,46,51,52,50]
private def chroma75 : Array Nat := #[9,9,9,12,11,12,24,13,13,24,50,33,28,33,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50]

private def qpack (qt : Array Nat) (id : Nat) : ByteArray :=
  if qt.any (· > 255) then
    qt.foldl (fun acc x => acc ++ be16 x) (bytes [16+id])
  else bytes [id] ++ ⟨qt.map byte⟩

private def publish (o : Options) (w h hs vs : Nat) (qt qt2 : Array Nat)
    (planes : Array Plane) (marker markers : ByteArray) : ByteArray := Id.run do
  let gray := planes.size == 1
  let dqt := qpack qt 0 ++ (if gray then ByteArray.empty else qpack qt2 1)
  let mut out := bytes [255,216] ++ marker ++ markers ++ segment 219 dqt
  let components := if gray then [1,1,17,0] else [3,1,16*hs+vs,0,2,17,1,3,17,1]
  out := out ++ segment (if !o.baseline then 194 else if qt.any (· > 255) then 193 else 192)
    (bytes [8] ++ be16 h ++ be16 w ++ bytes components)
  let first := interleave planes hs vs o.baseline
  if o.baseline then
    let sos := if gray then [1,1,0] else [3,1,0,2,17,3,17]
    out := scan out (sos ++ [0,63,0]) (if gray then [0,2] else [0,2,1,3]) first
  else
    let sos := if gray then [1,1,0] else [3,1,0,2,16,3,16]
    out := scan out (sos ++ [0,0,0]) (if gray then [0] else [0,1]) first
    for c in [:planes.size] do
      let t := min c 1
      out := scan out [1,c+1,t,1,63,0] [2+t] (spectral planes[c]! (2+t))
  return out ++ bytes [255,217]

private def render (o : Options) (im : Image) (markers : ByteArray) : EncodeResult := do
  if im.w == 0 || im.h == 0 || im.w > 65500 || im.h > 65500 then
    throw "Invalid JPEG dimensions"
  if im.pixels.size < 4*im.w*im.h then throw "Incomplete RGBA image"
  let gray := im.color.startsWith "L" || im.color.toLower.startsWith "gray"
  let (hs,vs) := sampling o gray
  let qt := if o.lossless then luma75 else quant o.quality
  let qt2 := if o.lossless then chroma75 else qt
  let mut planes := #[plane im qt 0 1 1]
  if !gray then
    planes := planes.push (plane im qt2 1 hs vs)
    planes := planes.push (plane im qt2 2 hs vs)
  let marker := if o.lossless then jfif.set! 10 2 else jfif
  return publish o im.w im.h hs vs qt qt2 planes marker markers

def encode (o : Options) (im : Image) : EncodeResult :=
  render o im (if o.exif then jfif.set! 10 2 else ByteArray.empty)

-- Recode the scan order and Huffman trees without dequantizing DCT coefficients.
private def unpackBlock (coef : Array Int) : Block := Id.run do
  let mut run := 0
  let mut ac := #[]
  for i in [1:64] do
    if coef[i]! == 0 then
      run := run+1
    else
      for _ in [:run/16] do ac := ac.push {sym := 240}
      ac := ac.push (amplitude (run%16) coef[i]!)
      run := 0
  return ⟨coef[0]!,ac,run != 0⟩

def transcode (src : ByteArray) (o : Options) (marker markers : ByteArray) : Option ByteArray := do
  let (fr,coefs,_) ← Caesium.Photo.readPhoto src
  guard (fr.comps.size == 1 || fr.comps.size == 3)
  let c := fr.comps[0]!
  guard (c.nx == fr.mx && c.ny == fr.my && c.id == 1)
  let qt2 := (fr.comps[1]?.getD c).quant
  let mut planes := #[]
  for i in [:fr.comps.size] do
    let p := fr.comps[i]!
    guard (i == 0 || (p.nx == 1 && p.ny == 1 && p.quant == qt2 && p.id == i+1))
    let nx := Caesium.Photo.up (fr.w*p.nx) (8*fr.mx)
    let ny := Caesium.Photo.up (fr.h*p.ny) (8*fr.my)
    let mut blocks := #[]
    for y in [:ny] do
      for x in [:nx] do
        let some a := coefs[p.base+y*p.stride+x]? | none
        blocks := blocks.push (unpackBlock a)
    planes := planes.push (Plane.mk nx ny blocks)
  return publish o fr.w fr.h fr.mx fr.my c.quant qt2 planes marker markers

def compress (o : Options) (src : ByteArray) (im : Image) : EncodeResult := do
  let mut markers := ByteArray.empty
  let mut marker := jfif
  let mut pos := 2
  let mut same := false
  for _ in [:src.size] do
    let some seg := Caesium.Photo.segment src pos | break
    let tag := seg.tag
    let p := seg.dataPos
    if tag == 218 || tag == 217 then break
    if tag == 192 || tag == 193 || tag == 194 then
      same := u16be src (p+1) == im.h && u16be src (p+3) == im.w
    if (224 <= tag && tag <= 239) || tag == 254 then
      let icc := tag == 226 && u32be src p == 0x4943435f
      if o.lossless && tag == 224 && u32be src p == 0x4a464946 then
        marker := src.extract pos seg.stop
      if (if icc then !o.stripIcc else o.exif) then
        markers := markers ++ src.extract (p-4) seg.stop
    pos := seg.stop
  if o.lossless && same then
    if let some data := transcode src o marker markers then return data
    if let some data := Caesium.Photo.optimize src o then return data
  render o im markers

end Caesium.Jpeg
