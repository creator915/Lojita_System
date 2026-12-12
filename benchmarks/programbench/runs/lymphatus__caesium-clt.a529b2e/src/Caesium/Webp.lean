import Caesium.Types
namespace Caesium.Webp
open Caesium.Types

private def chunk (name : String) (b : ByteArray) :=
  name.toUTF8 ++ le32 b.size ++ (if b.size % 2 == 1 then b.push 0 else b)

private def riff (b : ByteArray) :=
  "RIFF".toUTF8 ++ le32 (4+b.size) ++ "WEBP".toUTF8 ++ b

-- VP8L uses little-endian bits except that Huffman words are sent MSB first.
private structure Writer where
  buf : ByteArray := ByteArray.empty
  acc : Nat := 0
  n : Nat := 0

private def Writer.put (w : Writer) (v bits : Nat) : Writer := Id.run do
  let mut a := w.acc + ((v % (1 <<< bits)) <<< w.n)
  let mut b := w.buf
  let n := bits+w.n
  for _ in [:n/8] do
    b := b.push (byte a)
    a := a >>> 8
  return ⟨b,a,n%8⟩

private def Writer.finish (w : Writer) :=
  if w.n == 0 then w.buf else w.buf.push (byte w.acc)

private def reverseBits (v n : Nat) : Nat := Id.run do
  let mut r := 0
  for i in [:n] do r := r*2 + ((v >>> i) &&& 1)
  return r

private abbrev Ns := Array Nat

private def codes (lens : Ns) : Ns := Id.run do
  let mut count := Array.replicate 16 0
  for l in lens do
    if l != 0 then count := count.set! l (count[l]! + 1)
  let mut next := Array.replicate 16 0
  for i in [1:16] do
    next := next.set! i (2*(next[i-1]! + count[i-1]!))
  let mut out := #[]
  for l in lens do
    out := out.push (reverseBits next[l]! l)
    next := next.set! l (next[l]!+1)
  return out

private def order : Ns := #[17,18,0,1,2,3,4,5,16,6,7,8,9,10,11,12,13,14,15]
private def component (p k : Nat) := (p >>> (k*8)) &&& 255
private def combine (f : Nat → Nat → Nat) (p q : Nat) : Nat := Id.run do
  let mut x := 0
  for i in [:4] do
    x := x ||| ((f (component p i) (component q i) % 256) <<< (8*i))
  return x

private def packed (r g b a : Nat) := b + (g <<< 8) + (r <<< 16) + (a <<< 24)

private structure Tree where
  len : Ns
  vals : Ns

private def Tree.emit (t : Tree) (w : Writer) (v : Nat) :=
  if t.len.isEmpty then w else w.put t.vals[v]! t.len[v]!

-- Use the simple form for tiny alphabets. Otherwise construct a complete,
-- frequency-ordered balanced code, describing runs of absent symbols with 18.
private def writeTree (w : Writer) (freq : Ns) : Writer × Tree := Id.run do
  let mut syms : Ns := #[]
  for i in [:freq.size] do
    if freq[i]! > 0 then syms := syms.push i
  if syms.isEmpty then syms := #[0]
  let n := syms.size
  if n <= 2 && syms[n-1]! < 256 then
    let x := syms[0]!
    let wide := decide (x > 1)
    let w := (((w.put 1 1).put (n-1) 1).put wide.toNat 1).put x (if wide then 8 else 1)
    if n == 1 then return (w,⟨#[],#[]⟩)
    return (w.put syms[1]! 8, ⟨Array.replicate freq.size 1,
      (Array.replicate freq.size 0).set! syms[1]! 1⟩)
  syms := syms.qsort (fun i j => freq[i]! > freq[j]!)
  let k := n.log2
  let mut lens := Array.replicate freq.size 0
  for i in [:n] do
    lens := lens.set! syms[i]! (if i+n < 2 <<< k then k else k+1)
  let cl := #[0,k,k+1,18]
  let mut m := 4
  for i in [:19] do
    if cl.contains order[i]! then m := max m (i+1)
  let mut w := (w.put 0 1).put (m-4) 4
  for i in [:m] do w := w.put (if cl.contains order[i]! then 2 else 0) 3
  w := w.put 0 1
  let mut zeros := 0
  for i in [:lens.size+1] do
    if lens[i]? == some 0 then
      zeros := zeros + 1
    else
      for _ in [:zeros/138] do w := (w.put 3 2).put 127 7
      let rem := zeros % 138
      if rem >= 11 then w := (w.put 3 2).put (rem-11) 7
      else w := w.put 0 (2*rem)
      zeros := 0
      if i < lens.size then w := w.put (if lens[i]! == k then 2 else 1) 2
  return (w,⟨lens,codes lens⟩)

private def runSym (n : Nat) :=
  if n <= 4 then n-1 else
    let k := (n-1).log2
    2*k + (((n-1) >>> (k-1)) &&& 1)

private def inc (a : Ns) (i : Nat) := a.set! i (a[i]!+1)

private def dataBits (w : Writer) (pixels : Ns) (main : Bool) : Writer := Id.run do
  let mut g := Array.replicate 280 0
  let mut r := Array.replicate 256 0
  let mut b := Array.replicate 256 0
  let mut a := Array.replicate 256 0
  let mut runs : Ns := #[]
  let mut d := Array.replicate 40 0
  let mut i := 0
  for j in [:pixels.size] do
    if j < i then continue
    let p := pixels[j]!
    let mut n := 0
    if j > 0 && p == pixels[j-1]! && pixels.size > 256 then
      for t in [j:min pixels.size (j+4096)] do
        if p != pixels[t]! then break
        n := n+1
    if n >= 4 then
      g := inc g (256+runSym n)
      d := inc d 1
      i := j+n
      runs := runs.push n
    else
      runs := runs.push 0
      g := inc g (component p 1)
      r := inc r (component p 2)
      b := inc b (component p 0)
      a := inc a (component p 3)
  let (w,tg) := writeTree (w.put 0 (if main then 2 else 1)) g
  let (w,tr) := writeTree w r
  let (w,tb) := writeTree w b
  let (w,ta) := writeTree w a
  let (w,_) := writeTree w d
  let mut w := w
  i := 0
  for n in runs do
    if n == 0 then
      let p := pixels[i]!
      w := tg.emit w (component p 1)
      w := tr.emit w (component p 2)
      w := tb.emit w (component p 0)
      w := ta.emit w (component p 3)
      i := i+1
    else
      let k := runSym n
      w := (tg.emit w (256+k)).put (n-1) (k/2-1)
      i := i+n
  return w

private def lossless (width height : Nat) (ps colors : Ns) (alpha : Bool) := Id.run do
  let hdr := (width-1) + ((height-1) <<< 14) + (alpha.toNat <<< 28)
  let mut w : Writer := {buf := (ByteArray.empty.push 47) ++ le32 hdr}
  let mut data := ps
  if colors.size <= 256 then
    let palette := colors.qsort (· < ·)
    let mut prev := 0
    let mut diffs := #[]
    for c in palette do
      diffs := diffs.push (combine (fun x y => x+256-y) c prev)
      prev := c
    w := dataBits ((w.put 7 3).put (colors.size-1) 8) diffs false
    let bits := if colors.size <= 2 then 1 else if colors.size <= 4 then 2 else if colors.size <= 16 then 4 else 8
    let mut idx := #[]
    let mut v := 0
    let mut s := 0
    for i in [:ps.size] do
      v := v ||| ((palette.idxOf ps[i]!) <<< s)
      s := s+bits
      if s == 8 || (i+1)%width == 0 then
        idx := idx.push (packed 0 v 0 255)
        s := 0
        v := 0
    data := idx
  else
    -- Subtract green to decorrelate the channels, then encode the
    -- residual of the left predictor in each 128-pixel tile.
    w := w.put 5 3
    let count := ((width+127)/128)*((height+127)/128)
    w := dataBits ((w.put 1 3).put 5 3) (Array.replicate count (packed 0 1 0 255)) false
    let mut prev := 0xff000000
    let mut above := 0xff000000
    data := #[]
    for i in [:ps.size] do
      let g := component ps[i]! 1
      let p := combine (fun x y => x+256-y) ps[i]! (packed g 0 g 0)
      let ref := if i%width == 0 then above else prev
      data := data.push (combine (fun x y => x+256-y) p ref)
      if i%width == 0 then above := p
      prev := p
  return riff (chunk "VP8L" (dataBits (w.put 0 1) data true).finish)

-- Range coding for a VP8 key frame with a single DC-predicted 16x16 block.
private structure Range where
  lo : Nat := 0
  span : Nat := 255
  shifts : Nat := 0

private def Range.bit (r : Range) (b : Bool) (p : Nat := 128) : Range :=
  let split := 1 + (((r.span-1)*p) >>> 8)
  let span := if b then r.span-split else split
  let k := 7-span.log2
  ⟨(r.lo + (if b then split else 0)) <<< k, span <<< k, r.shifts+k⟩

private def Range.finish (r : Range) : ByteArray := Id.run do
  let n := (r.shifts+7)/8 + 2
  let v := r.lo <<< (8*n-8-r.shifts)
  let mut out := ByteArray.empty
  for i in [:n] do out := out.push (byte (v >>> (8*(n-i-1))))
  return out

private def magnitudeProbs (cat : Nat) : Ns :=
  match cat with
  | 0 => #[173,148,140]
  | 1 => #[176,155,140,135]
  | 2 => #[180,157,141,134,130]
  | _ => #[254,254,243,230,196,177,153,140,133,130,129]

private def yProbs : Ns := #[198,35,237,223,193,187,162,160,145,155,62]

private def uvProbs (mask ctx : Nat) : Ns :=
  if ctx == 0 then #[if mask == 0 then 253 else 0,9,248,251,207,208,255,192,128,128,128]
  else if ctx == 1 then
    let ps : Ns := #[175,13,224,243,193,185,249,198,255,255,128]
    ps.mapIdx fun i p => if i != 0 && (mask >>> i) % 2 == 1 then 0 else p
  else #[73,17,171,221,161,179,236,167,255,234,128]

private def dc (r : Range) (p : Ns) (v : Int) (end1 end2 : Nat) : Range := Id.run do
  let x := v.natAbs
  let mut r := r.bit (x > 0) p[0]!
  if x == 0 then return r
  r := (r.bit true p[1]!).bit (x >= 2) p[2]!
  if x >= 2 then
    r := r.bit (x >= 5) p[3]!
    if x < 5 then
      r := r.bit (x >= 3) p[4]!
      if x >= 3 then r := r.bit (x == 4) p[5]!
    else
      r := r.bit (x >= 11) p[6]!
      if x < 11 then
        r := r.bit (x >= 7) p[7]!
        if x < 7 then r := r.bit (x == 6) 159
        else r := (r.bit (x >= 9) 165).bit (x%2 == 0) 145
      else
        let cat := if x < 19 then 0 else if x < 35 then 1 else if x < 67 then 2 else 3
        r := (r.bit (cat >= 2) p[8]!).bit (cat%2 == 1) p[9+cat/2]!
        let probs := magnitudeProbs cat
        let y := x - (3+(8 <<< cat))
        for i in [:probs.size] do
          r := r.bit ((y >>> (probs.size-i-1))%2 == 1) probs[i]!
  return (r.bit (v < 0)).bit false (if x == 1 then end1 else end2)

private def uvContext (a : Array Int) (i : Nat) : Nat :=
  (i%2 == 1 && a[i-1]! != 0).toNat + (decide (i >= 2) && a[i-2]! != 0).toNat

private def residues (y : Int) (u v : Array Int) (mask : Nat) : Range := Id.run do
  let mut r := dc {} yProbs y 184 81
  for _ in [:16] do r := r.bit false 253
  for a in [u,v] do
    for i in [:4] do
      r := dc r (uvProbs mask (uvContext a i)) a[i]! 239 155
  return r

private def dcQ : Ns := #[
  4,5,6,7,8,9,10,10,11,12,13,14,15,16,17,17,
  18,19,20,20,21,21,22,22,23,23,24,25,25,26,27,28,
  29,30,31,32,33,34,35,36,37,37,38,39,40,41,42,43,
  44,45,46,46,47,48,49,50,51,52,53,54,55,56,57,58,
  59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,
  75,76,76,77,78,79,80,81,82,83,84,85,86,87,88,89,
  91,93,95,96,98,100,101,102,104,106,108,110,112,114,116,118,
  122,124,126,128,130,132,134,136,138,140,143,145,148,151,154,157]

private def quantIndex (quality : Nat) : Nat := Id.run do
  let scale := if quality <= 75 then quality*2 else min 100 quality*6-300
  for i in [:128] do
    if i^3*300 >= scale*127^3 then return 127-i
  return 0

-- Prepacked entropy update codewords for the DC-only first partition.
-- The mask denotes probability nodes where all samples took the right branch.
private def updateWord (mask : Nat) : ByteArray :=
  match mask with
  | 1   => ⟨#[160,2,116,1,64,0,0]⟩
  | 9   => ⟨#[160,2,116,186,0,3,152,0]⟩
  | 73  => ⟨#[160,2,116,186,1,248,0,3,176,0]⟩
  | 585 => ⟨#[160,2,116,186,1,248,1,248,0,3,200,0]⟩
  | 841 => ⟨#[160,2,116,186,1,248,1,250,1,252,0,7,144,0]⟩
  | 329 => ⟨#[160,2,116,186,1,248,1,250,0,3,200,0]⟩
  | _   => ⟨#[164,0,3,112,0]⟩

private def updateMask (u v : Array Int) : Nat :=
  let x := u[1]!.natAbs
  let y := v[1]!.natAbs
  if u[0]! == 0 || v[0]! == 0 then 0
  else if min x y >= 67 then 841
  else if min x y >= 35 then 329
  else if min x y >= 19 && max x y < 35 then 585
  else if min x y >= 11 then 73
  else if min x y >= 5 then 9
  else 1

private def header (q mask : Nat) : ByteArray :=
  let strength := if q == 0 then 0 else if q <= 9 then (q+1)/4+1
    else if q <= 19 then (q+2)/4 else if q <= 38 then (q*3+2)/10
    else if q <= 57 then (q-5)/3+1 else if q <= 75 then 18+(q-57)*11/18
    else min 63 (29+(q-75)*4/5)
  (⟨#[byte (strength/4),byte (strength*64),byte (2*q),37]⟩ : ByteArray) ++ updateWord mask

private def quantize (x : Int) (d : Nat) : Int :=
  let n : Int := (x.natAbs + d/2)/d
  if x < 0 then -n else n


-- Spread DC rounding error horizontally and vertically over the four UV blocks.
private def chromaDC (x : Int) (d : Nat) : Array Int :=
  let a := quantize x d
  let mid := x + (x-a*d).tdiv 2
  let m := quantize mid d
  #[a,m,m,quantize (x+((mid-m*d)*7).tdiv 8) d]

private def solid (width height p quality : Nat) : ByteArray :=
  let r := component p 2
  let g := component p 1
  let b := component p 0
  let y : Int := (16839*r+33059*g+6420*b+32768)/65536
  let u : Int := (-9719*(r : Int)-19081*(g : Int)+28800*(b : Int)+32768)/65536
  let v : Int := (28800*(r : Int)-24116*(g : Int)-4684*(b : Int)+32768)/65536
  let q := quantIndex quality
  let d := min 132 dcQ[q-2]!
  let y0 := (y-112)*32
  let step := dcQ[q]!
  let coeff : Int := (y0.natAbs*8 + 3*step) / (8*step)
  let a := chromaDC (8*u) d
  let b := chromaDC (8*v) d
  let mask := updateMask a b
  let tokens := residues (if y0 < 0 then -coeff else coeff) a b mask
  let head := header q mask
  let frame : ByteArray := ⟨#[byte (16+32*head.size),byte (head.size/8),0,157,1,42]⟩
  let data := frame ++ le16 width ++ le16 height ++ head ++ tokens.finish
  riff (chunk "VP8 " (if data.size % 2 == 1 then data.push 0 else data))

-- Larger lossy images use quality-controlled RGB rounding before VP8L;
-- alpha is never quantized. The number of levels rises with quality.
private def reduceRGB (p step : Nat) :=
  let f := fun i => min 255 (((component p i + step/2)/step)*step)
  packed (f 2) (f 1) (f 0) (component p 3)

def encode (o : Options) (im : Image) : EncodeResult := do
  if im.w == 0 || im.h == 0 || im.w > 16383 || im.h > 16383 || im.pixels.size < im.w*im.h*4 then
    throw "invalid WebP image"
  let mut ps := #[]
  let mut colors := #[]
  let mut alpha := false
  for i in [:im.w*im.h] do
    let atC := fun k => read8 im.pixels (i*4+k)
    let p := packed (atC 0) (atC 1) (atC 2) (atC 3)
    if atC 3 != 255 then alpha := true
    ps := ps.push p
    if colors.size <= 256 && !colors.contains p then colors := colors.push p
  if !o.lossless && colors.size == 1 && im.w <= 16 && im.h <= 16 then
    let out := solid im.w im.h (if component colors[0]! 3 == 0 then 0 else colors[0]!) o.quality
    if !alpha then return out
    let ext := le32 16 ++ le16 (im.w-1) ++ le32 ((im.h-1)*256)
    let mask : ByteArray := ⟨#[byte 0] ++ Array.replicate (im.w*im.h) (byte (component colors[0]! 3))⟩
    return riff (chunk "VP8X" ext ++ chunk "ALPH" mask ++ out.extract 12 out.size)
  if !o.lossless && colors.size > 256 && o.quality < 100 then
    let step := 2 + (100-o.quality)^2 / 192
    ps := ps.map (fun p => reduceRGB p step)
    colors := #[]
    for p in ps do
      if colors.size > 256 then break
      if !colors.contains p then colors := colors.push p
  return lossless im.w im.h ps colors alpha


private structure Reader where
  data : ByteArray
  offset : Nat

private abbrev Read := StateT Reader (Except String)

private def peek (r : Reader) (n : Nat) :=
  (u32le r.data (r.offset/8) >>> (r.offset%8)) % (1 <<< n)

private def bits (n : Nat) : Read Nat := do
  let r ← get
  if r.offset+n > r.data.size*8 then throw "truncated VP8L"
  set {r with offset := r.offset+n}
  return peek r n

private structure Table where
  width : Nat
  lookup : Ns
  deriving Inhabited

private def Table.readSym (t : Table) : Read Nat := do
  let entry := t.lookup[peek (← get) t.width]!
  let _ ← bits (entry%16)
  return entry/16

private def makeTable (lens : Ns) : Read Table := do
  let mut maxLen := 0
  let mut sym := 0
  let mut count := 0
  for i in [:lens.size] do
    if lens[i]! != 0 then
      maxLen := max maxLen lens[i]!
      count := count+1
      sym := i
  if count == 1 then return ⟨0,#[sym*16]⟩
  let words := codes lens
  let mut a := Array.replicate (1 <<< maxLen) 0
  let mut n := 0
  for i in [:lens.size] do
    let k := lens[i]!
    if k > 0 then
      n := n + (1 <<< (maxLen-k))
      if n > a.size then throw "invalid VP8L Huffman tree"
      for j in [:1 <<< (maxLen-k)] do
        a := a.set! (words[i]!+(j <<< k)) (16*i+k)
  if n != a.size then throw "incomplete VP8L code"
  return ⟨maxLen,a⟩

private def table (size : Nat) : Read Table := do
  if (← bits 1) == 1 then
    let n ← bits 1
    let x ← bits (if (← bits 1) == 1 then 8 else 1)
    if x >= size then throw "invalid VP8L symbol"
    if n == 0 then return ⟨0,#[16*x]⟩
    let y ← bits 8
    if y >= size || y == x then throw "invalid VP8L pair"
    return ⟨1,#[16*min x y+1,16*max x y+1]⟩
  let mut cl := Array.replicate 19 0
  let n := 4+(← bits 4)
  for i in [:n] do cl := cl.set! order[i]! (← bits 3)
  let ct ← makeTable cl
  let mut cap := size
  if (← bits 1) == 1 then
    cap := (← bits (2+2*(← bits 3))) + 2
    if cap > size then throw "invalid VP8L alphabet"
  let mut lens := Array.replicate size 0
  let mut i := 0
  let mut prev := 8
  for _ in [:cap] do
    if i == size then break
    let l ← ct.readSym
    if l < 16 then
      if l != 0 then prev := l
      lens := lens.set! i l
      i := i+1
    else
      let run := (if l == 18 then 11 else 3) + (← bits (if l == 16 then 2 else if l == 17 then 3 else 7))
      if i+run > size then throw "bad VP8L repeat"
      if l == 16 then
        for j in [i:i+run] do lens := lens.set! j prev
      i := i+run
  makeTable lens

private def expand (x : Nat) : Read Nat := do
  if x < 4 then return x+1
  let k := x/2-1
  return 1+((2+x%2) <<< k)+(← bits k)

private def plane : Ns := #[
  0x18,0x07,0x17,0x19,0x28,0x06,0x27,0x29,0x16,0x1a,
  0x26,0x2a,0x38,0x05,0x37,0x39,0x15,0x1b,0x36,0x3a,
  0x25,0x2b,0x48,0x04,0x47,0x49,0x14,0x1c,0x35,0x3b,
  0x46,0x4a,0x24,0x2c,0x58,0x03,0x57,0x59,0x13,0x1d,
  0x45,0x4b,0x34,0x3c,0x56,0x5a,0x23,0x2d,0x55,0x5b,
  0x33,0x3d,0x44,0x4c,0x68,0x02,0x67,0x69,0x12,0x1e,
  0x66,0x6a,0x22,0x2e,0x54,0x5c,0x43,0x4d,0x65,0x6b,
  0x32,0x3e,0x78,0x01,0x77,0x79,0x11,0x1f,0x64,0x6c,
  0x42,0x4e,0x76,0x7a,0x21,0x2f,0x53,0x5d,0x75,0x7b,
  0x31,0x3f,0x63,0x6d,0x52,0x5e,0x00,0x74,0x7c,0x41,
  0x4f,0x10,0x20,0x62,0x6e,0x30,0x73,0x7d,0x51,0x5f,
  0x40,0x72,0x7e,0x61,0x6f,0x50,0x71,0x7f,0x60,0x70]

private def distance (width d : Nat) :=
  if d > 120 then d-120 else
    let t := plane[d-1]!
    max 1 (t/16*width + 8 - t%16)

private def tiles (w k : Nat) := (w+(1 <<< k)-1) >>> k
private def tile (w k i : Nat) := ((i/w) >>> k)*tiles w k + ((i%w) >>> k)

private def readPixels (w h : Nat) (sub : Option (Nat → Nat → Read Ns)) : Read Ns := do
  let mut k := 0
  let mut cache : Ns := #[]
  if (← bits 1) == 1 then
    k ← bits 4
    if k == 0 || k > 11 then throw "invalid color cache"
    cache := Array.replicate (1 <<< k) 0
  let mut grid : Ns := #[]
  let mut scale := 0
  let mut groups := 1
  if let some f := sub then
    if (← bits 1) == 1 then
      scale := 2+(← bits 3)
      grid ← f (tiles w scale) (tiles h scale)
      for p in grid do groups := max groups ((p >>> 8)%65536+1)
  if groups > 512 then throw "too many WebP code groups"
  let mut ts : Array (Array Table) := #[]
  for _ in [:groups] do
    ts := ts.push #[← table (280+cache.size), ← table 256, ← table 256, ← table 256, ← table 40]
  let mut out : Ns := #[]
  for _ in [:w*h] do
    let i := out.size
    if i == w*h then break
    let group := if grid.isEmpty then 0 else (grid[tile w scale i]! >>> 8)%65536
    let t := ts[group]!
    let g ← t[0]!.readSym
    if g < 256 then
      out := out.push (packed (← t[1]!.readSym) g (← t[2]!.readSym) (← t[3]!.readSym))
    else if g < 280 then
      let n ← expand (g-256)
      let d := distance w (← expand (← t[4]!.readSym))
      if d > i || n+i > w*h then throw "invalid VP8L reference"
      for _ in [:n] do out := out.push out[out.size-d]!
    else
      out := out.push cache[g-280]!
    if k != 0 then
      for j in [i:out.size] do
        let slot := ((out[j]! * 0x1e35a7bd) % 4294967296) >>> (32-k)
        cache := cache.set! slot out[j]!
  return out

private def avg := combine (fun a b => (a+b)/2)

private def diff (x y : Nat) := (x-y)+(y-x)

private def predict (mode w i : Nat) (ps : Ns) : Nat := Id.run do
  if i == 0 then return 0xff000000
  let l := ps[i-1]!
  if i < w then return l
  let t := ps[i-w]!
  if i%w == 0 then return t
  let tl := ps[i-w-1]!
  let tr := ps[i-w+1]!
  match mode with
  | 0 => return 0xff000000
  | 1 => return l
  | 2 => return t
  | 3 => return tr
  | 4 => return tl
  | 5 => return avg (avg l tr) t
  | 6 => return avg l tl
  | 7 => return avg l t
  | 8 => return avg tl t
  | 9 => return avg t tr
  | 10 => return avg (avg l tl) (avg t tr)
  | 11 =>
    let mut dl := 0
    let mut dt := 0
    for j in [:4] do
      dl := dl + diff (component t j) (component tl j)
      dt := dt + diff (component l j) (component tl j)
    return if dl < dt then l else t
  | 12 =>
    let mut p := 0
    for j in [:4] do
      let v := component l j + component t j - component tl j
      p := p + (min v 255 <<< (8*j))
    return p
  | _ => return combine (fun a b => min 255 (a+(a-b)/2-(b-a)/2)) (avg l t) tl

private def signed (x : Nat) : Int := if x < 128 then x else (x : Int)-256
private def delta (a b : Nat) := ((signed a * signed b / 32)%256).toNat

private structure Transform where
  kind : Nat
  width : Nat
  scale : Nat
  values : Ns

private def invert (tr : Transform) (h : Nat) (ps : Ns) : Ns := Id.run do
  let w := tr.width
  let k := tr.scale
  let mut out : Ns := #[]
  for i in [:w*h] do
    if tr.kind == 3 then
      let n := 8 >>> k
      let v := component ps[i/w*tiles w k + ((i%w) >>> k)]! 1
      let idx := (v >>> ((i%w % (1 <<< k))*n)) % (1 <<< n)
      out := out.push (tr.values[idx]?.getD 0)
    else
      let p := ps[i]!
      let g := component p 1
      if tr.kind == 2 then
        out := out.push (combine (· + ·) p (packed g 0 g 0))
      else
        let m := tr.values[tile w k i]!
        if tr.kind == 0 then
          out := out.push (combine (· + ·) p (predict (component m 1) w i out))
        else
          let r := (component p 2 + delta (component m 0) g)%256
          let b := component p 0 + delta (component m 1) g + delta (component m 2) r
          out := out.push (packed r g (b%256) (component p 3))
  return out

private def unpack (width h : Nat) (alpha : Bool) : Read Image := do
  let mut trans : List Transform := []
  let sub := fun x y => readPixels x y none
  let mut w := width
  for _ in [:5] do
    if (← bits 1) == 0 then break
    let kind ← bits 2
    if trans.any (·.kind == kind) then throw "duplicate VP8L transform"
    if kind == 3 then
      let n := (← bits 8)+1
      let k := if n <= 2 then 3 else if n <= 4 then 2 else if n <= 16 then 1 else 0
      let diffs ← sub n 1
      let mut v := 0
      let mut colors := #[]
      for p in diffs do
        v := combine (· + ·) v p
        colors := colors.push v
      trans := ⟨kind,w,k,colors⟩ :: trans
      w := tiles w k
    else if kind == 2 then
      trans := ⟨kind,w,0,#[]⟩ :: trans
    else
      let k := (← bits 3)+2
      trans := ⟨kind,w,k,← sub (tiles w k) (tiles h k)⟩ :: trans
  let mut ps ← readPixels w h (some sub)
  for tr in trans do ps := invert tr h ps
  let mut buf := ByteArray.empty
  let mut hasAlpha := alpha
  for p in ps do
    if component p 3 != 255 then hasAlpha := true
    for j in [2,1,0,3] do buf := buf.push (byte (component p j))
  return ⟨width,h,buf,if hasAlpha then "Rgba8" else "Rgb8"⟩

private structure BoolReader where
  data : ByteArray
  pos : Nat
  value : Nat
  span : Nat := 255

private abbrev BoolRead := StateT BoolReader (Except String)

private def readFlag (p : Nat := 128) : BoolRead Bool := do
  let r ← get
  let cut := 1 + (((r.span-1)*p) >>> 8)
  let bit := decide (r.value >= cut)
  let s := if bit then r.span-cut else cut
  let k := 7-s.log2
  if r.pos+k > 8*r.data.size then throw "truncated VP8 tokens"
  let mut v := if bit then r.value-cut else r.value
  for j in [r.pos:r.pos+k] do
    v := 2*v + (read8 r.data (j/8) >>> (7-j%8)) % 2
  set {r with pos := r.pos+k, value := v, span := s <<< k}
  return bit

private def readDc (p : Ns) (e1 e2 : Nat) : BoolRead Int := do
  if !(← readFlag p[0]!) then return 0
  if !(← readFlag p[1]!) then throw "unsupported VP8 AC"
  let mut x := 1
  if ← readFlag p[2]! then
    if !(← readFlag p[3]!) then
      if !(← readFlag p[4]!) then x := 2
      else x := 3+(← readFlag p[5]!).toNat
    else if !(← readFlag p[6]!) then
      if !(← readFlag p[7]!) then x := 5 + (← readFlag 159).toNat
      else x := 7 + 2*(← readFlag 165).toNat + (← readFlag 145).toNat
    else
      let high := (← readFlag p[8]!).toNat
      let cat := 2*high + (← readFlag p[9+high]!).toNat
      let mut v := 0
      for prob in magnitudeProbs cat do
        v := v*2 + (← readFlag prob).toNat
      x := v + 3 + (8 <<< cat)
  let neg ← readFlag
  if ← readFlag (if x == 1 then e1 else e2) then throw "unsupported VP8 AC"
  return if neg then -(Int.ofNat x) else x

private def readDCs (mask : Nat) : BoolRead (Array Int) := do
  let mut values := #[← readDc yProbs 184 81]
  for _ in [:16] do
    if ← readFlag 253 then throw "unsupported VP8 AC"
  for _ in [:2] do
    let mut a := #[]
    for i in [:4] do
      a := a.push (← readDc (uvProbs mask (uvContext a i)) 239 155)
    values := values ++ a
  return values

private def rgbByte (x : Int) := byte (min 255 ((x+8192)/16384).toNat)

-- Intra-16 key frame, DC prediction. Recover the quantized Y2 and UV
-- coefficients and invert the DC transforms in limited-range YUV space.
private def intra16 (src alpha : ByteArray) (atPos stop w h : Nat) : DecodeResult := do
  if w == 0 || h == 0 || w > 16 || h > 16 || stop < atPos+20 then throw "unsupported VP8"
  if read8 src atPos % 32 != 16 || u16le src (atPos+3) != 413 || read8 src (atPos+5) != 42 then
    throw "invalid VP8 key frame"
  let idx := read8 src (atPos+12) / 2
  let off := atPos+10+u16le src atPos/32
  if off >= stop || off < atPos+19 then throw "invalid partition"
  let h0 := atPos+14
  let mask := if read8 src h0 == 164 then 0
    else if read8 src (h0+3) != 186 then 1
    else if read8 src (h0+4) == 0 then 9
    else if read8 src (h0+6) == 0 then 73
    else if read8 src (h0+7) == 248 then 585 else 329
  let (c,_) ← (readDCs mask).run {
    data := src.extract off stop, pos := 8, value := read8 src off }
  let y := ((c[0]! * dcQ[idx]! * 2 + 3) / 8 + 4) / 8 + 112
  let d := min 132 dcQ[idx-2]!
  let mut pixels := ByteArray.empty
  for i in [:w*h] do
    let j := (i/w/8)*2 + i%w/8
    let u := (c[1+j]! * d + 4) / 8
    let v := (c[5+j]! * d + 4) / 8
    pixels := pixels.push (rgbByte (19077*y+26149*v))
    pixels := pixels.push (rgbByte (19077*y-6419*u-13320*v))
    pixels := pixels.push (rgbByte (19077*y+33050*u))
    pixels := pixels.push (alpha.data[i]?.getD 255)
  return ⟨w,h,pixels,if alpha.size == 0 then "Rgb8" else "Rgba8"⟩

def decode (src : ByteArray) : DecodeResult := do
  if u32le src 0 != 0x46464952 || u32le src 8 != 0x50424557 then throw "not a WebP"
  let stop := u32le src 4 + 8
  if stop > src.size then throw "truncated WebP"
  let mut i := 12
  let mut alpha := ByteArray.empty
  for _ in [:stop/8] do
    if i+8 > stop then break
    let size := u32le src (i+4)
    let last := i+8+size
    if last > stop then throw "truncated WebP chunk"
    if u32le src i == 0x48504c41 && read8 src (i+8) == 0 then
      alpha := src.extract (i+9) last
    if u32le src i == 0x20385056 then
      return ← intra16 src alpha (i+8) last (u16le src (i+14)) (u16le src (i+16))
    if u32le src i == 0x4c385056 then
      let hdr := u32le src (i+9)
      if size < 5 || read8 src (i+8) != 47 || hdr >>> 29 != 0 then throw "invalid VP8L header"
      let w := hdr%16384+1
      let h := (hdr >>> 14)%16384+1
      if w*h > 67108864 then throw "WebP too large"
      let (im,_) ← (unpack w h (hdr >>> 28 == 1)).run ⟨src.extract (i+13) last,0⟩
      return im
    i := last+size%2
  throw "unsupported WebP image"


end Caesium.Webp

