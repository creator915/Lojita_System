import Art.Base
namespace Art.Vp
open Art.Base

-- A single intra16 macroblock with constant Y, U and V. Positions count
-- bits, including the eight bits of arithmetic decoder lookahead.
private structure Reader where
  data : ByteArray
  stop : Nat
  pos : Nat
  v : Nat
  r : Nat := 255

private def initR (bs : ByteArray) (i j : Nat) : Reader :=
  ⟨bs, j*8, i*8+8, byte bs i, 255⟩

private abbrev M := StateT Reader (Except String)

private def advance (k : Nat) : M Unit := do
  let s ← get
  if s.pos+k > s.stop then throw "VP8: partition overrun"
  let mut v := s.v
  for i in [s.pos:s.pos+k] do
    v := v*2 + (byte s.data (i/8) >>> (7-i%8))%2
  set {s with v, pos := s.pos+k}

private def bit (p : Nat := 128) : M Bool := do
  let s ← get
  let cut := 1 + (s.r-1)*p/256
  let hi := s.v >= cut
  let mut r := if hi then s.r-cut else cut
  let mut k := 0
  for _ in [:7] do
    if r >= 128 then break
    r := r*2
    k := k+1
  set {s with r, v := if hi then s.v-cut else s.v}
  advance k
  return hi

private def uint (n : Nat) : M Nat := do
  let mut v := 0
  for _ in [:n] do
    v := v*2 + (if ← bit then 1 else 0)
  return v

private def delta (n : Nat) : M Int := do
  if !(← bit) then return 0
  let x := Int.ofNat (← uint n)
  return if ← bit then -x else x

private def clip (x : Int) := min 255 x.toNat

private def scaleDC (i : Int) : Int :=
  let table : Array Int := #[
    4,5,6,7,8,9,10,10,11,12,13,14,15,16,17,17,
    18,19,20,20,21,21,22,22,23,23,24,25,25,26,27,28,
    29,30,31,32,33,34,35,36,37,37,38,39,40,41,42,43,
    44,45,46,46,47,48,49,50,51,52,53,54,55,56,57,58,
    59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,
    75,76,76,77,78,79,80,81,82,83,84,85,86,87,88,89,
    91,93,95,96,98,100,101,102,104,106,108,110,112,114,116,118,
    122,124,126,128,130,132,134,136,138,140,143,145,148,151,154,157]
  table[min 127 i.toNat]?.getD 4

private structure Params where
  y : Int
  uv : Int
  changes : Nat

private def finish : M Unit := do
  let s ← get
  if s.v != 0 || s.pos + 8 > s.stop || s.stop - s.pos > 23 then throw "VP8: excess partition data"
  advance (s.stop - s.pos)
  if (← get).v != 0 then throw "VP8: nonzero arithmetic padding"

-- In the supported encoder profiles only the UV DC tree adapts. Match
-- aggregated arithmetic intervals for the runs of unchanged probabilities
-- and zero-valued updates, instead of storing the full 4*8*3*11 table.
private def updateAt (bits threshold : Nat) : M Bool := do
  advance bits
  let s ← get
  if s.v < threshold then return false
  if s.v != threshold then throw "VP8: unsupported coefficient probabilities"
  set {s with v := 0}
  return true

private def profile : M Nat := do
  if (← get).r != 128 then throw "VP8: unsupported header interval"
  let mut count := 0
  if ← updateAt 8 157 then
    count := 1
    if ← updateAt 10 186 then
      count := 2
      if ← updateAt 15 252 then
        count := 3
        if ← updateAt 16 253 then
          count := 4
          advance 15
        else if ← updateAt 0 252 then
          count := 5
          advance 15
  -- No skip coding; first luma and chroma predicted from DC. Only
  -- accept the low endpoint of the mode interval (zero flush).
  let s ← get
  let mut ok := false
  for k in [4:8] do
    set s
    if s.pos+k > s.stop then break
    advance k
    let t ← get
    if t.v >= 36 && t.v <= 72 && t.stop-t.pos <= 21 then
      if count == 0 && (k != 6 || t.v != 55) then continue
      if count == 3 && (k != 5 || t.v != 59) then continue
      set {t with v := 0}
      finish
      ok := true
      break
  if !ok then throw "VP8: unsupported intra mode"
  return count

private def header : M Params := do
  if ← bit then throw "VP8: reserved color space"
  let _ ← bit
  if ← bit then throw "VP8: segmentation not supported"
  let _ ← uint 10
  if ← bit then
    if ← bit then
      for _ in [:8] do
        let _ ← delta 6
  if (← uint 2) != 0 then throw "VP8: multiple token partitions"
  let q := Int.ofNat (← uint 7)
  let _ ← delta 4
  let y ← delta 4
  let _ ← delta 4
  let u ← delta 4
  let _ ← delta 4
  let _ ← bit
  return ⟨2 * scaleDC (q+y), min 132 (scaleDC (q+u)), ← profile⟩

private def extra (base : Nat) (ps : List Nat) : M Nat := do
  let mut n := 0
  for p in ps do
    n := 2*n + (if ← bit p then 1 else 0)
  return n+base

private def mag (ps : Array Nat) : M Nat := do
  let b := fun i => bit (ps[i]?.getD 128)
  if !(← b 1) then throw "VP8: nonconstant block"
  if !(← b 2) then return 1
  if !(← b 3) then
    if !(← b 4) then return 2
    return if ← b 5 then 4 else 3
  if !(← b 6) then
    if ← b 7 then return ← extra 7 [165,145]
    return ← extra 5 [159]
  if !(← b 8) then
    if ← b 9 then return ← extra 19 [176,155,140,135]
    return ← extra 11 [173,148,140]
  if ← b 10 then return ← extra 67 [254,254,243,230,196,177,153,140,133,130,129]
  extra 35 [180,157,141,134,130]

private def dc (ps : Array Nat) (one many : Nat) : M Int := do
  if !(← bit (ps[0]?.getD 128)) then return 0
  let v ← mag ps
  let neg ← bit
  if ← bit (if v == 1 then one else many) then throw "VP8: AC not supported"
  return if neg then -Int.ofNat v else Int.ofNat v

private def chroma (n : Nat) : M Int := do
  let a := #[if n >= 1 then 0 else 253,9,248,251,207,208,255,192,128,128,128]
  let b := #[175,13,224,if n >= 2 then 0 else 243,193,185,
    if n >= 3 then 0 else 249,198,if n == 4 then 0 else 255,
    if n == 5 then 0 else 255,128]
  let c := #[73,17,171,221,161,179,236,167,255,234,128]
  let x ← dc a 239 155
  for i in [:3] do
    let p := if x == 0 then a else if i == 2 then c else b
    if (← dc p 239 155) != x then throw "VP8: nonuniform chroma"
  return x

-- WebP keyframes are exposed through the same full-range YCbCr view
-- as the JPEG decoder before being resampled for display.
private def color (y cb cr : Nat) : Pixel :=
  let l : Int := 65793*(y : Int)
  let u := (cb : Int)-128
  let v := (cr : Int)-128
  rgb (clip ((l+91881*v)/65536)) (clip ((l-22554*u-46802*v)/65536))
    (clip ((l+116130*u)/65536))

private def tokens (p : Params) : M Pixel := do
  let y ← dc #[198,35,237,223,193,187,162,160,145,155,62] 184 81
  for _ in [:16] do
    if ← bit 253 then throw "VP8: nonconstant luma"
  let u ← chroma p.changes
  let v ← chroma p.changes
  finish
  let recon := fun x => clip (128 + (x+4)/8)
  return color (recon ((y*p.y+3)/8)) (recon (u*p.uv)) (recon (v*p.uv))

def decode (bs : ByteArray) : Except String Image := do
  if bs.size < 12 then throw "VP8: short keyframe"
  let tag := le16 bs 0 + 65536*byte bs 2
  if tag%2 != 0 || tag%32 < 16 || tag%32 >= 24 then throw "VP8: not a visible keyframe"
  if le16 bs 3 != 0x019d || byte bs 5 != 42 then throw "VP8: bad keyframe marker"
  let w := le16 bs 6 % 16384
  let h := le16 bs 8 % 16384
  if w == 0 || h == 0 then throw "VP8: invalid dimensions"
  if w > 16 || h > 16 then throw "VP8: multiple macroblocks not supported"
  let off := 10 + tag/32
  if off <= 10 || off >= bs.size then throw "VP8: invalid partition size"
  let (p, _) ← header.run (initR bs 10 off)
  let (px, _) ← (tokens p).run (initR bs off bs.size)
  return ⟨w,h,Array.replicate (w*h) px⟩

end Art.Vp
