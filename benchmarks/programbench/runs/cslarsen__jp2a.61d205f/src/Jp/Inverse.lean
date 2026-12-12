import Jp.Types
namespace Jp.Inverse
open Jp.Types

-- ISLOW for 8-bit samples: 13 fractional constant bits, 2 extra bits
-- retained between passes. Int division by a positive number rounds down,
-- so adding half the divisor implements DESCALE even for negative inputs.
def pass (column : Bool) (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Array Int :=
  if x1 == 0 && x2 == 0 && x3 == 0 && x4 == 0 &&
      x5 == 0 && x6 == 0 && x7 == 0 then
    Array.replicate 8 (if column then x0 * 4 else (x0 + 16) / 32)
  else
    -- Even frequencies.
    let r := (x2 + x6) * 4433
    let a := r - x6 * 15137
    let b := r + x2 * 6270
    let s := (x0 + x4) * 8192
    let d := (x0 - x4) * 8192
    let e0 := s + b
    let e1 := d + a
    let e2 := d - a
    let e3 := s - b
    -- Odd frequencies, sharing the rotation of the two pair sums.
    let u := x7 + x3
    let v := x5 + x1
    let z5 := (u + v) * 9633
    let z1 := (x7 + x1) * 7373
    let z2 := (x5 + x3) * 20995
    let z3 := z5 - u * 16069
    let z4 := z5 - v * 3196
    let o0 := x1 * 12299 - z1 + z4
    let o1 := x3 * 25172 - z2 + z3
    let o2 := x5 * 16819 - z2 + z4
    let o3 := x7 * 2446 - z1 + z3
    -- Shift 13 - 2 for columns, then 13 + 2 + 3 for rows.
    let round (x : Int) :=
      if column then (x + 1024) / 2048 else (x + 131072) / 262144
    #[round (e0 + o0), round (e1 + o1), round (e2 + o2), round (e3 + o3),
      round (e3 - o3), round (e2 - o2), round (e1 - o1), round (e0 - o0)]

def dequant (coeff : Array Int) (quant : Array Nat) (base k : Nat) : Int :=
  let c := coeff[base + k]?.getD 0
  if c == 0 then 0 else c * Int.ofNat (quant[k]?.getD 0)

def sample (x : Int) : UInt8 :=
  UInt8.ofNat (min 255 (x + 128).toNat)

-- Block raster in, sample raster out. The plane stride includes MCU padding.
def inverse (p : Plane) (quant : Array Nat) : ByteArray := Id.run do
  let count := p.coeff.size / 64
  if p.stride == 0 || count == 0 then return ByteArray.empty
  let width := p.stride * 8
  let rows := (count + p.stride - 1) / p.stride
  let mut out : ByteArray := ⟨Array.replicate (rows * 8 * width) 0⟩
  let mut work : Array Int := Array.replicate 64 0
  for block in [:count] do
    let base := block * 64
    -- Both inputs use natural order, with vertical frequencies 8 apart.
    for x in [:8] do
      let read := dequant p.coeff quant base
      let col := pass true (read x) (read (x+8)) (read (x+16)) (read (x+24))
        (read (x+32)) (read (x+40)) (read (x+48)) (read (x+56))
      for y in [:8] do
        work := work.set! (8*y + x) col[y]!
    let start := (block / p.stride) * 8 * width + (block % p.stride) * 8
    for y in [:8] do
      let i := 8*y
      let row := pass false work[i]! work[i+1]! work[i+2]! work[i+3]!
        work[i+4]! work[i+5]! work[i+6]! work[i+7]!
      let dst := start + y * width
      for x in [:8] do
        out := out.set! (dst + x) (sample row[x]!)
  return out

end Jp.Inverse
