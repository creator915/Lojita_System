import Ag.Compressed.Codes
namespace Ag.Compressed.Inflate
open Ag.Compressed.Codes

-- One budget for the whole result, not a fresh budget per block or member.
def maxOutput : Nat := 64 * 1024 * 1024

private def lengthOf (data : ByteArray) (s : Nat) : Reader Nat := do
  if 257 ≤ s && s ≤ 264 then return s - 254
  if s == 285 then return 258
  guard (265 ≤ s && s ≤ 284)
  let i := s - 265
  let e := 1 + i/4
  return 3 + ((4 + i%4) <<< e) + (← bits data e)

private def distanceOf (data : ByteArray) (s : Nat) : Reader Nat := do
  if s < 4 then return s+1
  guard (s < 30)
  let e := s/2 - 1
  return 1 + ((2 + s%2) <<< e) + (← bits data e)

-- Reading from the growing output, rather than a saved slice, implements
-- overlapping matches (including the common one-byte run).
private def copyMatch (dist : Nat) : Nat → ByteArray → ByteArray
  | 0, out => out
  | n+1, out => copyMatch dist n (out.push (byteAt out (out.size-dist)))

private def compressedBlock (data : ByteArray) (ll dd : Tree) (origin window limit : Nat) :
    Nat → Nat → ByteArray → Option (ByteArray × Nat)
  | 0, _, _ => none
  | fuel+1, pos, out => do
    let (s, pos) ← symbol data ll pos
    if s < 256 then
      guard (out.size < limit)
      compressedBlock data ll dd origin window limit fuel pos (out.push (UInt8.ofNat s))
    else if s == 256 then
      return (out, pos)
    else
      let (n, pos) ← lengthOf data s pos
      guard (out.size+n ≤ limit)
      let (ds, pos) ← symbol data dd pos
      let (dist, pos) ← distanceOf data ds pos
      guard (dist ≤ window && dist ≤ out.size-origin)
      compressedBlock data ll dd origin window limit fuel pos (copyMatch dist n out)

def little16 (data : ByteArray) (i : Nat) : Nat :=
  (byteAt data i).toNat ||| ((byteAt data (i+1)).toNat <<< 8)

private def storedBlock (data : ByteArray) (pos limit : Nat) (out : ByteArray) :
    Option (ByteArray × Nat) := do
  let i := (pos+7)/8
  guard (i+4 ≤ data.size)
  let n := little16 data i
  guard (n + little16 data (i+2) == 65535)
  let stop := i+4+n
  guard (stop ≤ data.size && out.size+n ≤ limit)
  return (data.copySlice (i+4) out out.size n false, stop*8)

private def blocks (data : ByteArray) (origin window limit : Nat) :
    Nat → Nat → ByteArray → Option (ByteArray × Nat)
  | 0, _, _ => none
  | fuel+1, pos, out => do
    let (hdr, pos) ← bits data 3 pos
    let ty := hdr >>> 1
    let (out, pos) ← match ty with
      | 0 => storedBlock data pos limit out
      | 1 => do
        let (ll, dd) ← fixed
        compressedBlock data ll dd origin window limit (data.size*8-pos+1) pos out
      | 2 => do
        let ((ll, dd), pos) ← dynamic data pos
        compressedBlock data ll dd origin window limit (data.size*8-pos+1) pos out
      | _ => none
    if hdr % 2 == 1 then return (out, (pos+7)/8)
    blocks data origin window limit fuel pos out

-- Decode exactly one stream, returning the first byte of its trailer. An
-- existing output is an append destination, never an LZ dictionary. History
-- spans blocks in this stream, but cannot reach past its member boundary.
def member (data : ByteArray) (start window budget : Nat) (out : ByteArray) :
    Option (ByteArray × Nat) := do
  let limit := min budget maxOutput
  guard (start ≤ data.size && window ≤ 32768 && out.size ≤ limit)
  blocks data out.size window limit ((data.size-start)*8+1) (start*8) out

-- Raw format, with no integrity checksum. Do not silently drop trailing bytes.
def raw (data : ByteArray) (budget : Nat := maxOutput) : Option ByteArray := do
  let (out, stop) ← member data 0 32768 budget ByteArray.empty
  guard (stop == data.size)
  return out

end Ag.Compressed.Inflate

