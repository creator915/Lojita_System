import Ag.Compressed.Codes
import Ag.Compressed.Inflate
namespace Ag.Compressed
open Codes (byteAt)

private def u32le (data : ByteArray) (i : Nat) : Nat :=
  Inflate.little16 data i ||| (Inflate.little16 data (i+2) <<< 16)

private def u32be (data : ByteArray) (i : Nat) : Nat :=
  ((byteAt data i).toNat <<< 24) ||| ((byteAt data (i+1)).toNat <<< 16) |||
  ((byteAt data (i+2)).toNat <<< 8) ||| (byteAt data (i+3)).toNat

private def crcShift : Nat → UInt32 → UInt32
  | 0, c => c
  | k+1, c =>
    let mask : UInt32 := if (c &&& 1) == 0 then 0 else 0xedb88320
    crcShift k ((c >>> 1) ^^^ mask)

private def crcTable : Array UInt32 :=
  (Array.range 256).map (fun i => crcShift 8 (UInt32.ofNat i))

private def crc32 (data : ByteArray) (first stop : Nat) : Nat := Id.run do
  let mut c : UInt32 := 0xffffffff
  for i in [first:stop] do
    let j := (c.toUInt8 ^^^ byteAt data i).toNat
    c := (c >>> 8) ^^^ crcTable[j]!
  return (c ^^^ 0xffffffff).toNat

private def adler32 (data : ByteArray) : Nat := Id.run do
  let mut a := 1
  let mut b := 0
  for i in [:data.size] do
    a := a + (byteAt data i).toNat
    if a ≥ 65521 then a := a - 65521
    b := b + a
    if b ≥ 65521 then b := b - 65521
  return (b <<< 16) ||| a

-- Find the byte after the terminating NUL without allocating the string.
private def afterString (data : ByteArray) : Nat → Nat → Option Nat
  | 0, _ => none
  | k+1, i =>
    if byteAt data i == 0 then some (i+1) else afterString data k (i+1)

private def gzipHeader (data : ByteArray) (start : Nat) : Option Nat := do
  guard (start+10 ≤ data.size && byteAt data start == 0x1f &&
    byteAt data (start+1) == 0x8b && byteAt data (start+2) == 8)
  let flags := (byteAt data (start+3)).toNat
  guard (flags < 32)
  let mut p := start+10
  if (flags &&& 4) != 0 then
    guard (p+2 ≤ data.size)
    p := p+2 + Inflate.little16 data p
    guard (p ≤ data.size)
  if (flags &&& 8) != 0 then
    p ← afterString data (data.size-p) p
  if (flags &&& 16) != 0 then
    p ← afterString data (data.size-p) p
  if (flags &&& 2) != 0 then
    guard (p+2 ≤ data.size && Inflate.little16 data p == (crc32 data start p &&& 65535))
    p := p+2
  return p

private def gzipMembers (data : ByteArray) (budget : Nat) :
    Nat → Nat → ByteArray → Option ByteArray
  | 0, _, _ => none
  | fuel+1, start, out => do
    let pos ← gzipHeader data start
    let origin := out.size
    let (out, stop) ← Inflate.member data pos 32768 budget out
    guard (stop+8 ≤ data.size)
    guard (u32le data (stop+4) == ((out.size-origin) &&& 0xffffffff))
    guard (u32le data stop == crc32 out origin out.size)
    if stop+8 == data.size then return out
    gzipMembers data budget fuel (stop+8) out

private def zlib (data : ByteArray) (budget : Nat) : Option ByteArray := do
  guard (data.size ≥ 6)
  let cmf := (byteAt data 0).toNat
  let flg := (byteAt data 1).toNat
  guard ((cmf &&& 15) == 8 && (cmf >>> 4) ≤ 7)
  guard ((cmf*256+flg) % 31 == 0 && (flg &&& 32) == 0)
  let window := 1 <<< ((cmf >>> 4)+8)
  let (out, stop) ← Inflate.member data 2 window budget ByteArray.empty
  guard (stop+4 == data.size && u32be data stop == adler32 out)
  return out

-- This format has no magic or checksum; use only when the caller knows the
-- input is raw DEFLATE. The search path should not guess it for plain files.
def decompressRaw (data : ByteArray) : Option ByteArray := Inflate.raw data

private def framed (data : ByteArray) (limit : Nat) : Option ByteArray :=
  if byteAt data 0 == 0x1f && byteAt data 1 == 0x8b then
    gzipMembers data limit (data.size/18+1) 0 ByteArray.empty
  else zlib data limit

-- All writers already enforce the global budget before appending. This final
-- check also makes the caller's size guarantee independent of the codec.
def decompressWithLimit (data : ByteArray) (budget : Nat) : Option ByteArray := do
  let limit := min budget Inflate.maxOutput
  let out ← framed data limit
  if out.size ≤ limit then some out else none

def decompress (data : ByteArray) : Option ByteArray :=
  decompressWithLimit data Inflate.maxOutput

theorem size_le_limit {data out : ByteArray} {budget : Nat}
    (h : decompressWithLimit data budget = some out) :
    out.size ≤ min budget Inflate.maxOutput := by
  change ((framed data (min budget Inflate.maxOutput)).bind (fun buf =>
    if buf.size ≤ min budget Inflate.maxOutput then some buf else none)) = some out at h
  cases e : framed data (min budget Inflate.maxOutput) with
  | none => rw [e] at h; cases h
  | some buf =>
    rw [e] at h
    change (if buf.size ≤ min budget Inflate.maxOutput then some buf else none) = some out at h
    split at h
    · cases h
      assumption
    · cases h

end Ag.Compressed

