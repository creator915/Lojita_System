import Std
import Bed.Inflate
namespace Bed.Bgz
open Bed.Inflate

def little (w n : Nat) : ByteArray := ⟨(Array.range w).map fun i => (n >>> (8*i)).toUInt8⟩
structure Writer where
  data : ByteArray := ByteArray.empty
  value : Nat := 0
  bits : Nat := 0
  deriving Inhabited
def Writer.put (w : Writer) (n val : Nat) : Writer := Id.run do
  let mut bits := w.bits+n
  let mut v := w.value + (val <<< w.bits)
  let mut data := w.data
  for _ in [:bits/8] do
    data := data.push v.toUInt8
    v := v/256
    bits := bits-8
  return ⟨data,v,bits⟩
def Writer.finish (w : Writer) : ByteArray := if w.bits == 0 then w.data else w.data.push w.value.toUInt8

def litCodes := codes fixedLitLens
def emitLit (w : Writer) (val : Nat) := w.put fixedLitLens[val]! litCodes[val]!
def emitPair (w : Writer) (len dist : Nat) : Writer := Id.run do
  let lc := (lenBase.toList.takeWhile (· <= len)).length - 1
  let w := (emitLit w (257+lc)).put (lenExt lc) (len-lenBase[lc]!)
  let dc := ((List.range 30).takeWhile fun i => distBase i <= dist).length-1
  return (w.put 5 (reverseBits dc 5)).put (distExt dc) (dist-distBase dc)

abbrev History := Std.HashMap Nat (List Nat)
def key (x : ByteArray) (i : Nat) := byte x i * 65536 + word x (i+1)
def remember (x : ByteArray) (i : Nat) (h : History) : History :=
  if i == 0 || i+2 >= x.size then h else
  let k := key x i
  h.insert k (i :: h.getD k [])
def best (x : ByteArray) (i : Nat) (h : History) (tries : Nat := 128) : Nat × Nat := Id.run do
  if i+2 >= x.size then return (0,0)
  let mut top := 2
  let mut bestDist := 0
  let maxL := min 258 (x.size-i)
  let mut tried := 0
  for j in h.getD (key x i) [] do
    if i-j > 32506 || tried >= tries then break
    tried := tried+1
    if byte x (j+top) != byte x (i+top) then continue
    let mut n := 3
    for k in [3:maxL] do
      if byte x (i+k) != byte x (j+k) then break
      n := k+1
    if n > top then
      top := n
      bestDist := i-j
      if n >= min 128 maxL then break
  if top == 3 && bestDist > 4096 then return (0,0)
  return (top,bestDist)

def deflateFixed (x : ByteArray) : ByteArray := Id.run do
  let mut w := (default : Writer).put 3 3
  let mut h : History := {}
  let mut i := 0
  for _ in [:x.size] do
    if i >= x.size then break
    let (n,d) := best x i h
    let nh := remember x i h
    let lazyLen := if n >= 3 && n < 16 then (best x (i+1) nh (if n >= 8 then 32 else 128)).1 else 0
    h := nh
    if n >= 3 && lazyLen <= n then
      w := emitPair w n d
      for j in [i+1:i+n] do h := remember x j h
      i := i+n
    else
      w := emitLit w (byte x i)
      i := i+1
  return (emitLit w 256).finish

def crcTable : Array UInt32 := (Array.range 256).map fun n => Id.run do
  let mut a : UInt32 := n.toUInt32
  for _ in [:8] do a := if a &&& 1 == 1 then (a >>> 1) ^^^ 0xedb88320 else a >>> 1
  return a
def crc (ba : ByteArray) : Nat := Id.run do
  let mut x : UInt32 := 0xffffffff
  for a in ba.data do x := crcTable[((x ^^^ a.toUInt32) &&& 255).toNat]! ^^^ (x >>> 8)
  return (x ^^^ 0xffffffff).toNat

def stored (ba : ByteArray) : ByteArray := (⟨#[1]⟩ : ByteArray) ++ little 2 ba.size ++ little 2 (65535-ba.size) ++ ba
def block (ba : ByteArray) : ByteArray :=
  let dat := deflateFixed ba
  let dat := if ba.size+5 <= dat.size then stored ba else dat
  let h : ByteArray := ⟨#[31,139,8,4,0,0,0,0,0,255,6,0,66,67,2,0]⟩
  h ++ little 2 (25+dat.size) ++ dat ++ little 4 (crc ba) ++ little 4 ba.size

def chunks (x : ByteArray) : ByteArray := Id.run do
  let mut dst := ByteArray.empty
  for i in [:(x.size+65279)/65280] do dst := dst ++ block (x.extract (i*65280) ((i+1)*65280))
  return dst
def eof := block ByteArray.empty

end Bed.Bgz
