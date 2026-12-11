import LojitaCtx.Posix.Types
namespace Seven.Aes
open LojitaCtx.Posix

-- GF(2^8) in the polynomial basis of FIPS 197.
@[inline] def twice (a : UInt8) : UInt8 :=
  (a <<< 1) ^^^ (if a &&& 0x80 == 0 then 0 else 0x1b)

def gfMul (a b : UInt8) : UInt8 := Id.run do
  let mut v := a
  let mut n := b
  let mut out : UInt8 := 0
  for _ in [:8] do
    if n &&& 1 != 0 then out := out ^^^ v
    v := twice v
    n := n >>> 1
  return out

def substitute (x : UInt8) : UInt8 := Id.run do
  let mut t := x
  let mut y : UInt8 := 1
  for _ in [:7] do
    t := gfMul t t
    y := gfMul y t
  let rot := fun (k : UInt8) => (y <<< k) ||| (y >>> (8-k))
  return y ^^^ rot 1 ^^^ rot 2 ^^^ rot 3 ^^^ rot 4 ^^^ 0x63

def box : Array UInt8 := (Array.range 256).map (fun n => substitute n.toUInt8)
def invBox : Array UInt8 := Id.run do
  let mut t := Array.replicate 256 (0 : UInt8)
  for i in [:256] do t := t.set! box[i]!.toNat i.toUInt8
  return t

structure Schedule where
  rounds : Nat
  bytes : Array UInt8

def expand (key : Bytes) : Except String Schedule := do
  let a := key.toArray
  if a.size != 16 && a.size != 24 && a.size != 32 then throw "Invalid AES key length"
  let nk := a.size/4
  let nr := nk+6
  let mut rk := a
  let mut rc : UInt8 := 1
  for i in [nk:4*(nr+1)] do
    let j := 4*(i-1)
    let mut u := rk[j]!
    let mut v := rk[j+1]!
    let mut w := rk[j+2]!
    let mut x := rk[j+3]!
    if i%nk == 0 then
      let first := u
      u := box[v.toNat]! ^^^ rc
      v := box[w.toNat]!
      w := box[x.toNat]!
      x := box[first.toNat]!
      rc := twice rc
    else if nk == 8 && i%nk == 4 then
      u := box[u.toNat]!
      v := box[v.toNat]!
      w := box[w.toNat]!
      x := box[x.toNat]!
    let p := 4*(i-nk)
    let k0 := rk[p]! ^^^ u
    let k1 := rk[p+1]! ^^^ v
    let k2 := rk[p+2]! ^^^ w
    let k3 := rk[p+3]! ^^^ x
    rk := (((rk.push k0).push k1).push k2).push k3
  return ⟨nr, rk⟩

def addKey (k : Schedule) (r : Nat) (s : Array UInt8) : Array UInt8 :=
  (Array.range 16).map fun i => s[i]! ^^^ k.bytes[16*r+i]!

def shiftSub (inv : Bool) (s : Array UInt8) : Array UInt8 :=
  let tbl := if inv then invBox else box
  (Array.range 16).map fun i =>
    let r := i%4
    let c := i/4
    let j := if inv then c+4-r else c+r
    tbl[s[4*(j%4)+r]!.toNat]!

def mix (inv : Bool) (s : Array UInt8) : Array UInt8 := Id.run do
  let mut out := Array.emptyWithCapacity 16
  for c in [:4] do
    let i := 4*c
    let mut a := s[i]!
    let mut b := s[i+1]!
    let mut d := s[i+2]!
    let mut e := s[i+3]!
    if inv then
      let u := twice (twice (a ^^^ d))
      let v := twice (twice (b ^^^ e))
      a := a ^^^ u
      b := b ^^^ v
      d := d ^^^ u
      e := e ^^^ v
    let t := a ^^^ b ^^^ d ^^^ e
    out := out.push (a ^^^ t ^^^ twice (a ^^^ b))
    out := out.push (b ^^^ t ^^^ twice (b ^^^ d))
    out := out.push (d ^^^ t ^^^ twice (d ^^^ e))
    out := out.push (e ^^^ t ^^^ twice (e ^^^ a))
  return out

def encryptBlock (k : Schedule) (block : Array UInt8) : Array UInt8 := Id.run do
  let mut s := addKey k 0 block
  for r in [1:k.rounds] do
    s := addKey k r (mix false (shiftSub false s))
  return addKey k k.rounds (shiftSub false s)

def decryptBlock (k : Schedule) (block : Array UInt8) : Array UInt8 := Id.run do
  let mut s := addKey k k.rounds block
  for r in [1:k.rounds] do
    s := mix true (addKey k (k.rounds-r) (shiftSub true s))
  return addKey k 0 (shiftSub true s)

-- 7z pads only an incomplete final block, with zero bytes, not PKCS#7.
def cbcEncrypt (k : Schedule) (iv plain : Bytes) : Except String Bytes := do
  if iv.length != 16 then throw "Invalid AES IV length"
  let mut prev := iv.toArray
  let a := plain.toArray
  let mut out := Array.emptyWithCapacity ((a.size+15)/16*16)
  for i in [:(a.size+15)/16] do
    let pt := (Array.range 16).map fun j => (a[16*i+j]?.getD 0) ^^^ prev[j]!
    prev := encryptBlock k pt
    for x in prev do out := out.push x
  return out.toList

def cbcDecrypt (k : Schedule) (iv cipher : Bytes) (n : Nat) : Except String Bytes := do
  if iv.length != 16 then throw "Invalid AES IV length"
  let a := cipher.toArray
  if a.size != (n+15)/16*16 then throw "Invalid CBC stream length"
  let mut prev := iv.toArray
  let mut out := Array.emptyWithCapacity n
  for i in [:a.size/16] do
    let blk := a.extract (16*i) (16*i+16)
    let pt := decryptBlock k blk
    for j in [:min 16 (n-16*i)] do out := out.push (pt[j]! ^^^ prev[j]!)
    prev := blk
  return out.toList

end Seven.Aes
