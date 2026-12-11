import Age.Types
namespace Age.SshAES
open Age.Types

-- FIPS 197. A state is in wire order: index 4*c+r is row r of column c.
private def xtime (a : UInt8) : UInt8 :=
  (a <<< 1) ^^^ (if a &&& 0x80 != 0 then 0x1b else 0)

private def mul (x y : UInt8) : UInt8 := Id.run do
  let mut a := x
  let mut b := y
  let mut result := 0
  for _ in [0:8] do
    if b &&& 1 != 0 then result := result ^^^ a
    a := xtime a
    b := b >>> 1
  return result

private def rot (a n : UInt8) : UInt8 := (a <<< n) ||| (a >>> (8-n))

-- Only public constants go through this calculation. Inversion is x^254
-- (which also maps 0 to 0), followed by the Rijndael affine transform.
private def sValue (x : UInt8) : UInt8 := Id.run do
  let mut power := x
  let mut inv := 1
  for _ in [0:7] do
    power := mul power power
    inv := mul inv power
  return inv ^^^ rot inv 1 ^^^ rot inv 2 ^^^ rot inv 3 ^^^ rot inv 4 ^^^ 0x63

private def sbox : Array UInt8 := Array.ofFn fun (i : Fin 256) => sValue i.val.toUInt8
private def invbox : Array UInt8 := Id.run do
  let mut t : Array UInt8 := Array.replicate 256 0
  for i in [0:256] do
    t := t.setIfInBounds (sbox.getD i 0).toNat i.toUInt8
  return t

private structure Expanded where
  rounds : Nat
  keys : Array UInt8

private def expandKey (key : Data) : Except String Expanded := do
  let len := key.length
  if len != 16 && len != 24 && len != 32 then throw "invalid AES key length"
  let nk := len/4
  let nr := nk+6
  let mut w := key.toArray
  let mut rc : UInt8 := 1
  for i in [nk:4*(nr+1)] do
    let turn := i%nk == 0
    for j in [0:4] do
      let src := if turn then (j+1)%4 else j
      let b := w.getD (4*(i-1)+src) 0
      let b := if turn || (nk == 8 && i%nk == 4) then sbox.getD b.toNat 0 else b
      let b := if turn && j == 0 then b ^^^ rc else b
      w := w.push (w.getD (4*(i-nk)+j) 0 ^^^ b)
    if turn then rc := xtime rc
  return ⟨nr, w⟩

private def addKey (k : Expanded) (round : Nat) (s : Array UInt8) : Array UInt8 :=
  Array.ofFn fun (i : Fin 16) => s.getD i.val 0 ^^^ k.keys.getD (16*round+i.val) 0

private def subRows (inverse : Bool) (s : Array UInt8) : Array UInt8 :=
  let table := if inverse then invbox else sbox
  Array.ofFn fun (i : Fin 16) =>
    let r := i.val%4
    let c := i.val/4
    let srcCol := (if inverse then c+4-r else c+r)%4
    table.getD (s.getD (4*srcCol+r) 0).toNat 0

private def mix (inverse : Bool) (s : Array UInt8) : Array UInt8 := Id.run do
  let mut out := #[]
  for i in [0:4] do
    let a := s.getD (4*i) 0
    let b := s.getD (4*i+1) 0
    let c := s.getD (4*i+2) 0
    let d := s.getD (4*i+3) 0
    -- Multiplying by the square of the forward matrix first gives the
    -- inverse after the forward mix (the matrix has order four).
    let u := if inverse then xtime (xtime (a ^^^ c)) else 0
    let v := if inverse then xtime (xtime (b ^^^ d)) else 0
    let a := a ^^^ u
    let b := b ^^^ v
    let c := c ^^^ u
    let d := d ^^^ v
    let all := a ^^^ b ^^^ c ^^^ d
    out := out.push (a ^^^ all ^^^ xtime (a ^^^ b))
    out := out.push (b ^^^ all ^^^ xtime (b ^^^ c))
    out := out.push (c ^^^ all ^^^ xtime (c ^^^ d))
    out := out.push (d ^^^ all ^^^ xtime (d ^^^ a))
  return out

private def encryptBlock (k : Expanded) (block : Data) : Data := Id.run do
  let mut s := addKey k 0 block.toArray
  for r in [1:k.rounds] do
    s := addKey k r (mix false (subRows false s))
  return (addKey k k.rounds (subRows false s)).toList

private def decryptBlock (k : Expanded) (block : Data) : Data := Id.run do
  let mut s := addKey k k.rounds block.toArray
  for i in [1:k.rounds] do
    s := mix true (addKey k (k.rounds-i) (subRows true s))
  return (addKey k 0 (subRows true s)).toList

-- SP 800-38A CTR, full-width big-endian counter; also accepts a short
-- final block. toBE 16 keeps exactly the low 128 counter bits.
def ctr (key iv input : Data) : Except String Data := do
  if iv.length != 16 then throw "invalid AES IV length"
  let k ← expandKey key
  let mut counter := natBE iv
  let mut rest := input
  let mut rev := []
  for _ in [0:(input.length+15)/16] do
    let stream := encryptBlock k (toBE 16 counter)
    let chunk := List.zipWith (· ^^^ ·) (rest.take 16) stream
    rev := chunk.reverseAux rev
    counter := counter+1
    rest := rest.drop 16
  return rev.reverse

-- SP 800-38A CBC. No automatic unpadding: the caller knows the padding
-- convention of its container (OpenSSH padding is *not* PKCS#7).
def cbcDecrypt (key iv input : Data) : Except String Data := do
  if iv.length != 16 then throw "invalid AES IV length"
  let len := input.length
  if len%16 != 0 then throw "invalid AES-CBC ciphertext length"
  let k ← expandKey key
  let mut chain := iv
  let mut rest := input
  let mut rev := []
  for _ in [0:len/16] do
    let c := rest.take 16
    let chunk := List.zipWith (· ^^^ ·) (decryptBlock k c) chain
    rev := chunk.reverseAux rev
    chain := c
    rest := rest.drop 16
  return rev.reverse

end Age.SshAES
