import Age.Types
namespace Age.SshLegacyDES
open Age.Types

-- DES and EDE3 decryption for traditional encrypted PEM only.
-- Table positions in SP 800-67 rev. 2 are one-based from the MSB.
private def ip : Array Nat := #[
  58,50,42,34,26,18,10,2,60,52,44,36,28,20,12,4,
  62,54,46,38,30,22,14,6,64,56,48,40,32,24,16,8,
  57,49,41,33,25,17,9,1,59,51,43,35,27,19,11,3,
  61,53,45,37,29,21,13,5,63,55,47,39,31,23,15,7]
private def fp : Array Nat := #[
  40,8,48,16,56,24,64,32,39,7,47,15,55,23,63,31,
  38,6,46,14,54,22,62,30,37,5,45,13,53,21,61,29,
  36,4,44,12,52,20,60,28,35,3,43,11,51,19,59,27,
  34,2,42,10,50,18,58,26,33,1,41,9,49,17,57,25]
private def expandR : Array Nat := #[
  32,1,2,3,4,5,4,5,6,7,8,9,
  8,9,10,11,12,13,12,13,14,15,16,17,
  16,17,18,19,20,21,20,21,22,23,24,25,
  24,25,26,27,28,29,28,29,30,31,32,1]
private def permP : Array Nat := #[
  16,7,20,21,29,12,28,17,1,15,23,26,5,18,31,10,
  2,8,24,14,32,27,3,9,19,13,30,6,22,11,4,25]
private def pc1 : Array Nat := #[
  57,49,41,33,25,17,9,1,58,50,42,34,26,18,
  10,2,59,51,43,35,27,19,11,3,60,52,44,36,
  63,55,47,39,31,23,15,7,62,54,46,38,30,22,
  14,6,61,53,45,37,29,21,13,5,28,20,12,4]
private def pc2 : Array Nat := #[
  14,17,11,24,1,5,3,28,15,6,21,10,23,19,12,4,26,8,16,7,27,20,13,2,
  41,52,31,37,47,55,30,40,51,45,33,48,44,49,39,56,34,53,46,42,50,36,29,32]
-- Each row is 16 nibbles; four rows per S-box.
private def rows : Array UInt64 := #[
  0xe4d12fb83a6c5907,0x0f74e2d1a6cb9538,0x41e8d62bfc973a50,0xfc8249175b3ea06d,
  0xf18e6b34972dc05a,0x3d47f28ec01a69b5,0x0e7ba4d158c6932f,0xd8a13f42b67c05e9,
  0xa09e63f51dc7b428,0xd709346a285ecbf1,0xd6498f30b12c5ae7,0x1ad069874fe3b52c,
  0x7de3069a1285bc4f,0xd8b56f03472c1ae9,0xa690cb7df13e5284,0x3f06a1d8945bc72e,
  0x2c417ab6853fd0e9,0xeb2c47d150fa3986,0x421bad78f9c5630e,0xb8c71e2d6f09a453,
  0xc1af92680d34e75b,0xaf427c9561de0b38,0x9ef528c3704a1db6,0x432c95fabe17608d,
  0x4b2ef08d3c975a61,0xd0b7491ae35c2f86,0x14bdc37eaf680592,0x6bd814a7950fe23c,
  0xd2846fb1a93e50c7,0x1fd8a374c56b0e92,0x7b419ce206adf358,0x21e74a8dfc90356b]

private def perm (w : Nat) (x : UInt64) (table : Array Nat) : UInt64 :=
  table.foldl (fun z p => (z <<< 1) ||| ((x >>> (w-p).toUInt64) &&& 1)) 0

private def rot28 (v s : UInt64) :=
  ((v <<< s) ||| (v >>> (28-s))) &&& 0xfffffff

private def schedule (key : Data) : Array UInt64 := Id.run do
  let v := perm 64 (natBE key).toUInt64 pc1
  let mut c := v >>> 28
  let mut d := v &&& 0xfffffff
  let mut keys := #[]
  for i in [0:16] do
    let s := if i == 0 || i == 1 || i == 8 || i == 15 then 1 else 2
    c := rot28 c s
    d := rot28 d s
    keys := keys.push (perm 56 ((c <<< 28) ||| d) pc2)
  return keys

private def roundF (r key : UInt64) : UInt64 := Id.run do
  let in48 := perm 32 r expandR ^^^ key
  let mut z : UInt64 := 0
  for i in [0:8] do
    let b := (in48 >>> (42-6*i).toUInt64) &&& 63
    let row := ((b >>> 4) &&& 2) ||| (b &&& 1)
    let col := (b >>> 1) &&& 15
    let cell := (rows.getD (4*i+row.toNat) 0 >>> (4*(15-col))) &&& 15
    z := (z <<< 4) ||| cell
  return perm 32 z permP

private def transform (keys : Array UInt64) (b : UInt64) : UInt64 := Id.run do
  let start := perm 64 b ip
  let mut l := start >>> 32
  let mut r := start &&& 0xffffffff
  for k in keys do
    let next := l ^^^ roundF r k
    l := r
    r := next
  return perm 64 ((r <<< 32) ||| l) fp

def cbcDecrypt (key iv input : Data) : Except String Data := do
  let len := key.length
  if (len != 8 && len != 24) || iv.length != 8 || input.length%8 != 0 then
    throw "invalid legacy DES parameters"
  let k1 := (schedule (key.take 8)).reverse
  let k2 := schedule ((key.drop 8).take 8)
  let k3 := (schedule (key.drop 16)).reverse
  let mut prev := (natBE iv).toUInt64
  let mut rest := input
  let mut rev := []
  for _ in [0:input.length/8] do
    let c := (natBE (rest.take 8)).toUInt64
    let x := if len == 8 then c else transform k2 (transform k3 c)
    let m := transform k1 x ^^^ prev
    rev := (toBE 8 m.toNat).reverseAux rev
    prev := c
    rest := rest.drop 8
  return rev.reverse

end Age.SshLegacyDES
