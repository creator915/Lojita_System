import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Aes
import Seven.SevenKdf
import Seven.HashCore
namespace Seven.Crypt
open LojitaCtx.Posix Seven.Types

structure SevenParams where
  cycles : Nat
  salt : Bytes
  iv : Bytes

-- Method 06 F1 07 01. An omitted or short IV is extended with zeros on the
-- right. The high two bits of the first byte each add one to a length.
def parseSevenProps (props : Bytes) : Except String SevenParams := do
  let first :: rest := props | throw "Missing 7zAES properties"
  let p := (first &&& 63).toNat
  if p > 24 && p != 63 then throw "Unsupported 7zAES cycle count"
  if first &&& 0xc0 == 0 then
    if !rest.isEmpty then throw "Invalid 7zAES properties"
    return ⟨p, [], List.replicate 16 0⟩
  let sizes :: tail := rest | throw "Truncated 7zAES properties"
  let ns := (first >>> 7).toNat + (sizes >>> 4).toNat
  let ni := ((first >>> 6) &&& 1).toNat + (sizes &&& 15).toNat
  if tail.length != ns+ni then throw "Invalid 7zAES salt/IV length"
  return ⟨p, tail.take ns, tail.drop ns ++ List.replicate (16-ni) 0⟩

-- A new encryption requires 32 fresh entropy bytes, split into salt and IV.
def sevenEncrypt (password : String) (random plain : Bytes) : Except String (Bytes × Bytes) := do
  let entropy := random.take 32
  if entropy.length != 32 then throw "7zAES needs 32 bytes of fresh entropy"
  let salt := entropy.take 16
  let iv := entropy.drop 16
  let key ← SevenKdf.derive 19 salt password
  let rk ← Aes.expand key
  let c ← Aes.cbcEncrypt rk iv plain
  return ([0xd3,0xff] ++ entropy, c)

-- 7zAES has no authentication tag. Validate the archive's CRC(s) after
-- running the remaining coders; successful CBC decoding is not a MAC.
def sevenDecrypt (password : String) (props ciphertext : Bytes) (unpackSize : Nat) : Except String Bytes := do
  let cfg ← parseSevenProps props
  if ciphertext.length != (unpackSize+15)/16*16 then throw "Invalid 7zAES stream length"
  let key ← SevenKdf.derive cfg.cycles cfg.salt password
  let rk ← Aes.expand key
  Aes.cbcDecrypt rk cfg.iv ciphertext unpackSize

-- Traditional PKWARE encryption, for interoperability with legacy entries.
structure ZipKeys where
  c0 : UInt32 := 0x12345678
  c1 : UInt32 := 0x23456789
  c2 : UInt32 := 0x34567890

@[inline] def crcStep (c : UInt32) (x : UInt8) : UInt32 :=
  (c >>> 8) ^^^ HashCore.crc32Table[(c.toUInt8 ^^^ x).toNat]!

def ZipKeys.feed (k : ZipKeys) (plain : UInt8) : ZipKeys :=
  let a := crcStep k.c0 plain
  let b := (k.c1 + a.toUInt8.toUInt32) * 134775813 + 1
  ⟨a,b,crcStep k.c2 ((b >>> 24).toUInt8)⟩

def ZipKeys.mask (k : ZipKeys) : UInt8 :=
  let v := k.c2 ||| 2
  ((v * (v ^^^ 1)) >>> 8).toUInt8

def zipKeys (password : Bytes) : ZipKeys := password.foldl ZipKeys.feed {}

def zipTransform (decode : Bool) (k : ZipKeys) (src : Bytes) : ZipKeys × Bytes := Id.run do
  let mut state := k
  let mut rev := []
  for x in src do
    let y := x ^^^ state.mask
    state := state.feed (if decode then y else x)
    rev := y :: rev
  return (state, rev.reverse)

def zipEncrypt? (password : String) (random data : Bytes) (check : UInt8) : Except String Bytes := do
  let entropy := random.take 11
  if entropy.length != 11 then throw "ZipCrypto needs 11 bytes of fresh entropy"
  return (zipTransform false (zipKeys (b password)) (entropy ++ check :: data)).2

-- [] signals insufficient entropy and is never a valid encrypted ZIP stream.
def zipEncrypt (password : String) (random data : Bytes) (check : UInt8) : Bytes :=
  match zipEncrypt? password random data check with
  | .ok result => result
  | .error _ => []

-- 'check' is supplied by the ZIP container layer (high CRC byte, or the
-- appropriate timestamp byte for data-descriptor entries). Check CRC after
-- decompression as the single header byte is not proof of integrity.
def zipDecrypt (password : String) (encrypted : Bytes) (check : UInt8) : Except String Bytes := do
  let header := encrypted.take 12
  if header.length != 12 then throw "Truncated ZipCrypto header"
  let (next, decoded) := zipTransform true (zipKeys (b password)) header
  if decoded.getLast? != some check then throw "Wrong password"
  return (zipTransform true next (encrypted.drop 12)).2

-- WinZip AE-1/AE-2 payload layer (the container owns the extra field and CRC).
structure HmacPads where
  inner : Bytes
  outer : Bytes

def hmacPads (key : Bytes) : HmacPads :=
  let k := if key.length > 64 then HashCore.sha1 key.toArray else key
  let padded := k ++ List.replicate (64-k.length) 0
  ⟨padded.map (· ^^^ 0x36), padded.map (· ^^^ 0x5c)⟩

def HmacPads.sign (p : HmacPads) (src : Bytes) : Bytes :=
  let h := HashCore.sha1 ((p.inner ++ src).toArray)
  HashCore.sha1 ((p.outer ++ h).toArray)

def winKeyLen (strength : Nat) : Except String Nat :=
  match strength with
  | 1 => .ok 16
  | 2 => .ok 24
  | 3 => .ok 32
  | _ => .error "Invalid WinZip AES strength"

structure WinKeys where
  aes : Aes.Schedule
  auth : HmacPads
  verifier : Bytes

-- PBKDF2-HMAC-SHA1: 1000 applications of the PRF per output block.
def winKeys (password : String) (salt : Bytes) (keyLen : Nat) : Except String WinKeys := do
  let pads := hmacPads (b password)
  let needed := 2*keyLen+2
  let mut material := []
  for block in [:(needed+19)/20] do
    let mut u := pads.sign (salt ++ HashCore.bytes32BE (block+1).toUInt32)
    let mut acc := u
    for _ in [:999] do
      u := pads.sign u
      acc := List.zipWith (· ^^^ ·) acc u
    material := material ++ acc
  let aes ← Aes.expand (material.take keyLen)
  let auth := hmacPads ((material.drop keyLen).take keyLen)
  return ⟨aes, auth, (material.drop (2*keyLen)).take 2⟩

def winCtr (aes : Aes.Schedule) (src : Bytes) : Bytes := Id.run do
  let a := src.toArray
  let mut out := Array.emptyWithCapacity a.size
  for i in [:(a.size+15)/16] do
    let stream := Aes.encryptBlock aes (le 16 (i+1)).toArray
    for j in [:min 16 (a.size-i*16)] do
      out := out.push (a[16*i+j]! ^^^ stream[j]!)
  return out.toList

-- Compare every byte for fixed-length fields; do not release any plaintext
-- until both the verifier and the truncated HMAC over ciphertext pass.
def sameField (a b : Bytes) : Bool :=
  a.length == b.length &&
    (List.zipWith (· ^^^ ·) a b).foldl (· ||| ·) (0 : UInt8) == 0

def winZipEncrypt (password : String) (random data : Bytes) (strength : Nat := 3) : Except String Bytes := do
  let n ← winKeyLen strength
  let salt := random.take (n/2)
  if salt.length != n/2 then throw "Insufficient WinZip AES salt entropy"
  let k ← winKeys password salt n
  let ct := winCtr k.aes data
  return salt ++ k.verifier ++ ct ++ (k.auth.sign ct).take 10

def winZipDecrypt (password : String) (encrypted : Bytes) (strength : Nat := 3) : Except String Bytes := do
  let n ← winKeyLen strength
  let len := encrypted.length
  if len < n/2+12 then throw "Truncated WinZip AES payload"
  let k ← winKeys password (encrypted.take (n/2)) n
  let body := encrypted.drop (n/2)
  if !sameField k.verifier (body.take 2) then throw "Wrong password"
  let rest := body.drop 2
  let nc := len-(n/2+12)
  let ct := rest.take nc
  if !sameField ((k.auth.sign ct).take 10) (rest.drop nc) then throw "WinZip AES authentication failed"
  return winCtr k.aes ct

end Seven.Crypt
