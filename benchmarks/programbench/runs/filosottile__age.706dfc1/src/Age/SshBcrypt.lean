import Age.Types
import Age.SshSha512
import Age.SshBlowfishPi
namespace Age.SshBcrypt
open Age.Types

-- The EksBlowfish state lives in one array. Expansion consumes the old
-- state so consecutive updates need not copy a 4 KiB table at every pair.
@[inline] private def feistel (t : @& Array UInt32) (x : UInt32) : UInt32 :=
  let a := (x >>> 24).toNat
  let b := ((x >>> 16).toUInt8).toNat
  let c := ((x >>> 8).toUInt8).toNat
  let d := x.toUInt8.toNat
  ((t.getD (18+a) 0 + t.getD (274+b) 0) ^^^ t.getD (530+c) 0) + t.getD (786+d) 0

-- Two Feistel rounds per pair: absorb P[0] before the loop; undo
-- the last swap and whiten with P[17] on the way out.
private def encipher (t : @& Array UInt32) (left right : UInt32) : UInt32 × UInt32 := Id.run do
  let mut l := left ^^^ t.getD 0 0
  let mut r := right
  for i in [0:8] do
    r := r ^^^ feistel t l ^^^ t.getD (2*i+1) 0
    l := l ^^^ feistel t r ^^^ t.getD (2*i+2) 0
  return (r ^^^ t.getD 17 0, l)

-- SHA-512 digests give 16 big-endian words. The empty data stream in
-- later expansions is all zero, not a restart from the initial pi state.
private def expand (initial : Array UInt32) (key : @& Array UInt32)
    (salt : Option (Array UInt32)) : Array UInt32 := Id.run do
  let mut t := initial
  for i in [0:18] do
    t := t.setIfInBounds i (t.getD i 0 ^^^ key.getD (i%16) 0)
  let mut l : UInt32 := 0
  let mut r : UInt32 := 0
  for i in [0:521] do
    let j := 2*i
    if let some s := salt then
      l := l ^^^ s.getD (j%16) 0
      r := r ^^^ s.getD ((j+1)%16) 0
    let (a, b) := encipher t l r
    t := (t.setIfInBounds j a).setIfInBounds (j+1) b
    l := a
    r := b
  return t

private def words (d : Data) : Array UInt32 := Id.run do
  let mut buf := d
  let mut ws := #[]
  for _ in [0:d.length/4] do
    ws := ws.push (natBE (buf.take 4)).toUInt32
    buf := buf.drop 4
  return ws

private def magic := words (bytes "OxychromaticBlowfishSwatDynamite")

private def bcryptHash (pass : Array UInt32) (saltDigest : Data) : Data := Id.run do
  let salt := words saltDigest
  let mut state := expand Age.SshBlowfishPi.initial pass (some salt)
  for _ in [0:64] do
    state := expand (expand state salt none) pass none
  let mut out := []
  for i in [0:4] do
    let mut l := magic.getD (2*i) 0
    let mut r := magic.getD (2*i+1) 0
    for _ in [0:64] do
      let pair := encipher state l r
      l := pair.1
      r := pair.2
    -- Unlike ordinary bcrypt, serialize each resulting uint32 low byte first.
    out := out ++ toLE 4 l.toNat ++ toLE 4 r.toNat
  return out

private def block (pass : Array UInt32) (salt : Data) (rounds count : Nat) : Data := Id.run do
  let mut u := bcryptHash pass (Age.SshSha512.sha512 (salt ++ toBE 4 count))
  let mut acc := u
  for _ in [1:rounds] do
    u := bcryptHash pass (Age.SshSha512.sha512 u)
    acc := List.zipWith (· ^^^ ·) acc u
  return acc

-- OpenBSD bcrypt_pbkdf, not modular-crypt bcrypt or PBKDF2-HMAC.
-- The caller chooses the work factor; file-supplied rounds are bounded
-- separately in the envelope parser before calling this function.
def bcryptPbkdf (password salt : Data) (rounds keyLen : Nat) : Except String Data := do
  if password.isEmpty || salt.isEmpty || rounds == 0 || rounds > 0xffffffff ||
      keyLen == 0 || keyLen > 1024 then
    throw "invalid bcrypt_pbkdf parameters"
  let stride := (keyLen + 31) / 32
  let pass := words (Age.SshSha512.sha512 password)
  let mut out : Array UInt8 := Array.replicate keyLen 0
  for i in [0:stride] do
    let u := block pass salt rounds (i+1)
    let mut j := i
    for b in u do
      if j >= keyLen then break
      out := out.setIfInBounds j b
      j := j + stride
  return out.toList

end Age.SshBcrypt
