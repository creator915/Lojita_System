import CapsLog.Aes
import CapsLog.Sha512
namespace CapsLog.Crypto

/- V1 on disk (octets, one complete envelope per file or framed record):
     magic[8] = 89 43 41 50 53 4c 4f 47; version[1]=1; suite[1]=1;
     iterations[4] BE; salt[16]; initial AES counter[16]; ciphertext[*]; tag[32].
   No length or text encoding of ciphertext. Integers and the CTR increment
   use big endian. Body = all octets from magic through the last ciphertext
   byte inclusive (the header alone for an empty payload).
   D = PBKDF2-HMAC-SHA512(UTF8(pw), fixedPrefix || salt || BE32(pwByteLen),
                           220000, 64). fixedPrefix = first 14 envelope bytes.
   Length in the KDF salt distinguishes e.g. a password from that password
   plus a trailing NUL (HMAC alone zero-pads short keys). No normalization.
   C = AES-256-CTR(D[0:32], counter, plaintext).
   tag = first 32 bytes of HMAC-SHA512(D[32:64], body).
   This is a new format, not a reader for any undocumented legacy format. -/

def randomBytes : Nat := 32
def iterations : Nat := 220000
def maxPlainBytes : Nat := 8 * 1024 * 1024
def maxPasswordBytes : Nat := 1024 * 1024

private def magic : List UInt8 := [0x89, 0x43, 0x41, 0x50, 0x53, 0x4c, 0x4f, 0x47]

private def be32 (n : Nat) : List UInt8 :=
  let w := n.toUInt32
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

private def fixedPrefix : List UInt8 := magic ++ [1, 1] ++ be32 iterations
private def headerBytes : Nat := fixedPrefix.length + randomBytes
private def tagBytes : Nat := 32
def overhead : Nat := headerBytes + tagBytes

/-- A format discriminator only. Even unknown versions and truncated or
    forged records with the full magic are classified as encrypted. Call
    decrypt to validate; do not retry a failed decrypt as cleartext. When
    encryption is required call decrypt regardless of this discriminator. -/
def isEncrypted (data : List UInt8) : Bool := magic.isPrefixOf data

private def derive (pw : String) (salt : List UInt8) : Except String (List UInt8 × List UInt8) := do
  let n := pw.utf8ByteSize
  if n == 0 then throw "empty password"
  if n > maxPasswordBytes then throw "password too long"
  let some d := Sha512.pbkdf2 pw.toUTF8.data.toList (fixedPrefix ++ salt ++ be32 n) iterations
    | throw "invalid KDF parameters"
  return (d.take 32, d.drop 32)

private def tag (mk body : List UInt8) : List UInt8 := (Sha512.hmac mk body).take tagBytes

/- Accumulate all equal-length differences; no data-dependent early exit.
   This is not a constant-time or memory-erasure guarantee of the runtime. -/
private def sameTag : UInt8 → List UInt8 → List UInt8 → Bool
  | diff, x :: xs, y :: ys => sameTag (diff ||| (x ^^^ y)) xs ys
  | diff, [], [] => diff == 0
  | _, _, _ => false

/-- Supply exactly 32 NEW unpredictable bytes per call (salt, initial counter).
    A pure function cannot check freshness. Never retry with consumed entropy. -/
def encrypt (pw : String) (random : List UInt8) (plain : List UInt8) : Except String (List UInt8) := do
  if random.length != randomBytes then throw "need 32 fresh random bytes"
  if plain.length > maxPlainBytes then throw "entry too large"
  let (ek, mk) ← derive pw (random.take 16)
  let some c := Aes.ctr256 ek (random.drop 16) plain | throw "invalid cipher parameters"
  let body := fixedPrefix ++ random ++ c
  return body ++ tag mk body

/-- Authenticate the fixed policy, salt, counter and every ciphertext byte
    before any decryption. Serialized work factors are never used as loop
    bounds. A wrong nonempty password and a bad tag have the same failure. -/
def decrypt (pw : String) (data : List UInt8) : Except String (List UInt8) := do
  if !isEncrypted data then throw "not a CapsLog encrypted entry"
  if !fixedPrefix.isPrefixOf data then throw "unsupported or truncated encryption header"
  let n := data.length
  if n < overhead then throw "truncated encrypted entry"
  if n - overhead > maxPlainBytes then throw "entry too large"
  let (body, supplied) := data.splitAt (n - tagBytes)
  let params := body.drop fixedPrefix.length
  let (ek, mk) ← derive pw (params.take 16)
  if !sameTag 0 (tag mk body) supplied then throw "authentication failed"
  let some plain := Aes.ctr256 ek ((params.drop 16).take 16) (params.drop randomBytes)
    | throw "invalid cipher parameters"
  return plain

end CapsLog.Crypto
