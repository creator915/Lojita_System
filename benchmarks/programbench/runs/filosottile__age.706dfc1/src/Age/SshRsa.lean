import Age.Types
namespace Age.SshRsa
open Age.Types

-- Square and multiply, scanning from the high bit down. 'width' is public
-- (the modulus byte width for private RSA). This model uses Lean Nat; its
-- bignum runtime does not carry a constant-time guarantee.
def powBits (modulus base exponent : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i+1, acc =>
    let sq := (acc * acc) % modulus
    let mul := (sq * base) % modulus
    let bit := (exponent >>> i) &&& 1
    powBits modulus base exponent i (sq * (1-bit) + mul * bit)

def powMod (base exponent modulus : Nat) : Nat :=
  powBits modulus (base % modulus) exponent (exponent.log2 + 1) (1 % modulus)

def rsaLabel : Data := bytes "age-encryption.org/v1/ssh-rsa"

private def byteWidth (n : Nat) := (n.log2 + 8) / 8

private def publicKeyOK (n e : Nat) : Bool :=
  n.log2 ≥ 2047 && n % 2 == 1 && e ≥ 3 && e < n && e % 2 == 1

-- RFC 8017, B.2.1. Each MGF1 counter is *four* octets, big-endian;
-- the seed mask uses a counter as well, rather than just H(maskedDB).
private def mgf (hash : Data → Data) (input : Data) (n : Nat) : Data :=
  ((List.range ((n + 31) / 32)).flatMap fun i => hash (input ++ toBE 4 i)).take n

private def xorBytes : Data → Data → Data := List.zipWith (fun x y => x ^^^ y)

-- Since age keys are exactly 16 bytes, the separator has a fixed position.
private def dbPrefix (lhash : Data) (k : Nat) : Data :=
  lhash ++ List.replicate (k - 82) 0 ++ [1]

/-- RSAES-OAEP/SHA-256 with the age SSH label. 'seed' must be fresh random
    bytes supplied independently for each wrap. -/
def encrypt (hash : Data → Data) (n e : Nat) (fileKey seed : Data) : Except String Data := do
  if !publicKeyOK n e then throw "invalid ssh-rsa public key (need at least 2048 bits)"
  if fileKey.length != 16 then throw "invalid file key length"
  if seed.length != 32 then throw "invalid OAEP seed length"
  let k := byteWidth n
  if k - 33 > 32 * 2^32 then throw "RSA modulus too large"
  let lhash := hash rsaLabel
  if lhash.length != 32 then throw "invalid SHA-256 digest"
  let db := dbPrefix lhash k ++ fileKey
  let dmask := mgf hash seed (k - 33)
  let maskedDB := xorBytes db dmask
  let smask := mgf hash maskedDB 32
  if maskedDB.length != k - 33 || smask.length != 32 then throw "invalid OAEP mask length"
  let em := 0 :: (xorBytes seed smask ++ maskedDB)
  return toBE k (powMod (natBE em) e n)

/-- RSAES-OAEP decryption for a 16-byte age file key. No error distinctions
    are exposed for the decoded leading byte, label hash, padding, separator
    or message length. All prefix bytes participate in a single comparison. -/
def decrypt (hash : Data → Data) (n e d : Nat) (ciphertext : Data) : Option Data := do
  if !publicKeyOK n e || d ≤ 1 || d ≥ n then none else
  let k := byteWidth n
  if k - 33 > 32 * 2^32 || ciphertext.length != k then none else
  let ct := natBE ciphertext
  if ct ≥ n then none else
  let m := powBits n ct d (8 * k) 1
  -- Verify the private operation against the public key as well.
  if powMod m e n != ct then none else
  let em := toBE k m
  let maskedSeed := (em.drop 1).take 32
  let maskedDB := em.drop 33
  let seed := xorBytes maskedSeed (mgf hash maskedDB 32)
  let db := xorBytes maskedDB (mgf hash seed (k - 33))
  let lhash := hash rsaLabel
  if lhash.length != 32 || seed.length != 32 || db.length != k - 33 then none else
  let expected := dbPrefix lhash k
  let bad := (xorBytes db expected).foldl (fun a b => a ||| b) (em.headD 1)
  if bad != 0 then none else
  some (db.drop expected.length)

end Age.SshRsa
