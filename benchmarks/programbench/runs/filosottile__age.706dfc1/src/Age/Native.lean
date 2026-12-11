import Age.Types
namespace Age.Native
open Age.Types

def zeroNonce : Data := List.replicate 12 0
def basePoint : Data := 9 :: List.replicate 31 0
def publicX (c : CryptoOps) (scalar : Data) := c.x25519 scalar basePoint

def wrapX (c : CryptoOps) (b64 : Data → String) (pub fileKey seed : Data) : Except String Stanza := do
  let share := publicX c seed
  let secret := c.x25519 seed pub
  if secret.all (· == 0) then throw "crypto/ecdh: bad X25519 remote ECDH input: low order point"
  let key := c.hkdf secret (share ++ pub) (bytes "age-encryption.org/v1/X25519")
  return ⟨"X25519", [b64 share], c.aeadEnc key zeroNonce fileKey⟩

def badB64At (s : String) : Nat := Id.run do
  let mut n := 0
  for ch in s.toList do
    if !(ch.isAlphanum || ch == '+' || ch == '/') then return n
    n := n + 1
  return if n % 4 == 3 then n-1 else n - n%4

def unwrapX (c : CryptoOps) (unb64 : String → Option Data)
    (sk : Data) (st : Stanza) : Except String (Option Data) := do
  if st.typ != "X25519" then return none
  let [a] := st.args | throw "invalid X25519 recipient block"
  let some share := unb64 a | throw ("failed to parse X25519 recipient: illegal base64 data at input byte " ++ toString (badB64At a))
  if share.length != 32 then throw "invalid X25519 recipient block"
  let secret := c.x25519 sk share
  if secret.all (· == 0) then throw "invalid X25519 recipient: crypto/ecdh: bad X25519 remote ECDH input: low order point"
  if st.body.length != 32 then throw "invalid X25519 recipient block: incorrect file key size"
  let key := c.hkdf secret (share ++ publicX c sk) (bytes "age-encryption.org/v1/X25519")
  return c.aeadDec key zeroNonce st.body

def scryptLabel := bytes "age-encryption.org/v1/scrypt"

def wrapPass (c : CryptoOps) (b64 : Data → String) (derive : CryptoOps → Data → Data → Nat → Data)
    (password fileKey salt : Data) (work : Nat := 18) : Stanza :=
  let key := derive c password (scryptLabel ++ salt) work
  ⟨"scrypt", [b64 salt,toString work], c.aeadEnc key zeroNonce fileKey⟩

def unwrapPass (c : CryptoOps) (unb64 : String → Option Data) (derive : CryptoOps → Data → Data → Nat → Data)
    (password : Data) (st : Stanza) : Except String Data := do
  if password.isEmpty then throw "passphrase can't be empty"
  let [s,w] := st.args | throw "invalid scrypt recipient block"
  let some salt := unb64 s | throw ("failed to parse scrypt salt: illegal base64 data at input byte " ++ toString (badB64At s))
  if salt.length != 16 then throw "invalid scrypt recipient block"
  let some cost := w.toNat? | throw ("scrypt work factor encoding invalid: " ++ reprStr w)
  if cost == 0 || toString cost != w then throw ("scrypt work factor encoding invalid: " ++ reprStr w)
  if cost > 22 then throw ("scrypt work factor too large: " ++ w)
  if st.body.length != 32 then throw "invalid scrypt recipient block: incorrect file key size"
  let key := derive c password (scryptLabel ++ salt) cost
  let some plain := c.aeadDec key zeroNonce st.body | throw "incorrect passphrase"
  return plain

end Age.Native
