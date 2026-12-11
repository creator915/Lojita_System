import Age.Types
import Age.Native
import Age.SshRsa
import Age.SshSha512
namespace Age.Ssh
open Age.Types

-- The tag and tweak bind the original SSH wire blob, not its text encoding
-- and not just the decoded curve point or modulus.
def keyTag (c : CryptoOps) (b64 : Data → String) (blob : Data) : String :=
  b64 ((c.sha256 blob).take 4)

private def prime : Nat := 2^255 - 19

/-- Decode a compressed Ed25519 public key and map it to Montgomery u.
    The sign of x is immaterial to u. Check that the encoded y is canonical
    and gives an Edwards point before applying the RFC 7748 birational map. -/
def edMontgomery (pub : Data) : Option Data := do
  if pub.length != 32 then none else
  let p := prime
  let y := (natLE pub) % (2^255)
  if y ≥ p then none else
  let yy := y * y % p
  -- x² = 121666 * (y² - 1) / (121666 - 121665*y²).
  -- For a nonzero denominator its quadratic character equals that of
  -- numerator * denominator. Character +1 also rules out the two x=0
  -- points (y=+1 or -1), which cannot be used for key agreement.
  let a := (yy + p - 1) % p
  let b := (121666 + p - (121665 * yy % p)) % p
  let v := (121666 * a * b) % p
  if Age.SshRsa.powMod v ((p - 1) / 2) p != 1 then none else
  let inv := Age.SshRsa.powMod (1 + p - y) (p - 2) p
  some (toLE 32 ((1 + y) * inv % p))

private def labelEd := bytes "age-encryption.org/v1/ssh-ed25519"
private def baseU : Data := 9 :: List.replicate 31 0
private def nonce : Data := List.replicate 12 0

-- CryptoOps.x25519 is RFC 7748 X25519, including scalar clamping.
-- Reject the all-zero result even if the provider represents failure as
-- 32 zero octets rather than by a short result.
private def dh (c : CryptoOps) (scalar u : Data) : Except String Data := do
  let out := c.x25519 scalar u
  if out.length != 32 || out.foldl (fun a b => a ||| b) 0 == 0 then
    throw "invalid ssh-ed25519 shared secret"
  return out

private def convert (pub : Data) : Except String Data :=
  match edMontgomery pub with
  | some u => .ok u
  | none => .error "invalid ssh-ed25519 public key"

-- Multiplying the common DH point by the public-key-derived scalar gives
-- [tweak][ephemeral][recipient]B on both sides. Salt uses the *untweaked*
-- converted key; 'eph' here is always the on-wire ephemeral public share.
private def wrappingKey (c : CryptoOps) (blob converted eph shared : Data) :
    Except String Data := do
  let tweak := c.hkdf [] blob labelEd
  if tweak.length != 32 then throw "invalid HKDF output"
  let secret ← dh c tweak shared
  let key := c.hkdf secret (eph ++ converted) labelEd
  if key.length != 32 then throw "invalid HKDF output"
  return key

/-- Wrap one age file key. The caller supplies 32 fresh CSPRNG bytes for
    each invocation (ephemeral scalar or OAEP seed) and raw standard base64. -/
def wrap (c : CryptoOps) (b64 : Data → String) (r : Recipient) (fileKey random32 : Data) :
    Except String Stanza := do
  match r with
  | .sshEd blob pub =>
    if fileKey.length != 16 then throw "invalid file key length"
    if random32.length != 32 then throw "invalid ephemeral secret length"
    let u ← convert pub
    let eph ← dh c random32 baseU
    let shared ← dh c random32 u
    let key ← wrappingKey c blob u eph shared
    let body := c.aeadEnc key nonce fileKey
    if body.length != 32 then throw "invalid wrapped file key length"
    return ⟨"ssh-ed25519", [keyTag c b64 blob, b64 eph], body⟩
  | .sshRSA blob n e =>
    let body ← Age.SshRsa.encrypt c.sha256 n e fileKey random32
    return ⟨"ssh-rsa", [keyTag c b64 blob], body⟩
  | _ => throw "not an SSH recipient"

private abbrev FileKey := { k : Data // k.length = 16 }

private def accept (reason : String) : Option Data → Except String (Option FileKey)
  | some k => if h : k.length = 16 then .ok (some ⟨k, h⟩) else .error reason
  | none => .error reason

private def unwrapChecked (c : CryptoOps) (b64 : Data → String) (unb64 : String → Option Data)
    (idn : Identity) (st : Stanza) : Except String (Option FileKey) := do
  match idn with
  | .sshEd blob pub seed =>
    if st.typ != "ssh-ed25519" then return none
    let [tag, encoded] := st.args | throw "invalid ssh-ed25519 recipient block"
    let some eph := unb64 encoded | throw ("failed to parse ssh-ed25519 recipient: illegal base64 data at input byte " ++ toString (Native.badB64At encoded))
    if eph.length != 32 || b64 eph != encoded then throw "invalid ssh-ed25519 recipient block"
    if tag != keyTag c b64 blob then return none
    if seed.length != 32 then throw "invalid ssh-ed25519 seed length"
    let u ← convert pub
    let scalar := (Age.SshSha512.sha512 seed).take 32
    let shared ← (dh c scalar eph).mapError (fun _ => "invalid X25519 recipient: crypto/ecdh: bad X25519 remote ECDH input: low order point")
    if st.body.length != 32 then throw "failed to decrypt file key: chacha20poly1305: message authentication failed"
    let key ← wrappingKey c blob u eph shared
    accept "failed to decrypt file key: chacha20poly1305: message authentication failed" (c.aeadDec key nonce st.body)
  | .sshRSA blob n e d =>
    if st.typ != "ssh-rsa" then return none
    let [tag] := st.args | throw "invalid ssh-rsa recipient block"
    if tag != keyTag c b64 blob then return none
    accept "failed to decrypt file key: crypto/rsa: decryption error" (Age.SshRsa.decrypt c.sha256 n e d st.body)
  | _ => return none

private def expose : Except String (Option FileKey) → Except String (Option Data)
  | .error err => .error err
  | .ok none => .ok none
  | .ok (some k) => .ok (some k.val)

/-- A type/tag mismatch is a non-match. Once addressed, a malformed stanza
    or authentication failure is an error, not a candidate plaintext. -/
def unwrap (c : CryptoOps) (b64 : Data → String) (unb64 : String → Option Data)
    (idn : Identity) (st : Stanza) : Except String (Option Data) :=
  expose (unwrapChecked c b64 unb64 idn st)

private theorem expose_size (r : Except String (Option FileKey)) (k : Data)
    (h : expose r = .ok (some k)) : k.length = 16 := by
  cases r with
  | error _ => cases h
  | ok v =>
    cases v with
    | none => cases h
    | some f => cases h; exact f.property

theorem unwrap_fileKey_length (c : CryptoOps) (b64 : Data → String) (unb64 : String → Option Data)
    (idn : Identity) (st : Stanza) (k : Data) (h : unwrap c b64 unb64 idn st = .ok (some k)) :
    k.length = 16 :=
  expose_size _ k h

end Age.Ssh
