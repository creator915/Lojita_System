import Age.Types
namespace Age.SshContainer
open Age.Types

-- RFC 4251 strings and uint32s; each cursor carries its remaining byte
-- count so a large declared length never becomes an allocation request.
private structure Cursor where
  rest : Data
  left : Nat
private abbrev Reader := StateT Cursor (Except String)

private def raw (n : Nat) : Reader Data := fun s =>
  if n > s.left then .error "truncated OpenSSH key"
  else .ok (s.rest.take n, ⟨s.rest.drop n, s.left-n⟩)

private def uint : Reader Nat := do return natBE (← raw 4)
private def field : Reader Data := do raw (← uint)

private def liftResult {α : Type} (v : Except String α) : Reader α := fun s => do
  return (← v, s)

private def exactly {α : Type} (buf : Data) (r : Reader α) : Except String α := do
  let (a, s) ← r.run ⟨buf, buf.length⟩
  if s.left != 0 then throw "trailing data in OpenSSH key field"
  return a

private def framed (d : Data) := toBE 4 d.length ++ d
private def magic := bytes "openssh-key-v1" ++ [0]

inductive Mode where | ctr | cbc

private def cipher (name : Data) : Except String (Mode × Nat) :=
  if name == bytes "aes256-ctr" then .ok (.ctr,32)
  else if name == bytes "aes256-cbc" then .ok (.cbc,32)
  else if name == bytes "aes192-ctr" then .ok (.ctr,24)
  else if name == bytes "aes192-cbc" then .ok (.cbc,24)
  else if name == bytes "aes128-ctr" then .ok (.ctr,16)
  else if name == bytes "aes128-cbc" then .ok (.cbc,16)
  else .error "unsupported cipher for encrypted OpenSSH key"

-- Public and agent private key field order follows RFCs 4253, 5656,
-- 8709 and 9987. Key arithmetic/validation belongs to the key consumer.
inductive KeyBody where
  | ed (q : Data)
  | rsa (e n : Data)
  | ec (curve q : Data)
  | dsa (p q g y : Data)

structure PublicKey where
  blob : Data
  tag : Data
  body : KeyBody

private def mp : Reader Data := do
  let x ← field
  let positive := match x with
    | [] | [0] => false
    | 0 :: b :: _ => b >= 128
    | a :: _ => a < 128
  if !positive then throw "invalid positive SSH mpint"
  return x

private def publicKey (blob : Data) : Except String PublicKey := exactly blob do
  let tag ← field
  if tag == bytes "ssh-ed25519" || tag == bytes "ssh-ed448" then
    let q ← field
    if q.length != (if tag == bytes "ssh-ed25519" then 32 else 57) then
      throw "invalid EdDSA public key length"
    return ⟨blob, tag, .ed q⟩
  if tag == bytes "ssh-rsa" then
    return ⟨blob, tag, .rsa (← mp) (← mp)⟩
  if tag == bytes "ssh-dss" then
    return ⟨blob, tag, .dsa (← mp) (← mp) (← mp) (← mp)⟩
  if tag == bytes "ecdsa-sha2-nistp256" || tag == bytes "ecdsa-sha2-nistp384" ||
      tag == bytes "ecdsa-sha2-nistp521" then
    let curve ← field
    let q ← field
    if tag != bytes "ecdsa-sha2-" ++ curve || q.isEmpty then throw "invalid ECDSA public key"
    return ⟨blob, tag, .ec curve q⟩
  throw "unsupported OpenSSH public key type"

structure Encrypted where
  mode : Mode
  keyLen : Nat
  salt : Data
  rounds : Nat
  keys : List PublicKey
  ciphertext : Data

-- PROTOCOL.key. In particular, salt and rounds are inside a *nested*
-- string. Neither trailing KDF options nor trailing outer bytes are OK.
def parseEncrypted (data : Data) (maxRounds : Nat) : Except String Encrypted := exactly data do
  if (← raw magic.length) != magic then throw "invalid openssh-key-v1 magic"
  let (mode, keyLen) ← liftResult (cipher (← field))
  if (← field) != bytes "bcrypt" then throw "unsupported OpenSSH KDF"
  let opt ← field
  let (salt, rounds) ← liftResult <| exactly opt do return (← field, ← uint)
  if salt.isEmpty || rounds == 0 then throw "invalid OpenSSH bcrypt parameters"
  if rounds > maxRounds then throw "OpenSSH bcrypt rounds exceed configured limit"
  let n ← uint
  let s ← get
  if n == 0 || n > s.left / 4 then throw "invalid OpenSSH key count"
  let mut rev := []
  for _ in [0:n] do
    let k ← liftResult (publicKey (← field))
    rev := k :: rev
  let encrypted ← field
  if encrypted.isEmpty || encrypted.length % 16 != 0 then throw "invalid OpenSSH encrypted block length"
  return ⟨mode, keyLen, salt, rounds, rev.reverse, encrypted⟩

private def need (ok : Bool) : Reader Unit :=
  if ok then pure () else throw "inconsistent OpenSSH private key"

private def innerKey (k : PublicKey) : Reader Unit := do
  need ((← field) == k.tag)
  match k.body with
  | .ed q =>
    need ((← field) == q)
    let sk ← field
    need (sk.length == 2*q.length && sk.drop q.length == q)
  | .rsa e n =>
    -- n,e,d,iqmp,p,q -- not the public blob's e,n order.
    need ((← mp) == n)
    need ((← mp) == e)
    for _ in [0:4] do let _ ← mp
  | .ec curve q =>
    need ((← field) == curve)
    need ((← field) == q)
    let _ ← mp
  | .dsa p q g y =>
    for v in [p,q,g,y] do need ((← mp) == v)
    let _ ← mp
  -- Comments are length-framed arbitrary bytes, not padding or C strings.
  let _ ← field

private def inner (keys : List PublicKey) : Reader Unit := do
  let check1 ← uint
  let check2 ← uint
  need (check1 == check2)
  for k in keys do innerKey k

private def padding (n : Nat) : Data := (List.range n).map fun i => (i+1).toUInt8

def padForNone (payload : Data) : Data :=
  payload ++ padding ((8-payload.length%8)%8)

theorem padForNone_aligned (payload : Data) : (padForNone payload).length % 8 = 0 := by
  simp only [padForNone, padding, List.length_append, List.length_map, List.length_range]
  omega

theorem padForNone_preserves (payload : Data) :
    (padForNone payload).take payload.length = payload := by
  simp [padForNone]

-- Locate the end by reading the private fields and comments (not by
-- inspecting a last byte that might be part of the comment). Accept a
-- whole correctly sequenced AES padding block from writers that use one;
-- output minimal padding for the unencrypted eight-byte boundary.
def toClear (enc : Encrypted) (plain : Data) : Except String Data := do
  let bad := "incorrect passphrase or corrupt OpenSSH private key"
  let n := plain.length
  if n != enc.ciphertext.length || n%16 != 0 || enc.keys.isEmpty then throw bad
  let .ok (_, tail) := (inner enc.keys).run ⟨plain, n⟩ | throw bad
  if tail.left > 16 || tail.rest != padding tail.left then throw bad
  let used := n-tail.left
  let body := padForNone (plain.take used)
  let noneName := framed (bytes "none")
  return magic ++ noneName ++ noneName ++ framed [] ++ toBE 4 enc.keys.length ++
    enc.keys.flatMap (fun k => framed k.blob) ++ framed body

end Age.SshContainer
