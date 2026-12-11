import Age.Types
import Age.KeyCodec
import Age.KeyEd
import Age.KeySSH
namespace Age.KeyPrivate
open Age.Types Age.KeyCodec Age.KeySSH

private def trimmedLine (s : String) : String := s.trimAsciiEnd.toString

private structure PEM where
  label : String
  encrypted : Bool
  der : Data

private def pem (s : String) : Except String PEM := do
  let start :: rest := (s.splitOn "\n").map trimmedLine | throw "ssh: no key found"
  if !start.startsWith "-----BEGIN " || !start.endsWith "-----" then throw "ssh: no key found"
  let label := ((start.drop 11).dropEnd 5).toString
  let stop := "-----END " ++ label ++ "-----"
  let mut enc := false
  let mut rev := []
  let mut header := true
  for line in rest do
    if line == stop then
      let ds := (String.join rev.reverse).toList.filter (fun c => c != ' ' && c != '\t')
      match decode64 (bytes (String.ofList ds)) with
      | .ok der => return ⟨label, enc, der⟩
      | .error _ => throw "ssh: no key found"
    if header && line.contains ':' then
      if line.startsWith "DEK-Info:" then enc := true
    else
      header := false
      rev := line :: rev
  throw "ssh: no key found"

private def asnShort := "asn1: syntax error: sequence truncated"
private def asnTag := "asn1: structure error: tags don't match"

-- Read one definite-length DER value and return the exact unread suffix.
private def der (expected : UInt8) (d : Data) : Except String (Data × Data) := do
  let t :: b :: src := d | throw asnShort
  if t != expected then throw asnTag
  if b == 0x80 then throw "asn1: syntax error: indefinite length found (not DER)"
  let (n, rest) ←
    if b < 128 then pure (b.toNat, src)
    else do
      let w := b.toNat - 128
      if src.length < w then throw asnShort
      if w > 4 then throw "asn1: structure error: length too large"
      if src.headD 0 == 0 then throw "asn1: structure error: superfluous leading zeros in length"
      let n := natBE (src.take w)
      if n < 128 then throw "asn1: structure error: non-minimal length"
      pure (n, src.drop w)
  if rest.length < n then throw "asn1: syntax error: data truncated"
  return (rest.take n, rest.drop n)

private def onlyDER (t : UInt8) (d : Data) : Except String Data := do
  let (x, extra) ← der t d
  if !extra.isEmpty then throw "asn1: syntax error: trailing data"
  return x

private def number (d : Data) : Except String (Nat × Data) := do
  let (v, rest) ← der 2 d
  let b :: more := v | throw "asn1: structure error: empty integer"
  if b >= 128 then throw "x509: RSA private key contains zero or negative value"
  if b == 0 && !more.isEmpty && more.headD 0 < 128 then throw "asn1: structure error: integer not minimally-encoded"
  return (natBE v, rest)

private def extraPrimes : Nat → Data → Except String (List Nat)
  | 0, d => if d.isEmpty then .ok [] else .error asnShort
  | fuel+1, d => do
    if d.isEmpty then return []
    let (one, rest) ← der 0x30 d
    let (p, r₁) ← number one
    let (_, r₂) ← number r₁
    let (_, r₃) ← number r₂
    if !r₃.isEmpty then throw asnTag
    return p :: (← extraPrimes fuel rest)

private def checkRSA (n e d : Nat) (ps : List Nat) : Except String Unit := do
  if e < 3 || e % 2 == 0 || e >= 2^31 then throw "crypto/rsa: invalid public exponent"
  if ps.any (fun p => p < 3 || p % 2 == 0) || ps.foldl (· * ·) 1 != n then
    throw "crypto/rsa: invalid modulus"
  if d == 0 || ps.any (fun p => (e*d) % (p-1) != 1) then throw "crypto/rsa: invalid exponents"

private def rsaKey (n e d : Nat) : Except String Identity := do
  if rsaTooSmall n then throw "RSA key size is too small"
  return .sshRSA (rsaBlob n e) n e d

private def rsaDER (bs : Data) : Except String Identity := do
  let seq ← onlyDER 0x30 bs
  let (vers, r₀) ← number seq
  if vers > 1 then throw "x509: unsupported private key version"
  let (n, r₁) ← number r₀
  let (e, r₂) ← number r₁
  let (d, r₃) ← number r₂
  let (p, r₄) ← number r₃
  let (q, r₅) ← number r₄
  let (dp, r₆) ← number r₅
  let (dq, r₇) ← number r₆
  let (qi, r₈) ← number r₇
  let ps ← if r₈.isEmpty then pure [] else do
    let ex ← onlyDER 0x30 r₈
    extraPrimes ex.length ex
  checkRSA n e d (p :: q :: ps)
  if dp != d % (p-1) || dq != d % (q-1) || (q*qi) % p != 1 then throw "crypto/rsa: invalid CRT values"
  rsaKey n e d

private def oidName (oid : Data) : String := Id.run do
  let some first := oid.head? | return ""
  let a := min 2 (first.toNat/40)
  let mut fields := [toString (first.toNat-40*a), toString a]
  let mut n := 0
  for b in oid.drop 1 do
    n := n*128 + b.toNat % 128
    if b < 128 then
      fields := toString n :: fields
      n := 0
  return String.intercalate "." fields.reverse

private def pkcs8 (bs : Data) : Except String Identity := do
  let seq ← onlyDER 0x30 bs
  let (_, r₁) ← number seq
  let (alg, r₂) ← der 0x30 r₁
  let (oid, params) ← der 6 alg
  let (key, _) ← der 4 r₂
  if oid == [0x2a,0x86,0x48,0x86,0xf7,0x0d,0x01,0x01,0x01] then rsaDER key
  else if oid == [0x2b,0x65,0x70] then
    if !params.isEmpty then throw "x509: invalid Ed25519 private key parameters"
    let seed ← onlyDER 4 key
    if seed.length != 32 then throw s!"x509: invalid Ed25519 private key length: {seed.length}"
    let pk := Age.KeyEd.edPublic seed
    return .sshEd (edBlob pk) pk seed
  else if oid == [0x2a,0x86,0x48,0xce,0x3d,0x02,0x01] then throw "unsupported SSH identity type: *ecdsa.PrivateKey"
  else throw s!"x509: PKCS#8 wrapping contained private key with unknown algorithm: {oidName oid}"

private def padOK (padding : Data) : Bool :=
  padding.zipIdx.all (fun (u,i) => u == (i+1).toUInt8)

private def openBody (body : Data) (publicKey : Data) : Except String Identity := do
  let (chk, r₁) ← getU32 body
  let (chk', r₂) ← getU32 r₁
  if chk != chk' then throw "ssh: checkint mismatch"
  let (name, r₃) ← getFrame r₂
  if name == bytes "ssh-rsa" then
    let (n, r₄) ← getNat r₃
    let (e, r₅) ← getNat r₄
    let (d, r₆) ← getNat r₅
    let (_, r₇) ← getNat r₆
    let (p, r₈) ← getNat r₇
    let (q, r₉) ← getNat r₈
    let (_, padding) ← getFrame r₉
    if !padOK padding then throw "ssh: padding not as expected"
    checkRSA n e d [p,q]
    if rsaBlob n e != publicKey then throw "ssh: public key mismatch"
    rsaKey n e d
  else if name == bytes "ssh-ed25519" then
    let (pub, r₄) ← getFrame r₃
    let (secret, r₅) ← getFrame r₄
    let (_, padding) ← getFrame r₅
    if !padOK padding then throw "ssh: padding not as expected"
    if secret.length != 64 then throw s!"ssh: private key unexpected length: {secret.length}"
    let seed := secret.take 32
    if pub.length != 32 || pub != secret.drop 32 || edBlob pub != publicKey ||
        Age.KeyEd.edPublic seed != pub then throw "ssh: public key mismatch"
    return .sshEd publicKey pub seed
  else if (str name).startsWith "ecdsa-" then throw "unsupported SSH identity type: *ecdsa.PrivateKey"
  else throw s!"ssh: unhandled key type: {str name}"

private def openSSH (bs : Data) (path : String) : Except String Identity := do
  let magic := bytes "openssh-key-v1" ++ [0]
  if !magic.isPrefixOf bs then throw "ssh: invalid openssh private key format"
  let (cipher, r₁) ← getFrame (bs.drop magic.length)
  let (kdf, r₂) ← getFrame r₁
  let (opts, r₃) ← getFrame r₂
  let (count, r₄) ← getU32 r₃
  if count != 1 then throw "ssh: multi-key files are not supported"
  let (blob, r₅) ← getFrame r₄
  let (body, rest) ← getFrame r₅
  if !rest.isEmpty then throw "ssh: trailing data in private key"
  if cipher == bytes "none" && kdf == bytes "none" then
    if !opts.isEmpty then throw "ssh: invalid openssh private key"
    openBody body blob
  else
    let pub ← readPublic blob
    let _ ← toRecipient pub
    return .encryptedSSH blob (algName pub) path

def parse (path : String) (input : Data) : Except String Identity := do
  let blk ← pem (str input)
  if blk.encrypted then
    let alg := if blk.label == "RSA PRIVATE KEY" then "ssh-rsa" else blk.label
    return .encryptedSSH [] alg path
  match blk.label with
  | "OPENSSH PRIVATE KEY" => openSSH blk.der path
  | "RSA PRIVATE KEY" => rsaDER blk.der
  | "PRIVATE KEY" => pkcs8 blk.der
  | "EC PRIVATE KEY" => throw "unsupported SSH identity type: *ecdsa.PrivateKey"
  | "DSA PRIVATE KEY" => throw "unsupported SSH identity type: *dsa.PrivateKey"
  | _ => throw s!"ssh: unsupported key type {quoted blk.label}"

end Age.KeyPrivate
