import Age.Types
namespace Age.SshLegacyDER
open Age.Types

-- Structural verification, not a replacement for the caller's key
-- parser. The old PEM format has no MAC or duplicate checkints: valid
-- CBC padding by itself is *not* sufficient to release plaintext.
private structure Cursor where
  rest : Data
  left : Nat
private abbrev Reader := StateT Cursor Option

private def requireB (ok : Bool) : Reader Unit :=
  if ok then pure () else failure

private def octet : Reader UInt8 := fun s =>
  match s.rest with
  | [] => none
  | b :: extra => some (b, ⟨extra, s.left-1⟩)

private def takeN (n : Nat) : Reader Data := fun s =>
  if n > s.left then none else some (s.rest.take n, ⟨s.rest.drop n, s.left-n⟩)

-- Definite and minimally encoded DER lengths only.
private def tlv (tag : UInt8) : Reader Data := do
  requireB ((← octet) == tag)
  let b ← octet
  if b < 128 then return ← takeN b.toNat
  let w := b.toNat-128
  requireB (w > 0 && w <= 4)
  let len ← takeN w
  requireB (len.head? != some 0)
  let n := natBE len
  requireB (n >= 128)
  takeN n

private def whole (p : Reader Unit) (d : Data) : Bool :=
  match p.run ⟨d,d.length⟩ with
  | some (_,s) => s.left == 0
  | none => false

private def inner (tag : UInt8) (p : Reader Unit) : Reader Unit := do
  requireB (whole p (← tlv tag))

private def positive : Data → Bool
  | [] | [0] => false
  | 0 :: b :: _ => b >= 128
  | b :: _ => b < 128

private def ints (n : Nat) : Reader Unit := do
  for _ in [0:n] do requireB (positive (← tlv 2))

-- PKCS#1 RSAPrivateKey, including version-1 OtherPrimeInfos.
private def rsa : Reader Unit := do
  let ver ← tlv 2
  requireB (ver == [0] || ver == [1])
  ints 8
  if ver == [1] then
    inner 0x30 do
      let s ← get
      requireB (s.left != 0)
      for _ in [0:s.left] do
        if (← get).left == 0 then break
        inner 0x30 (ints 3)

-- OpenSSL traditional DSA: version, p, q, g, y, x.
private def dsa : Reader Unit := do
  requireB ((← tlv 2) == [0])
  ints 5

private def oid (d : Data) : Bool := Id.run do
  let mut first := true
  for b in d do
    if first && b == 128 then return false
    first := b < 128
  return !d.isEmpty && first

-- RFC 5915 named-curve ECPrivateKey; the explicit public point is optional.
private def ec : Reader Unit := do
  requireB ((← tlv 2) == [1])
  requireB (!(← tlv 4).isEmpty)
  inner 0xa0 do requireB (oid (← tlv 6))
  if (← get).left != 0 then
    inner 0xa1 do
      let b ← tlv 3
      requireB (match b with
        | 0 :: f :: _ => f == 2 || f == 3 || f == 4
        | _ => false)

def validLayout (label der : Data) : Bool :=
  if label == bytes "RSA PRIVATE KEY" then whole (inner 0x30 rsa) der
  else if label == bytes "DSA PRIVATE KEY" then whole (inner 0x30 dsa) der
  else if label == bytes "EC PRIVATE KEY" then whole (inner 0x30 ec) der
  else false

end Age.SshLegacyDER
