import Age.Types
import Age.SshPem
import Age.SshAES
import Age.SshLegacyMD5
import Age.SshLegacyDES
import Age.SshLegacyDER
namespace Age.SshLegacyPem
open Age.Types

private def space (c : UInt8) := c == 32 || c == 9
private def trim (s : Data) := ((s.dropWhile space).reverse.dropWhile space).reverse
private def lower (b : UInt8) := if b >= 65 && b <= 90 then b+32 else b

private def split (s : Data) (sep : UInt8) : Except String (Data × Data) := do
  let name := s.takeWhile (· != sep)
  let _ :: rest := s.drop name.length | throw "invalid legacy PEM header"
  return (trim name, trim rest)

private def nibble (c : UInt8) : Option UInt8 :=
  if 48 <= c && c <= 57 then some (c-48)
  else if 97 <= lower c && lower c <= 102 then some (lower c-97+10)
  else none

private def hex : Data → Option Data
  | [] => some []
  | x :: y :: cs => do
    let b := ((← nibble x) <<< 4) ||| (← nibble y)
    return b :: (← hex cs)
  | _ => none

private structure Cipher where
  keyLen : Nat
  blockLen : Nat

private def cipher (name : Data) : Except String Cipher :=
  if name == bytes "AES-128-CBC" then .ok ⟨16,16⟩
  else if name == bytes "AES-192-CBC" then .ok ⟨24,16⟩
  else if name == bytes "AES-256-CBC" then .ok ⟨32,16⟩
  else if name == bytes "DES-EDE3-CBC" then .ok ⟨24,8⟩
  else if name == bytes "DES-CBC" then .ok ⟨8,8⟩
  else .error "unsupported legacy PEM cipher"

private def headers (lines : List Data) : Except String (Cipher × Data × List Data) := do
  let bad := "invalid encryption headers in legacy PEM"
  let h1 :: h2 :: blank :: body := lines | throw bad
  if !blank.all space then throw bad
  let (n1, v1) ← split h1 58
  let (n2, v2) ← split h2 58
  let p := bytes "proc-type"
  let d := bytes "dek-info"
  let (proc, dek) ←
    if n1.map lower == p && n2.map lower == d then pure (v1,v2)
    else if n2.map lower == p && n1.map lower == d then pure (v2,v1)
    else throw bad
  let (version, mode) ← split proc 44
  if version != bytes "4" || mode != bytes "ENCRYPTED" then throw bad
  let (name, ivHex) ← split dek 44
  let c ← cipher name
  if ivHex.length != 2*c.blockLen then throw "invalid legacy PEM IV length"
  let some iv := hex ivHex | throw "invalid legacy PEM IV encoding"
  return (c,iv,body)

-- OpenSSL traditional PEM / EVP_BytesToKey, MD5, count=1. Use the
-- *first eight bytes* of the supplied IV as salt. The CBC IV itself
-- is used in full from DEK-Info, never taken from the derived bytes.
private def derive (password iv : Data) (len : Nat) : Data := Id.run do
  let input := password ++ iv.take 8
  let mut prev := []
  let mut result := []
  for _ in [0:(len+15)/16] do
    prev := Age.SshLegacyMD5.md5 (prev ++ input)
    result := result ++ prev
  return result.take len

private def unpad (plain : Data) (blockLen : Nat) : Option Data := do
  let b ← plain.getLast?
  let n := b.toNat
  if n == 0 || n > blockLen || n > plain.length then none
  let endPos := plain.length-n
  if !(plain.drop endPos).all (· == b) then none
  return plain.take endPos

def decryptDER (password : Data) (a : Age.SshPem.Armor) : Except String Data := do
  if password.isEmpty then throw "empty passphrase for encrypted private key"
  let (c, iv, lines) ← headers a.lines
  let ct ← Age.SshPem.bodyBytes lines
  if ct.length % c.blockLen != 0 then throw "invalid legacy PEM ciphertext length"
  let key := derive password iv c.keyLen
  let plain ← if c.blockLen == 16 then Age.SshAES.cbcDecrypt key iv ct
              else Age.SshLegacyDES.cbcDecrypt key iv ct
  let bad := "incorrect passphrase or corrupt legacy private key"
  let some der := unpad plain c.blockLen | throw bad
  if !Age.SshLegacyDER.validLayout a.label der then throw bad
  return der

end Age.SshLegacyPem
