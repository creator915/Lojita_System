import Age.Types
import Age.SshAES
import Age.SshBcrypt
import Age.SshPem
import Age.SshContainer
import Age.SshLegacyPem
namespace Age.UnlockSSH
open Age.Types

-- Local resource policy, not wire-format limits. Callers can explicitly
-- grant a larger budget for a trusted, intentionally expensive key.
structure Limits where
  maxPemBytes : Nat := 1024*1024
  maxRounds : Nat := 256

private def openV1 (password : Data) (a : Age.SshPem.Armor) (maxRounds : Nat) :
    Except String Data := do
  let raw ← Age.SshPem.bodyBytes a.lines
  let enc ← Age.SshContainer.parseEncrypted raw maxRounds
  -- One derivation for both parameters: asking bcrypt_pbkdf for only a
  -- key and then a separate IV would use the wrong transposition stride.
  let material ← Age.SshBcrypt.bcryptPbkdf password enc.salt enc.rounds (enc.keyLen+16)
  let key := material.take enc.keyLen
  let iv := material.drop enc.keyLen
  let plain ← match enc.mode with
    | .ctr => Age.SshAES.ctr key iv enc.ciphertext
    | .cbc => Age.SshAES.cbcDecrypt key iv enc.ciphertext
  Age.SshContainer.toClear enc plain

private def clearBody (password : Data) (a : Age.SshPem.Armor) (maxRounds : Nat) : Except String Data :=
  if a.label == bytes "OPENSSH PRIVATE KEY" then openV1 password a maxRounds
  else if a.label == bytes "RSA PRIVATE KEY" || a.label == bytes "DSA PRIVATE KEY" ||
      a.label == bytes "EC PRIVATE KEY" then Age.SshLegacyPem.decryptDER password a
  else .error "unsupported encrypted private key format"

def unlockWithLimits (limits : Limits) (password inputPEM : Data) : Except String Data :=
  if inputPEM.length > limits.maxPemBytes then .error "private key PEM exceeds configured size limit"
  else if password.isEmpty then .error "empty passphrase for encrypted private key"
  else do
    let a ← Age.SshPem.parse inputPEM
    let clear ← clearBody password a limits.maxRounds
    return Age.SshPem.render a.label clear

-- The only secret input is the caller's passphrase. No prompting,
-- fallback candidates, external commands, or secret-bearing diagnostics.
def unlock (password inputPEM : Data) : Except String Data :=
  unlockWithLimits {} password inputPEM

-- A success is always a newly serialized PEM of the parsed input's
-- label, and is possible only after both front-door checks succeeded.
theorem success_framed (limits : Limits) (password input out : Data)
    (h : unlockWithLimits limits password input = .ok out) :
    input.length ≤ limits.maxPemBytes ∧ password ≠ [] ∧
    ∃ (a : Age.SshPem.Armor) (body : Data),
      Age.SshPem.parse input = .ok a ∧ out = Age.SshPem.render a.label body := by
  unfold unlockWithLimits at h
  split at h
  · cases h
  next hs =>
    split at h
    · cases h
    next hp =>
      refine ⟨Nat.le_of_not_gt hs, ?_, ?_⟩
      · intro he
        subst password
        exact hp rfl
      · cases ha : Age.SshPem.parse input with
        | error err => rw [ha] at h; cases h
        | ok a =>
          rw [ha] at h
          change (clearBody password a limits.maxRounds).bind
            (fun body => .ok (Age.SshPem.render a.label body)) = .ok out at h
          cases hb : clearBody password a limits.maxRounds with
          | error err => rw [hb] at h; cases h
          | ok body =>
            rw [hb] at h
            exact ⟨a, body, rfl, (Except.ok.inj h).symm⟩

-- Compositional success law. Each premise is about the wire decoder or
-- one *specified* primitive on the actual caller input; in particular
-- the key and IV must come from a single bcrypt_pbkdf result.
theorem openV1_of_steps (lim : Limits) (pw input : Data) (a : Age.SshPem.Armor)
    (wire : Data) (enc : Age.SshContainer.Encrypted) (material plain clear : Data)
    (hs : input.length ≤ lim.maxPemBytes) (hp : pw.isEmpty = false)
    (ha : Age.SshPem.parse input = .ok a) (ht : a.label = bytes "OPENSSH PRIVATE KEY")
    (hw : Age.SshPem.bodyBytes a.lines = .ok wire)
    (he : Age.SshContainer.parseEncrypted wire lim.maxRounds = .ok enc)
    (hk : Age.SshBcrypt.bcryptPbkdf pw enc.salt enc.rounds (enc.keyLen+16) = .ok material)
    (hc : (match enc.mode with
      | .ctr => Age.SshAES.ctr (material.take enc.keyLen) (material.drop enc.keyLen) enc.ciphertext
      | .cbc => Age.SshAES.cbcDecrypt (material.take enc.keyLen) (material.drop enc.keyLen) enc.ciphertext)
      = .ok plain)
    (hn : Age.SshContainer.toClear enc plain = .ok clear) :
    unlockWithLimits lim pw input = .ok (Age.SshPem.render a.label clear) := by
  cases hm : enc.mode <;> simp [hm] at hc <;>
    simp [unlockWithLimits, Nat.not_lt_of_ge hs, hp, ha, clearBody, ht, openV1, hw, he, hk, hm,
      hc, hn, Bind.bind, Except.bind] <;> rfl

theorem traditional_of_steps (lim : Limits) (pw input clear : Data) (a : Age.SshPem.Armor)
    (hs : input.length ≤ lim.maxPemBytes) (hp : pw.isEmpty = false)
    (ha : Age.SshPem.parse input = .ok a)
    (hV1 : (a.label == bytes "OPENSSH PRIVATE KEY") = false)
    (ht : (a.label == bytes "RSA PRIVATE KEY" || a.label == bytes "DSA PRIVATE KEY" ||
      a.label == bytes "EC PRIVATE KEY") = true)
    (hd : Age.SshLegacyPem.decryptDER pw a = .ok clear) :
    unlockWithLimits lim pw input = .ok (Age.SshPem.render a.label clear) := by
  simp [unlockWithLimits, Nat.not_lt_of_ge hs, hp, ha, clearBody, hV1, ht, hd, Bind.bind, Except.bind] <;> rfl

end Age.UnlockSSH
