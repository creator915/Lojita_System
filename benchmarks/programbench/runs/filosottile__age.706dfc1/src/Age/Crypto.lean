import Age.Types
import Age.CryptoHash
import Age.CryptoAEAD
import Age.CryptoX25519
namespace Age.Crypto

open Age.Types

abbrev sha256 := Age.CryptoHash.sha256
abbrev hmac := Age.CryptoHash.hmac
abbrev hkdf := Age.CryptoHash.hkdf
abbrev aeadEnc := Age.CryptoAEAD.aeadEnc
abbrev aeadDec := Age.CryptoAEAD.aeadDec
abbrev x25519 := Age.CryptoX25519.x25519

def ops : CryptoOps where
  sha256 := sha256
  hmac := hmac
  hkdf := hkdf
  aeadEnc := aeadEnc
  aeadDec := aeadDec
  x25519 := x25519

end Age.Crypto
