import CapsLog.Storage
import CapsLog.Crypto
namespace CapsLog.Vault

def cipher : Storage.Cipher Crypto.Keys where
  deriveKey := Crypto.derive
  wrap := Crypto.seal?
  openLog := Crypto.openLog
  saltOf? := Crypto.saltOf?
  isEncrypted := Crypto.isEncrypted

end CapsLog.Vault
