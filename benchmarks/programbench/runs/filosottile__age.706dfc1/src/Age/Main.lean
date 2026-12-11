import Age.Types
import Age.Runtime
import Age.Native
import Age.Driver
import Age.Scrypt
import Age.Cli
import Age.Format
import Age.Ssh
import Age.UnlockSSH
import Age.Hybrid
import Age.Mlkem
import Age.Crypto
import Age.KeySSH
import Age.Keys
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Age.Main

open Age.Types Age.Driver

def kem : Hybrid.Kems := ⟨Mlkem.publicKey,Mlkem.encaps,Mlkem.decaps⟩

def services : Services where
  cli := Age.Cli.parseAs
  filePub := fun d => do Age.KeySSH.toRecipient (← Age.KeySSH.authorized (str d))
  sshUnlock := fun pw d => (Age.UnlockSSH.unlock pw d).mapError fun
    | "incorrect passphrase or corrupt legacy private key" => "x509: decryption password incorrect"
    | "incorrect passphrase or corrupt OpenSSH private key" => "x509: decryption password incorrect"
    | "empty passphrase for encrypted private key" => "bcrypt_pbkdf: empty password"
    | e => e
  recipient := Age.Keys.parseRecipient
  recipients := Age.Keys.recipientFileReport
  identities := Age.Keys.identityFile
  pluginName := Age.Keys.validPlugin
  pluginId := Age.Keys.pluginIdentity
  c := Age.Crypto.ops
  derive := Age.Scrypt.derive
  parse := Age.Format.parse
  b64 := Age.Format.b64
  unb64 := Age.Format.unb64
  decode := Age.Format.decryptFile
  unwrapOther := fun i st => match i with
    | .pq seed => Hybrid.unwrapPQ Crypto.ops kem Format.unb64 seed st
    | _ => Age.Ssh.unwrap Age.Crypto.ops Age.Format.b64 Age.Format.unb64 i st
  wrapOther := fun r fk rnd => match r with
    | .pq pk => Hybrid.wrapPQ Crypto.ops kem Format.b64 pk fk rnd
    | .tag pq pk => Hybrid.wrapTag Crypto.ops kem Format.b64 pq pk fk rnd
    | _ => Age.Ssh.wrap Age.Crypto.ops Age.Format.b64 r fk (rnd.take 32)
  recipientOther := fun i => match i with
    | .pq seed => .ok (.pq (Hybrid.pqPublic Crypto.ops kem seed))
    | .encryptedSSH blob _ _ => do Age.KeySSH.toRecipient (← Age.KeySSH.readPublic blob)
    | _ => .error "unsupported identity"

def app := Age.Runtime.machine (start services)

end Age.Main
