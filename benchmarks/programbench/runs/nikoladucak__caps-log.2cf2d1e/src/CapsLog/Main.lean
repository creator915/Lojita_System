import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Boot
import CapsLog.Crypto
import CapsLog.Vault
import CapsLog.Command
import CapsLog.Driver
import CapsLog.Term
import CapsLog.Process
import LojitaCtx.Posix.Program
namespace CapsLog.Main
open CapsLog.Runtime

def services : Command.Services Crypto.Keys where
  cipher := Vault.cipher
  view := Driver.front
  today := Term.today
  passwordPrompt := Term.askPassword
  pull := Process.pull
  push := Process.push
  sshHelper? := Process.sshHelper?

def command : Job UInt32 := letI := workMonad; do
  Command.execute services (← Boot.environment) (← Boot.args)

def app := (Boot.result command).machine

end CapsLog.Main
