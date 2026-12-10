import CapsLog.Types
import CapsLog.Runner
import CapsLog.Vault
import CapsLog.Crypto
import CapsLog.Options
import CapsLog.LocalTime
import CapsLog.Annual
import CapsLog.Screen
import CapsLog.Terminal
import CapsLog.Process
import LojitaCtx.Posix.Program
namespace CapsLog.Main
open CapsLog.Types

def services : Runner.Services where
  codec := ⟨Crypto.isEncrypted, Crypto.encrypt, Crypto.decrypt⟩
  help := Options.helpText
  parseArgs := Options.parseArgs
  parseIni := Options.parseIni
  zoneFile := LocalTime.zoneFile
  localDay := LocalTime.localDay
  render := fun c entries notes v cols rows =>
    if Annual.supported v cols rows then Annual.render c entries v cols rows
    else Screen.render c entries notes v cols rows
  handle := Screen.handle
  key := Terminal.readKey
  secret := Terminal.readPassword
  editor := Process.edit
  syncOpen := Process.gitOpen
  syncClose := Process.gitClose

def app := Runner.app services

end CapsLog.Main
