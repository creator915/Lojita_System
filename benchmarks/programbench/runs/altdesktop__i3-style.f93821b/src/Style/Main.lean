import Style.Types
import Style.Cli
import Style.Catalog
import Style.Config
import Style.ThemeFile
import Style.Platform
import Style.Effects
import Style.Application
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Style.Main
open LojitaCtx.Posix Style.Effects

def language : Application.Language where
  parseArgs := Cli.parse
  decodeTheme := ThemeFile.parse
  applyTheme := Config.applyTheme
  exportText cfg := ThemeFile.render (Config.extractTheme cfg)

def app : PosixMachine CoreCaps (DriverState UInt32) UInt32 :=
  interpret ((perform .inputs).bind (Application.run language))

end Style.Main
