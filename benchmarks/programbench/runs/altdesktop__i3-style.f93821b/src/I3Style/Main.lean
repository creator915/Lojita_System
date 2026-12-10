import I3Style.Types
import I3Style.Cli
import I3Style.Config
import I3Style.ThemePalettes
import I3Style.ThemeCodec
import I3Style.Platform
import I3Style.Effects
import I3Style.Application
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace I3Style.Main

open I3Style.Platform I3Style.Application LojitaCtx.Posix

def namedInterface (prog : String) : Interface where
  prog := prog
  parse := I3Style.Cli.parseNamed prog
  builtin := I3Style.ThemePalettes.builtin
  decode := I3Style.ThemeCodec.decode
  encode := I3Style.ThemeCodec.encode
  extract := I3Style.Config.extract
  applyTheme := I3Style.Config.applyTheme

def interface := namedInterface "executable"

def app := (PosixMachine.ofFree executableName).bind fun name =>
  I3Style.Effects.interpret (program (namedInterface name))

end I3Style.Main
