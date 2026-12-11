import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
import Harden.Types
import Harden.Atoms
import Harden.Cond
import Harden.Special
import Harden.Commands
import Harden.Cli
namespace Harden.Main

def lexers : Harden.Commands.Lexers where
  atom := Harden.Atoms.atom
  condCmd := Harden.Cond.testCmd
  compound := Harden.Special.special
  heredoc := Harden.Special.here

def app := Harden.Cli.run (Harden.Commands.parse lexers)

end Harden.Main
