import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
import Repeat.Types
import Repeat.Driver
import Repeat.Command
import Repeat.Cli
import Repeat.Values
import Repeat.Pattern
import Repeat.HereDoc
import Repeat.Expansion
import Repeat.Syntax
import Repeat.Builtins
import Repeat.Process
namespace Repeat.Main

def validate (key value : String) : Option String :=
  if key == "until-match" then Repeat.Pattern.validate value else Repeat.Values.validate key value

def commands : Repeat.Command.Hooks := {
  parse := fun s => Repeat.Syntax.parse (Repeat.HereDoc.prepare s)
  prepared := Repeat.Syntax.parse
  expand := Repeat.Syntax.expand
  checked := Repeat.Syntax.expandChecked
  scalar := Repeat.Syntax.expandScalar
  fullWord := Repeat.Expansion.fullWord
  builtin := Repeat.Builtins.packed
  start := Repeat.Process.startMapped
  wait := Repeat.Process.wait
}

def app : LojitaCtx.Posix.PosixMachine LojitaCtx.Posix.CoreCaps Repeat.Driver.Phase UInt32 :=
  Repeat.Driver.machine {
    parseCli := fun prog => Repeat.Cli.parse prog validate
    commands
    durationNs := Repeat.Values.durationNs
    utcNs := Repeat.Values.utcNs
    iterations := Repeat.Values.iterations
    counter := Repeat.Values.counter
    matchesLine := Repeat.Pattern.matcher
  }

end Repeat.Main
