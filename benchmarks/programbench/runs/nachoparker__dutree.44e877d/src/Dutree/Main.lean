import Dutree.Types
import Dutree.Colors
import Dutree.Cli
import Dutree.Prepare
import Dutree.Render
import Dutree.Scan
import Dutree.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
namespace Dutree.Main
open LojitaCtx.Posix LojitaCtx.Oracle Dutree.Types

def execute (inv : Runtime.Invocation) :=
  PosixMachine.doneOr <|
    match Cli.parse inv.prog inv.args inv.pid with
    | .exit msg => .inl msg
    | .run opts =>
      if Colors.malformed inv.lsColors then
        .inl { code := 101, err := "\nthread 'main' (" ++ toString inv.pid ++ ") panicked at src/lib.rs:565:36:\n" ++
                 "called `Option::unwrap()` on a `None` value\n" ++
                 "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }
      else .inr <| (Scan.scan opts inv.cwd).map fun result =>
        if result.messages.code != 0 then result.messages
        else if let some failure := Colors.keyDiagnostic? opts.ascii inv.lsColors result.roots inv.pid then
          { failure with leadingErr := result.messages.err }
        else
          let tree := Prepare.prepare opts result.roots
          { Render.report opts inv.cols inv.lsColors inv.pid tree with leadingErr := result.messages.err }

def app := Runtime.nextPhase (Runtime.nextPhase (PosixMachine.ofFree Runtime.invocation) execute) Runtime.emit

end Dutree.Main
