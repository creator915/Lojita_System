import Pls.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Pls.Vcs
open Pls.Types LojitaCtx.Posix

/-- The reference prints a Git column but its cells are empty, even for
staged, modified, untracked and ignored paths. Repository state does not
change the importance assigned by the name/metadata pass. -/
def annotate (o : Opts) (ns : List Node) : PosixMachine CoreCaps Unit (List Node) :=
  PosixMachine.ofFree (.pure (ns.map fun n => { n with git := "" }))

/-- Annotation changes only the Git cell, preserves row order, and returns
without making any requests of the filesystem or process environment. -/
theorem annotate_observe (o : Opts) (ns : List Node) (rounds : Nat) :
    (annotate o ns).observe rounds =
      .done (ns.map fun n => { n with git := "" }) := by
  cases rounds <;> rfl

end Pls.Vcs
