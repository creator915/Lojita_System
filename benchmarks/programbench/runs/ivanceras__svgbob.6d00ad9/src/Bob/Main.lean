import Bob.Streams
import Bob.Types
import Bob.Color
import Bob.Batch
import Bob.Cli
import Bob.Diagram
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Types
namespace Bob.Main
open LojitaCtx.Posix Bob.Types Bob.Streams

def checked (o : Options) (s : String) : Except Report String :=
  match Bob.Cli.validateOptions o with
  | .ok opts => .ok (Bob.Diagram.draw opts s)
  | .error msg => .error {code := 1, err := msg}

def dispatch (color : Bool) (argv : List String) :=
  pick <| match Bob.Cli.parseDeferredWithColor color argv with
  | .terminal rc out err => .inl (terminal {code := rc, out, err})
  | .batch _ b =>
    let spec := if b.input.isEmpty then "*.bob" else b.input
    .inr (pick (.inl (Bob.Batch.run (Bob.Diagram.draw {}) spec b.outdir)))
  | .convert o input dest =>
    let (path,lit) := match input with
      | .stdin => (none,none)
      | .file p => (some p,none)
      | .literal s => (none,some s)
    .inr (pick (.inr (convert (checked o) path lit dest)))

def app := chain (PosixMachine.ofFree do
  let as ← args
  let color ← Bob.Color.enabled
  return (as,color)) fun (as,color) => dispatch color as

end Bob.Main
