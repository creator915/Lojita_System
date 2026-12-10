import Tmd.Types
import Tmd.Runtime
import Tmd.Preferences
import Tmd.HelpText
import Tmd.CliStyle
import Tmd.Args
import Tmd.Completions
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Tmd.Driver
open LojitaCtx.Posix Tmd.Types Tmd.Runtime

def withInput {S : Type} (cli : Opts → Input → Out)
    (view : Opts → Input → PosixMachine CoreCaps S UInt32) (env : Env) (o : Opts) :=
  (resolve o).bind fun
    | .error e => dispatch (.inl (emit e))
    | .ok input =>
      dispatch <| if o.list || o.tree || o.count || o.sect.isSome || o.query.isSome then
        .inl (emit (cli o input))
      else if o.atLine.isSome then .inl (emit {})
      else .inr ((Preferences.loadOpts env o).bind (fun configured => view configured input))

def run {S : Type} (cli : Opts → Input → Out)
    (view : Opts → Input → PosixMachine CoreCaps S UInt32) :=
  (PosixMachine.ofFree invocation).bind fun iv =>
    dispatch <| if !(getEnv iv.env "COMPLETE").isEmpty then .inl (Completions.complete iv)
    else .inr <| dispatch <| match Args.parse iv.args with
      | .error e =>
        let tty := if e.code == 0 then iv.stdoutTty else iv.stderrTty
        let color := (getEnv iv.env "NO_COLOR").isEmpty && (!(getEnv iv.env "CLICOLOR_FORCE").isEmpty || (tty && getEnv iv.env "TERM" != "dumb" && getEnv iv.env "CLICOLOR" != "0"))
        .inl (emit (CliStyle.style e color))
      | .ok o =>
        if o.queryHelp && !o.setup then .inl (emit {stdout := HelpText.queryHelp}) else
          .inr <| dispatch <| if o.setup then .inl (Completions.setup iv.env)
          else .inr (withInput cli view iv.env o)

end Tmd.Driver

