import Htmlq.Types
import Htmlq.Cli
import Htmlq.Parser
import Htmlq.Css
import Htmlq.Render
import Htmlq.Url
import Htmlq.Traverse
import Htmlq.Runtime
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Htmlq.Main
open Htmlq.Types

def runQuery (cfg : Cli.Config) (pid : Nat) (input : String) : Runtime.Reply := Id.run do
  let d := Parser.parse input
  let some expr := Css.parseSelectors? (" ".intercalate cfg.sels) |
    return Runtime.panic pid "src/main.rs:221:10" "Failed to parse CSS selector: ()"
  let rm := if cfg.remove.isEmpty then none else Css.parseSelectors? (",".intercalate cfg.remove)
  let base := Url.effectiveBase? d cfg.detectBase cfg.base
  let render : Traverse.Record := fun doc i =>
    match cfg.attribute with
    | some k => Url.attribute? base (node doc i) k
    | none => some (if cfg.text then Render.text doc i cfg.ignoreWhitespace else Render.html doc i cfg.pretty)
  let out := Traverse.records d (fun doc i => Css.matches doc expr i)
    (rm.map fun r doc i => Css.matches doc r i) render
  return { stdout := out }

def prepare (args : List String) (programName : String) (pid : Nat) : Runtime.Plan :=
  match Cli.parse args programName with
  | .error (code,stdout,stderr) => .done {code, stdout, stderr}
  | .ok cfg => .filterDoc cfg.filename cfg.output (runQuery cfg pid)

def app : LojitaCtx.Posix.PosixMachine LojitaCtx.Posix.CoreCaps Runtime.Phase UInt32 :=
  Runtime.machine prepare

end Htmlq.Main
