import Statix.Types
import Statix.Files
import Statix.Engine
import Statix.Runner
import Statix.Parser
import Statix.ExprLint
import Statix.BindLint
import Statix.Cli
import Statix.Config
import Statix.Render
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Statix.Main
open Statix.Types

def services : Statix.Runner.Services where
  cli := Statix.Cli.parse
  analyzer := {
    parse := Statix.Parser.parse
    inspect := fun s n anc => ((Statix.ExprLint.inspect s n anc) ++ (Statix.BindLint.inspect s n anc)).mergeSort (fun a b => a.code <= b.code)
  }
  config := fun s => (Statix.Config.parse s).map fun cfg => (cfg.disabled, cfg.ignore)
  invalidGlob := Statix.Config.validateGlobs
  ignored := fun pats path isDir => Statix.Config.ignored pats path isDir
  formatReport := Statix.Render.report
  diff := Statix.Render.diff

def app := Statix.Runner.run services

end Statix.Main
