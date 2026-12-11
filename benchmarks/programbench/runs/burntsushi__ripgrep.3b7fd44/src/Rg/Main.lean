import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Rg.Types
import Rg.Runtime
import Rg.Runner
import Rg.Cli
import Rg.Input
import Rg.Json
import Rg.Render
import Rg.Walk
import Rg.Regex
namespace Rg.Main
open Rg.Types Rg.Runtime Rg.Runner LojitaCtx.Posix

def app := run {
  parse := Cli.parse
  validate := fun o => do
    Input.validate o
    Walk.validate o
  typeList := Walk.typeList
  compile := Regex.compile
  read := Input.readBoth
  walk := Walk.collect
  search := Render.search
  json := Json.search
  summary := Json.summary
}
end Rg.Main
