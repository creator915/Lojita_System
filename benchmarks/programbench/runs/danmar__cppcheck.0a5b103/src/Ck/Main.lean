import Ck.Base
import Ck.World
import Ck.Driver
import Ck.Catalog
import Ck.Cli
import Ck.Markup
import Ck.Analyze
namespace Ck.Main
open Ck.World

def cli (args : List String) : Run Response := do
  Cli.startup args
  if let some s := Catalog.command args then return {out := s}
  Cli.parseOptions args
  Cli.postprocess
  Markup.loadLibraries
  Analyze.run

def app := Driver.execute cli

end Ck.Main
