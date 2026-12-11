import Xsv.Types
import Xsv.Help
import Xsv.Runtime
import Xsv.Cli
import Xsv.Regex
import Xsv.Stats
import Xsv.Rows
import Xsv.Selector
import Xsv.Multi
import Xsv.View
namespace Xsv.Main
open Xsv.Types

def route (args : List String) : Except Output Args := do
  let (cmd,argv) ← Xsv.Help.top args
  let a ← Xsv.Cli.parse cmd argv (Xsv.Help.usage cmd)
  if a.has "help" then throw {out := b (Xsv.Help.message cmd)}
  let cols := match cmd with
    | "select" | "partition" => [a.pos.headD ""]
    | "join" => [a.pos.headD "",a.pos[2]?.getD ""]
    | _ => if a.has "select" then [a.val "select"] else []
  for spec in cols do
    match Xsv.Selector.validate spec with
    | .error msg => throw (fail msg)
    | .ok _ => pure ()
  if a.cmd == "search" then
    match Xsv.Regex.compile (a.pos.headD "") (a.has "ignore-case") with
    | .error msg => throw (fail msg)
    | .ok _ => pure ()
  return a

def run (a : Args) (ds : List Data) : Output :=
  let d := ds.headD {}
  match a.cmd with
  | "stats" | "frequency" => Xsv.Stats.run Xsv.Selector.parse a d
  | "select" | "search" => Xsv.Selector.run a d
  | "cat" | "headers" | "join" | "split" | "partition" | "index" => Xsv.Multi.run Xsv.Selector.parse a ds
  | "input" | "fmt" | "fixlengths" | "table" | "flatten" => Xsv.View.run a d
  | _ => Xsv.Rows.run Xsv.Selector.parse a d

def app := Xsv.Runtime.program route run Xsv.Selector.parse

end Xsv.Main
