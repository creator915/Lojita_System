import LojitaCtx.Posix.Program
import Pastel.Core
import Pastel.Args
import Pastel.Help
import Pastel.Names
import Pastel.SpacesImpl
import Pastel.Parser
import Pastel.Format
import Pastel.Transform
import Pastel.Generate
import Pastel.Runtime
import Pastel.View
import Pastel.Commands
import Pastel.Cli
namespace Pastel.Main
open LojitaCtx.Posix Pastel.Args Pastel.Runtime Pastel.View

def backend : Backend :=
  let sp := Pastel.SpacesImpl.spaces
  { sp := sp, parse := Pastel.Parser.parse sp Pastel.Names.nameColor,
    format := Pastel.Format.format sp Pastel.Names.named,
    ansi8 := Pastel.Format.ansi8, change := Pastel.Transform.change sp,
    mix := Pastel.Transform.mix sp, gradient := Pastel.Transform.gradientBatch sp, gray := Pastel.Transform.gray,
    randomBatch := Pastel.Generate.randomBatch sp, distinctColors := Pastel.Generate.distinct sp,
    shuffleColors := Pastel.Generate.shuffle, listNames := fun prop seed =>
      if prop == "random" then Pastel.Generate.shuffle seed (Pastel.Names.named.map Prod.fst)
      else (((Pastel.Names.named.map fun (name,k) => (sortKey sp prop (Pastel.Names.fromCode k),name)).mergeSort
        (fun a b => decide (a.1 <= b.1))).map Prod.snd) }

def app := (PosixMachine.ofFree context).bind fun ctx =>
  let (cfg, phase) := match Pastel.Cli.parse Pastel.Help.helpText ctx.argv with
    | .error o => (default,Pastel.Commands.Phase.finish o)
    | .ok cfg => (cfg,Pastel.Commands.Phase.start)
  drive (Pastel.Commands.step backend cfg ctx) phase

end Pastel.Main
