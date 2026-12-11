import Scc.Types
import Scc.Driver
import Scc.Frontend
import Scc.Engine
import Scc.Count
import Scc.Detect
import Scc.DetectNames
import Scc.Mcp
import Scc.McpJson
import Scc.Formats
import Scc.FmtCost
import Scc.FmtNum
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Scc.Main
open Scc.Types LojitaCtx.Posix

def wanted (cfg : Config) (path : String) : Bool :=
  cfg.flag "verbose" || (Scc.DetectNames.candidate cfg (fname path)).isSome

def stats (cfg : Config) := Scc.Engine.analysis Scc.Detect.detect Scc.Count.analyze wanted cfg

def estimate (preset : String) (files : List FileStat) : Option Scc.McpJson.Value :=
  let cfg : Config := {opts := [("locomo-preset",preset)]}
  let total := Scc.Formats.total files
  let m := Scc.FmtCost.locomo cfg total.code total.complexity
  let num := fun f => Scc.McpJson.Value.num (Scc.FmtNum.shortest f)
  some (.obj [("cost",num m.cost),("inputTokens",num m.input),("outputTokens",num m.output),
    ("generationSeconds",num m.generation),("reviewHours",num m.review),("preset",.str m.preset),
    ("averageComplexityMultiplier",num m.multiplier),("cycles",num m.cycles)])

def run (cfg : Config) :=
  if cfg.flag "mcp" then Scc.Driver.choose (.inl (Scc.Mcp.serveWithLocomo stats estimate))
  else Scc.Driver.choose (.inr (Scc.Engine.run Scc.Detect.detect Scc.Count.analyze wanted cfg))

def app := Scc.Frontend.start run

end Scc.Main
