import Scc.Types
import Scc.NumFmt
namespace Scc.Cost

open Scc.Types Scc.NumFmt

private def numOpt (cfg : Config) (key : String) (d : Float) : Float :=
  (parseFloat? (cfg.get key)).getD d

structure Project where
  label : String := "organic"
  a : Float := 2.4
  b : Float := 1.05
  c : Float := 2.5
  d : Float := 0.38

def project (s : String) : Project :=
  match s with
  | "semi-detached" => ⟨s, 3, 1.12, 2.5, 0.35⟩
  | "embedded" => ⟨s, 3.6, 1.2, 2.5, 0.32⟩
  | _ =>
    match s.splitOn "," with
    | [_,a,b,c,d] => (do
      let a ← parseFloat? a
      let b ← parseFloat? b
      let c ← parseFloat? c
      let d ← parseFloat? d
      pure (Project.mk s a b c d)).getD {}
    | _ => {}

structure Cocomo where
  model : Project
  wage : Int
  overhead : Float
  eaf : Float
  effort : Float
  schedule : Float
  people : Float
  cost : Float

def cocomo (cfg : Config) (code : Nat) : Cocomo :=
  let model := project (cfg.get "cocomo-project-type" "organic")
  let eaf := numOpt cfg "eaf" 1
  let overhead := numOpt cfg "overhead" 2.4
  let wage := (signedInteger? (cfg.get "avg-wage")).getD 56286
  let monthly := fl (wage.natAbs / 12)
  let monthly := if wage < 0 && monthly != 0 then -monthly else monthly
  let effort := model.a * Float.pow (fl code / 1000) model.b * eaf
  let sched := model.c * Float.pow effort model.d
  let people := if sched > 0 then effort / sched else 0
  ⟨model, wage, overhead, eaf, effort, sched, people, monthly * effort * overhead⟩

structure LlmPreset where
  name : String
  inputPrice : Float
  outputPrice : Float
  tps : Float

private def preset (s : String) : LlmPreset :=
  match s.toLower with
  | "large" => ⟨"large", 10, 30, 30⟩
  | "small" => ⟨"small", 0.5, 2, 100⟩
  | "local" => ⟨"local", 0, 0, 15⟩
  | _ => ⟨"medium", 3, 15, 50⟩

structure LlmWeights where
  outputPerLine : Float := 10
  inputPerLine : Float := 20
  complexityWeight : Float := 5
  cycles : Float := 1.5
  cycleWeight : Float := 2

private def weights (s : String) : LlmWeights :=
  match (s.splitOn ",").mapM (fun x => parseFloat? x.trimAscii.toString) with
  | some [a,b,c,d,e] => ⟨a,b,c,d,e⟩
  | _ => {}

structure Locomo where
  preset : String
  cost : Float
  inputTokens : Float
  outputTokens : Float
  generationSeconds : Float
  reviewHours : Float
  multiplier : Float
  cycles : Float

def locomo (cfg : Config) (total : Counts) : Locomo :=
  let p := preset (cfg.get "locomo-preset" "medium")
  let w := weights (cfg.get "locomo-config")
  let code := fl total.code
  let t := if total.code == 0 then 0 else Float.sqrt (fl total.complexity / code)
  let ov := numOpt cfg "locomo-cycles" 0
  let cycles := if ov > 0 then ov else w.cycles + w.cycleWeight * t
  let factor := 1 + w.complexityWeight * t
  let inputs := code * w.inputPerLine * factor * cycles
  let outputs := code * w.outputPerLine * cycles
  let tps := numOpt cfg "locomo-tps" p.tps
  let time := outputs / (if tps > 0 then tps else p.tps)
  let review := code * numOpt cfg "locomo-review" 0.01 / 60
  let iCost := inputs / 1000000 * numOpt cfg "locomo-input-price" p.inputPrice
  let oCost := outputs / 1000000 * numOpt cfg "locomo-output-price" p.outputPrice
  ⟨p.name, iCost + oCost, inputs, outputs, time, review, factor * cycles, cycles⟩

def cocomoLines (cfg : Config) (code : Nat) : List String :=
  let m := cocomo cfg code
  let sym := cfg.get "currency-symbol" "$"
  let f := fun x => fixed x 2
  if cfg.flag "sloccount-format" then
    [ "Total Physical Source Lines of Code (SLOC)                     = " ++ commas code,
      "Development Effort Estimate, Person-Years (Person-Months)      = " ++ f (m.effort / 12)
        ++ " (" ++ f m.effort ++ ")",
      " (Basic COCOMO model, Person-Months = " ++ f m.model.a ++ "*(KSLOC**" ++ f m.model.b
        ++ ")*" ++ f m.eaf ++ ")",
      "Schedule Estimate, Years (Months)                              = " ++ f (m.schedule / 12)
        ++ " (" ++ f m.schedule ++ ")",
      " (Basic COCOMO model, Months = " ++ f m.model.c ++ "*(person-months**" ++ f m.model.d ++ "))",
      "Estimated Average Number of Developers (Effort/Schedule)       = " ++ f m.people,
      "Total Estimated Cost to Develop                                = " ++ sym ++ fixed m.cost 0,
      " (average salary = " ++ sym ++ (if m.wage < 0 then "-" else "") ++ commas m.wage.natAbs
        ++ "/year, overhead = " ++ f m.overhead ++ ")" ]
  else
    let label := " (" ++ m.model.label ++ ") "
    [ "Estimated Cost to Develop" ++ label ++ sym ++ truncated m.cost,
      "Estimated Schedule Effort" ++ label ++ f m.schedule ++ " months",
      "Estimated People Required" ++ label ++ f m.people ]

def locomoLines (cfg : Config) (total : Counts) : List String :=
  let m := locomo cfg total
  let f := fun x => fixed x 1
  let gen := if m.generationSeconds > 86400 then f (m.generationSeconds / 86400) ++ " days"
        else if m.generationSeconds > 3600 then f (m.generationSeconds / 3600) ++ " hours"
        else f (m.generationSeconds / 60) ++ " minutes"
  [ "LOCOMO LLM Cost Estimate (" ++ m.preset ++ ")",
    "  Tokens Required (in/out) " ++ f (m.inputTokens / 1000000) ++ "M / "
      ++ f (m.outputTokens / 1000000) ++ "M",
    "  Cost to Generate " ++ cfg.get "currency-symbol" "$" ++ fixed m.cost 0,
    "  Estimated Cycles " ++ f m.cycles,
    "  Generation Time (serial) " ++ gen,
    "  Human Review Time " ++ f m.reviewHours ++ " hours",
    "  Disclaimer: rough ballpark for regenerating code using a LLM.",
    "  Does not account for context reuse, test generation, or heavy debugging." ]

end Scc.Cost

