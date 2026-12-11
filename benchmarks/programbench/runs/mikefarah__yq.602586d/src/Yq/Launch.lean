import Yq.Types
import Yq.Driver
import Yq.Help
import Yq.Completion
import Yq.Cli
namespace Yq.Launch
open Yq.Types Yq.Driver Yq.Cli

def pad (n w : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (w - s.length) '0') ++ s

def stamp (ns : Nat) : String :=
  let sec := ns / 1000000000
  let z := sec / 86400 + 719468
  let era := z / 146097
  let doe := z % 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153*mp + 2)/5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m <= 2 then 1 else 0)
  pad y 4 ++ "-" ++ pad m 2 ++ "-" ++ pad d 2 ++ "T" ++ pad (sec/3600%24) 2 ++ ":" ++
    pad (sec/60%60) 2 ++ ":" ++ pad (sec%60) 2 ++ "." ++ pad (ns/1000000%1000) 3 ++ "Z"

def warning (w : Inputs) (spec : Spec) : String :=
  let file := spec.files.headD "-"
  let i := opt spec.cfg "input-format" "auto"
  let o := opt spec.cfg "output-format" "auto"
  if file == "-" || (fmt? i) == some "auto" || (fmt? o) != some "auto" || flag spec.cfg "tojson" then spec.warn
  else
    let e := ext file
    spec.warn ++ "time=" ++ stamp w.timeNs ++ " level=WARN msg=\"yq default output is now 'auto' (based on the filename extension). Normally yq would output '" ++ (if e.isEmpty then "yaml" else e) ++ "', but for backwards compatibility 'yaml' has been set. Please use -oy to specify yaml, or drop the -p flag.\"\n"

def run (work : Inputs → Spec → Calc Output) (w : Inputs) : Calc Output := do
  let p ← (Cli.parse w.args).mapError Problem.fail
  if let some cmd := p.helpCmd then
    return {out := Help.page cmd, err := p.warn}
  if flag p.cfg "version" then
    if !p.pos.isEmpty then
      let msg := if w.args.contains "-V" then "unknown shorthand flag: 'V' in -V" else "unknown flag: --version"
      throw (.fail (msg ++ "\n" ++ Help.usage "eval"))
    return {out := Help.version}
  if p.cmd == "completion" then
    if p.pos.length != 1 then throw (.fail ("accepts 1 arg(s), received " ++ toString p.pos.length ++ "\n" ++ Help.usage "completion"))
    let shell := p.pos.headD ""
    let some doc := Completion.document shell | throw (.fail ("invalid argument \"" ++ shell ++ "\" for \"yq completion\"\n" ++ Help.usage "completion"))
    return {out := doc}
  if w.ttyIn && !flag p.cfg "null-input" && p.pos.isEmpty && opt p.cfg "expression" == "" &&
      opt p.cfg "from-file" == "" then return {out := Help.usage p.cmd}
  let s ← Cli.prepare w p
  let warn := warning w s
  let s := if flag s.cfg "colors" || (w.ttyOut && !flag s.cfg "no-colors" && !flag s.cfg "inplace") then
    {s with cfg := ("colors","true") :: s.cfg} else s
  let s := {s with cfg := ("now-seconds", toString (w.timeNs / 1000000000)) :: s.cfg}
  match work w s with
  | .error (.demand need) => throw (.demand need)
  | .error (.fail msg) => return {code := 1, err := warn ++ "Error: " ++ msg ++ "\n"}
  | .ok o => return {o with err := warn ++ o.err}

end Yq.Launch
