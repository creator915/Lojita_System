import Jq.Types
import Jq.Core
import Jq.Ops
import Jq.Json
import Jq.Paths
import Jq.Regex
import Jq.Strings
import Jq.Builtin
import Jq.Higher
import Jq.Eval
import Jq.Parser
import Jq.Cli
namespace Jq.TestRunner
open Jq.Types Jq.Core

structure Plan where
  file : String := "-"
  skip : Nat := 0
  take : Option Nat := none

def plan : List String → Plan
  | "--skip" :: value :: rest => { plan rest with skip := value.toNat?.getD 0 }
  | "--take" :: value :: rest => { plan rest with take := value.toNat? }
  | file :: _ => {file}
  | [] => {}

abbrev Block := List (String × Nat)

def blocks (text : String) : List Block := Id.run do
  let mut tests := []
  let mut group := []
  for (line,i) in (text.splitOn "\n").zipIdx do
    if line.trimAscii.toString.startsWith "#" then continue
    if line.trimAscii.isEmpty then
      if !group.isEmpty then tests := group.reverse :: tests
      group := []
    else group := (line,i+1) :: group
  if !group.isEmpty then tests := group.reverse :: tests
  return tests.reverse

def compile (q : String) : Except String F := do
  let f ← Jq.Parser.parse q
  let message := checkFilter q "<top-level>" [] f
  if message != "" then throw message
  return f

structure Verdict where
  ok : Bool := false
  malformed : Bool := true
  out : String := ""
  log : String := ""

def runBlock (q : String) (line : Nat) (rest : Block) (expectFailure : Bool) : Verdict := Id.run do
  let program := compile q
  if expectFailure then
    let expected := String.intercalate "\n" (rest.map Prod.fst)
    match program with
    | .ok _ => return {out := "*** Erroneous program compiled at line " ++ toString line ++ ": " ++ q ++ "\n"}
    | .error e =>
      if e.trimAscii.toString == expected then return {ok := true, malformed := false}
      let more := ((e.drop expected.length).toString.splitOn "\n").headD ""
      return {out := "*** Erroneous program failed with extra message '" ++ more ++ "' at line " ++
        toString (line+rest.length+1) ++ ": " ++ q ++ "\n"}
  let .ok f := program | return {out := "*** Test program failed to compile at line " ++ toString line ++ ": " ++ q ++ "\n",
                                  log := match program with | .error s => s | _ => ""}
  let (source,i)::expected := rest | return {}
  let .ok x := Jq.Json.fromJson source |
    return {out := "*** Input is invalid on line " ++ toString i ++ ": " ++ source ++ "\n\n"}
  let (outputs,world) := Jq.Eval.eval 1024 {} f x {}
  let mut remaining := outputs
  let mut last := i
  for (s,n) in expected do
    last := n
    let .ok y := Jq.Json.fromJson s |
      return {out := "*** Expected result is invalid on line " ++ toString n ++ ": " ++ s ++ "\n\n"}
    let z::tail := remaining |
      return {malformed := false, out := "*** Insufficient results for test at line number " ++ toString n ++ ": " ++ q ++ "\n"}
    remaining := tail
    if !Jq.Ops.equal y z then
      return {malformed := false, out := "*** Expected " ++ Jq.Json.dump y ++ ", but got " ++
        Jq.Json.dump z ++ " for test at line number " ++ toString n ++ ": " ++ q ++ "\n"}
  if let z::_ := remaining then
    return {out := "*** Superfluous result: " ++ Jq.Json.dump z ++ " for test at line number " ++
      toString (last+1) ++ ", " ++ q ++ "\n"}
  return {ok := true, malformed := false, log := world.log}

def stateChecks : String × Bool := Id.run do
  let mut text := ""
  let mut good := true
  for source in [".[]",".[] | if .%2 == 0 then halt_error else . end"] do
    text := text ++ "Test jq_state: " ++ source ++ "\n"
    let .ok f := compile source | return (text,false)
    let (xs,w) := Jq.Eval.eval 256 {} f (.arr [jnat 1,jnat 2]) {}
    good := good && !xs.isEmpty && (w.halt.isSome == source.contains "halt_error")
  return (text,good)

def run (opts : Plan) (text : String) : Nat × String × String := Id.run do
  let mut passed := 0
  let mut skipped := 0
  let mut total := 0
  let mut malformed := 0
  let mut out := ""
  let mut log := ""
  for block in blocks text do
    if skipped < opts.skip then
      skipped := skipped+1
      continue
    if opts.take == some total then
      out := out ++ "Hit the number of tests limit (" ++ toString total ++ "), breaking\n"
      break
    let expected := (block.headD ("",0)).1 == "%%FAIL"
    let (q,line)::more := if expected then block.tail else block | continue
    if total == 0 && skipped > 0 then out := out ++ "Skipped " ++ toString skipped ++ " tests\n"
    total := total+1
    out := out ++ "Test #" ++ toString (skipped+total) ++ ": '" ++ q ++ "' at line number " ++ toString line ++ "\n"
    let r := runBlock q line more expected
    out := out ++ r.out
    log := log ++ r.log
    if r.ok then passed := passed+1
    if r.malformed then malformed := malformed+1
  out := out ++ toString passed ++ " of " ++ toString total ++ " tests passed (" ++ toString malformed ++
    " malformed, " ++ toString skipped ++ " skipped)\n"
  if skipped < opts.skip then return (2,out ++ "WARN: skipped past the end of file, exiting with status 2\n",log)
  if passed != total then return (1,out,log)
  let (extra,good) := stateChecks
  return (if good then 0 else 1,out ++ extra,log)

end Jq.TestRunner
