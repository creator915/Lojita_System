import Argc.Types
import Argc.Actions
import Argc.Runner
import Argc.Eval
import Argc.EvalScan
import Argc.Compgen
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
namespace Argc.Callback

open Argc.Types Argc.Actions LojitaCtx.Posix Argc.Compgen

-- A choice query is an observation: neither filesystem mutations nor child
-- launches from a user completion script are performed during tab completion.
private def observe (job : Job) (rev : List String) (k : List String → Job) : Job :=
  match job with
  | .done _ | .batch _ => k ((String.join rev.reverse).splitOn "\n" |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty))
  | .ask (.display fd msg) next => observe (next (.ok ())) (if fd == 1 then msg :: rev else rev) k
  | .ask (.save ..) next | .ask (.writeAs ..) next | .ask (.mkdirs ..) next => observe (next (.err .EACCES)) rev k
  | .ask (.input) next => observe (next (.ok [])) rev k
  | .ask (.utility _) next => observe (next {status := 126}) rev k
  | .ask e next => .ask e fun reply => observe (next reply) rev k

private def query (cfg : Config) (s : Script) (fn : String) (argv : List String) (env : Env)
    (k : List String → Job) : Job :=
  let evalFn : Argc.Runner.EvalScript := fun _ _ args e => Argc.Eval.evaluate s args e
  observe (Argc.Runner.runText evalFn {cfg with env} s.source s.file ("___internal___" :: fn :: argv) Job.done) [] k

private def install (defs : List (String × List String)) (c : Cmd) : Cmd :=
  {c with params := c.params.map fun p =>
    if let some (_,vs) := defs.find? (fun kv => kv.1 == p.choiceFn) then {p with choices := vs} else p}

private def resolve (cfg : Config) (s : Script) (args : List String) (env : Env) (fns : List String)
    (k : Script → Job) : Job :=
  let endK := fun (defs : List (String × List String)) =>
    k {s with root := install defs s.root,cmds := s.cmds.map (install defs)}
  let runFns := fns.foldr (fun fn more defs => query cfg s fn (scriptName s.file :: args) env (fun vs =>
    more ((fn,vs) :: defs))) endK
  runFns []

def evalOutput (cfg : Config) (evalFn : Script → List String → Env → String)
    (s : Script) (args : List String) (env : Env) (k : String → Job) : Job :=
  let val := evalFn s args env
  if val.contains "[possible values: ]" then
    let m := Argc.EvalScan.scan s args
    let fns := ((m.frames ++ [m.last]).flatMap (fun f => f.cmd.params.filterMap fun p =>
      if !p.choiceFn.isEmpty && p.validateFn then some p.choiceFn else none)).eraseDups
    if fns.isEmpty then k val else resolve cfg s args env fns (fun enriched => k (evalFn enriched args env))
  else k val

private def dynamicPlan (p : Plan) (lines : List String) (generic : Bool) : Plan := Id.run do
  let mut plan := p
  let mut ending := ""
  let mut headers := []
  for line in lines do
    let cols := line.splitOn "\t"
    let first := cols.head?.getD ""
    if first.startsWith "__argc_" then
      if first.startsWith "__argc_prefix=" then plan := {plan with pre := (first.drop 14).toString}
      if first.startsWith "__argc_filter=" then plan := {plan with needle := (first.drop 14).toString}
      if first.startsWith "__argc_value=" then plan := {plan with valueType := (first.drop 13).toString}
      if first.startsWith "__argc_suffix=" then ending := (first.drop 14).toString
      if generic && !first.startsWith "__argc_value=" then headers := headers ++ [{value := first : Candidate}]
    else if first.startsWith plan.needle then
      let noSpace := first.endsWith (String.singleton (Char.ofNat 0))
      let value := ((if noSpace then (first.dropEnd 1).toString else first) ++ ending)
      let c2 := cols[1]?.getD ""
      let colored := c2.startsWith "/color:"
      let cs : Candidate := {
        value := value
        desc := String.intercalate "\t" (cols.drop (if colored then 2 else 1))
        space := !noSpace && !plan.delimNoSpace
        color := if colored then (c2.drop 7).toString else "default"
      }
      if !(plan.candidates.any (fun c => c.value == value)) then
        plan := {plan with candidates := plan.candidates ++ [cs]}
  return {plan with candidates := headers ++ plan.candidates}

def complete (cfg : Config) (s : Script) (sh : String) (words : List String) (env : Env) : Job :=
  let p := plan s words
  let finish := fun plan' => Job.ask (.queryDirectory (renderIO plan' sh env)) (fun value => output value)
  if p.fnName.isEmpty then finish p else
    let e := [("ARGC_COMPGEN","1"),("ARGC_CWORD",p.needle),("ARGC_LAST_ARG",words.getLast?.getD ""),("ARGC_OS","linux")] ++ env
    query cfg s p.fnName words e (fun vs => finish (dynamicPlan p vs (sh == "generic")))

end Argc.Callback
