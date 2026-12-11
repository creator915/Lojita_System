import LojitaCtx.Posix.Program
import Mill.Types
import Mill.Cli
import Mill.Engine
import Mill.Runtime
import Mill.Aux
namespace Mill.Main
open LojitaCtx.Posix Mill.Types Mill.Cli Mill.Engine Mill.Runtime

def rcPaths (args : List String) (env : Opts) : List String :=
  if args.contains "--norc" then [] else
  match env.lookup "MLRRC" with
  | some "__none__" => []
  | some f => [f]
  | none => ((env.lookup "HOME").toList.map (· ++ "/.mlrrc")) ++ [".mlrrc"]
def flagsFrom (s : String) : List String := (s.splitOn "\n").flatMap fun line =>
  let t := line.trimAscii.toString
  if t == "" || t.startsWith "#" then [] else
    let t := if t.startsWith "-" then t else "--" ++ t
    ((t.replace "\t" " ").splitOn " ").filter (· != "")
def fileList (p : Plan) (db : Sources) : Plan :=
  let names := db.flatMap fun (_,s) => ((s.getD "").splitOn "\n").filter (· != "")
  {p with files := names ++ p.files}
def scriptPath (args : List String) : List String :=
  match args with
  | k::f::_ => if k == "-s" || k == "--s-no-comment-strip" then [f] else []
  | _ => []

def loadPlan (args : List String) (env : Opts) (rcs : Sources) : Except Result Plan := do
  if let some r := Mill.Aux.makePlan args then return ← r
  let scripts := scriptPath args
  let mut actual := args
  if let f::_ := scripts then
    let some data := readSource rcs f | throw (failMsg ("cannot read " ++ f ++ ": open " ++ f ++ ": no such file or directory"))
    actual := scriptArgs data (args.headD "" == "-s") ++ ["--"] ++ args.drop 2
  let p ← parse ((rcs.drop scripts.length).flatMap (fun (_,s) => flagsFrom (s.getD "")) ++ actual)
  let wantsEnv := args.any (·.contains "ENV[")
  if !wantsEnv then return p
  let vars := env.map fun (k,v) => ("ENV:" ++ k,v)
  return {p with input := {p.input with opts := p.input.opts ++ vars}}
def runPlan (q : Except Result Plan) :=
  let p := q.toOption.getD {}
  let lists := (p.input.opts.filter (·.1 == "--files")).map Prod.snd
  (readFiles lists).bind fun sources =>
    let plan := fileList p sources
    let zipped := (mainFiles plan).filter fun f =>
      plan.input.has "--gzin" || plan.input.has "--zin" || f.endsWith ".gz" || f.endsWith ".gzip"
    let problem := sources.find? (·.2.isNone)
    (readFiles (if q.isOk && problem.isNone then paths plan else []) (plan.cmds.head?.any (·.name == "hex")) zipped).map fun db =>
      if let some (file,_) := problem then ({res := missing file} : Mill.Engine.Answer) else
      match q with
      | .ok _ => execute plan db
      | .error r => ({res := r} : Mill.Engine.Answer)
def app :=
  (PosixMachine.ofFree settings).bind fun (args,env) =>
    ((readFiles (scriptPath args ++ rcPaths args env)).map (loadPlan args env)).bind fun q =>
      (runPlan q).bind fun a => finish a.writes a.res.out a.res.err a.res.code a.binary

end Mill.Main
