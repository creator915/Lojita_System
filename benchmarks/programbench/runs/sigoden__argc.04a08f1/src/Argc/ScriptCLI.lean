import Argc.Types
import Argc.Actions
import Argc.Front
import Argc.Store
import Argc.Session
import Argc.Parser
import Argc.Runner
import Argc.Man
import Argc.Callback
import LojitaCtx.Posix.Types
namespace Argc.ScriptCLI

open Argc.Types Argc.Actions Argc.Front LojitaCtx.Posix

structure Backend where
  evaluate : Script → List String → Env → String
  exportText : Script → String
  build : Script → Env → String
  compgen : Config → List String → Job

def evalInRunner (b : Backend) (p src : String) (argv : List String) (env : Env) :=
  if argv.head? == some "___parallel___" then Argc.Session.evalParallel (argv.drop 1) env else
  match Argc.Parser.parse p src with
  | .error msg => "echo 'Error: " ++ msg.replace "'" "'\\''" ++ "'\nexit 1\n"
  | .ok s => b.evaluate s argv env

def scriptMode (b : Backend) (cfg : Config) (key : String) (rest : List String) : Job :=
  let p := rest.head?.getD ""
  let argv := rest.drop 1
  if key == "--argc-compgen" then b.compgen cfg rest
  else if key == "--argc-parallel" then shellPath cfg fun _ =>
    readScript p false fun src => Argc.Runner.runGroups (evalInRunner b) cfg p src argv
  else readScript p (key == "--argc-eval") fun src =>
    if key == "--argc-mangen" && argv.isEmpty then failure "No output dir"
    else if key == "--argc-eval" && argv.head? == some "___parallel___" then
      output (Argc.Session.evalParallel (argv.drop 1) cfg.env)
    else match Argc.Parser.parse p src with
    | .error msg => missingMsg (key == "--argc-eval") msg
    | .ok s =>
      match key with
      | "--argc-eval" => Argc.Session.withEnv cfg s.root (fun e =>
        Argc.Callback.evalOutput cfg b.evaluate s argv e (fun val => output (runnerEvalPrefix cfg p ++ val)))
      | "--argc-export" => output (b.exportText s)
      | "--argc-build" => Argc.Store.built p (b.build s cfg.env) argv.head?
      | "--argc-mangen" => Argc.Store.manPages (argv.head?.getD "") (Argc.Man.pages s)
      | _ => failure "Unknown operation"

def run (b : Backend) (cfg : Config) : Job :=
  dispatch cfg (scriptMode b cfg) (Argc.Runner.runFile (evalInRunner b) cfg)

end Argc.ScriptCLI
