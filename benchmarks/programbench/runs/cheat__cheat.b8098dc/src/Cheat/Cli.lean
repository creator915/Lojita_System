import Cheat.Types
import Cheat.Args
import Cheat.Static
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Cheat.Cli
open LojitaCtx.Posix Cheat.Types Cheat.Args

structure Inputs where
  args : List String
  env : Env
  cwd : String
def getInputs : Act Inputs := do
  let ar ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let ev ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let wd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  return {
    args := match ar with | .ok xs => xs.map str | _ => []
    env := match ev with | .ok xs => xs.map fun (k,v) => (str k,str v) | _ => []
    cwd := match wd with | .ok v => str v | _ => "."
  }
-- Locate Cobra's hidden completion subcommand among leading flags. Value
-- tokens, including ones beginning with a dash, are not command names.
def findCompletion (rev : List String) : List String → Option (List String)
  | [] => none
  | s :: rest =>
    if s == "__complete" || s == "__completeNoDesc" then some (s :: (rev.reverse ++ rest))
    else if s == "--" || s == "-" || !s.startsWith "-" then none
    else
      let takesValue :=
        if s.contains '=' then false
        else if s.startsWith "--" then
          let name := (s.drop 2).toString
          !isBoolFlag name || name == "help"
        else if s.length == 2 then
          match aliases.lookup ((s.drop 1).toString) with
          | some name => !isBoolFlag name || name == "help"
          | none => true
        else false
      if takesValue then match rest with
        | v :: xs => findCompletion (v::s::rev) xs
        | [] => none
      else findCompletion (s::rev) rest

def shellScript (name : String) : Reply :=
  match name with
  | "bash" => okMsg Static.bash
  | "zsh" => okMsg Static.zsh
  | "fish" => okMsg Static.fish
  | "powershell" => okMsg Static.powershell
  | _ => failMsg ("unsupported shell: " ++ name ++ " (valid: bash, zsh, fish, powershell)")
def parseDispatch (input : Inputs) (init : Env → String → Act Reply) (withCfg : Inputs → Parsed → Act Reply) : Act Reply := do
  match parse input.args with
  | .error msg => return failMsg msg
  | .ok p =>
    if p.opts.help then return okMsg Static.help
    let n := p.opts.args.length
    if n > 1 then return failMsg ("accepts at most 1 arg(s), received " ++ toString n)
    if p.opts.initFlag then return ← init input.env input.cwd
    if p.opts.version then return okMsg "5.1.0\n"
    if p.set.contains "completion" then return shellScript p.opts.completion
    withCfg input p
def flush (r : Reply) : Act UInt32 := do
  putText 1 r.out
  putText 2 r.err
  return r.code

end Cheat.Cli
