import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Bat.Types
import Bat.Driver
import Bat.Cli
import Bat.Git
namespace Bat.Pager
open LojitaCtx.Posix Bat.Types Bat.Cli Bat.Driver

def requested (ctx : Context) (b : Batch) :=
  let os := b.st.cfg.opts
  let paging := getOpt os "paging" "auto"
  !has os "no-paging" && (vals os "plain").length < 2 &&
    (paging == "always" || (paging == "auto" && ctx.terminal.isSome))

def command (ctx : Context) (os : Options) : List String :=
  let explicit := getOpt os "pager" (getOpt ctx.env "PAGER" "less")
  match tokenize explicit with
  | .ok [s] =>
    if s == "less" || s.endsWith "/less" then
      [s,"-R","-F"] ++ if getOpt os "wrap" == "never" || has os "chop-long-lines" then ["-S"] else []
    else [s]
  | .ok args => args
  | _ => []

def launch (ctx : Context) (b : Batch) : FreeSys CoreCaps (Batch × String) := do
  if !requested ctx b then return (b,"")
  let args := command ctx b.st.cfg.opts
  let program :: _ := args | return (b,"")
  if program == "cat" && args.length == 1 then return (b,"")
  if program == "builtin" && ctx.terminal.isNone then return ({b with files := []},"")
  let prog := if program == "builtin" then "less" else program
  let path := if prog.contains '/' then prog else "/usr/bin/" ++ prog
  let notFound := warn ("Pager '" ++ program ++ "' not found, outputting to stdout instead")
  -- Only a direct pager or stream filter; never pass commands through a shell.
  unless ["less","more","cat","head","tail","wc","tr","nl","tac","rev","fold","false","true","tee","sort","uniq"].contains
      ((prog.splitOn "/").getLast?.getD "") do return (b,notFound)
  let .ok _ ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) true))).toSys Bat.Git.hFs
    | return (b,notFound)
  let .ok (w,r) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys Bat.Git.hNet
    | return (b,"")
  let spec : SpawnSpec := {
    program := bytes path
    argv := args.map bytes
    fdMap := [(r,0),(1,1),(2,2)]
    newProcessGroup := false }
  let got ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys Bat.Git.hProc
  Bat.Git.close r
  match got with
  | .ok child => return ({b with pager := some (child,w)},"")
  | _ => Bat.Git.close w; return (b,notFound)

def finish (b : Batch) : FreeSys CoreCaps Unit := do
  if let some (child,w) := b.pager then
    Bat.Git.close w
    Bat.Git.reap child

end Bat.Pager
