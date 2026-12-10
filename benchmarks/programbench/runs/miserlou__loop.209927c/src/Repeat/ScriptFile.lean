import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Repeat.Types
import Repeat.Host
namespace Repeat.ScriptFile
open LojitaCtx.Posix Repeat.Types Repeat.Host

def shellName (name : String) : Bool :=
  ["sh","dash","bash","ash","ksh","zsh"].contains ((name.splitOn "/").getLastD name)

private def paths (env : Env) (name : String) : List String :=
  if name.contains '/' then [name] else
    ((lookup env "PATH").getD "/bin:/usr/bin" |>.splitOn ":").map fun d =>
      absolute (if d.isEmpty then "." else d) name

private def executable (cwd path : String) : Sys Bool := do
  let p := bytes (absolute cwd path)
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs | return false
  if st.kind != .regular then return false
  let r ← FreeSys.call (PolyOp.getAttr (.access none p 1 true)).toSys hFs
  return match r with | .ok () => true | _ => false

private def firstPath (cwd : String) : List String → Sys (Option String)
  | [] => pure none
  | p::ps => do if ← executable cwd p then return some p else firstPath cwd ps

-- Identify shell scripts before direct executable dispatch. Read a short
-- prefix for classification and only materialize text when we interpret it.
def load (cwd : String) (env : Env) (name : String) : Sys (Option (String × String × List String)) := do
  let some path ← firstPath cwd (paths env name) | return none
  let .ok fd ← openPath (absolute cwd path) | return none
  let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 256 none)).toSys hIo
  let .ok ba := r | release fd; return none
  let bs := ba.data.toList
  let mut flags : List String := []
  if bs.take 2 == [35,33] then
    let line := (decode ((bs.drop 2).takeWhile (· != 10))).replace "\t" " "
    let tokens := (line.splitOn " ").filter (fun (x : String) => !x.isEmpty)
    let tokens := if (tokens.headD "").endsWith "/env" then (tokens.drop 1).dropWhile (· == "-S") else tokens
    if !shellName (tokens.headD "") then release fd; return none
    flags := tokens.drop 1
  else if bs.contains 0 || bs.take 4 == [127,69,76,70] || (String.fromUTF8? ba).isNone then
    release fd
    return none
  let body ← contents fd
  release fd
  return (String.fromUTF8? body.toByteArray).map (fun s => (path,s,flags))

end Repeat.ScriptFile
