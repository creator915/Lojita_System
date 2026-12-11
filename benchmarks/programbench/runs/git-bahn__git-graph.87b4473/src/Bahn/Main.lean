import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Bahn.Types
import Bahn.Host
import Bahn.Setup
import Bahn.Repo
import Bahn.Graph
import Bahn.Format
import Bahn.Diagram
import Bahn.Svg
namespace Bahn.Main
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Bahn.Types

def tick : FreeSys CoreCaps Nat := do
  let t : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys Bahn.Host.hClock
  match t with
  | .ok n => return n
  | _ => return 0

def ms (t : Nat) : String :=
  let tenths := (t+50000)/100000
  toString (tenths / 10) ++ "." ++ toString (tenths % 10)

def showHistory (req : Bahn.Setup.Request) (h : History) : FreeSys CoreCaps Output := do
  let start ← tick
  let g := Bahn.Graph.layout req.model h
  let built ← tick
  if let some l := g.lanes.find? (·.color >= 256) then
    return failure ("Color " ++ l.termName ++ " not found")
  let info : Ret SysInfo ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys Bahn.Host.hEnv
  let pid := match info with | .ok v => v.pid | _ => 1
  let o := req.opts
  let result : Output := if o.svg then {out := Bahn.Svg.render g o.debug}
    else Bahn.Diagram.render g o req.wrap req.colors req.now pid
  if !o.debug then return result
  let finish ← tick
  let stats := "Graph construction: " ++ ms (built-start) ++ " ms, printing: " ++ ms (finish-built) ++
    " ms (" ++ toString g.history.commits.size ++ " commits)\n"
  return {result with err := Bahn.Graph.diagnostics g ++ stats ++ result.err}

def app :=
  (Bahn.Setup.setup.bind fun res =>
    PosixMachine.doneOr (A := Output) <| match res with
      | .error e => .inl e
      | .ok req => .inr <| (Bahn.Repo.read req).bind fun
        | .error e => PosixMachine.ofFree (pure e)
        | .ok hist => PosixMachine.ofFree (showHistory req hist)).bind Bahn.Host.emit

end Bahn.Main
