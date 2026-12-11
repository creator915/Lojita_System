import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Xq.Pager
open LojitaCtx.Posix LojitaCtx.Io

def fdCap : .fdIoCap ∈ CoreCaps := .head _
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def procCap : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def b (s : String) : Bytes := s.toUTF8.data.toList

inductive State where
  | launch (data : Bytes)
  | write (dst : Fd) (child : Option Fd) (s : WriteProgress)

def close (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys fdCap
  return ()

def writer (bs : Bytes) (out : Fd) (child : Option Fd) : State :=
  .write out child (.ready {fd := out,remaining := bs})

def start (data : Bytes) : FreeSys CoreCaps State := do
  let .ok (rd,wr) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys fdCap
    | return writer data 1 none
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap
  let env := match env with | .ok kvs => kvs | _ => []
  let keep := ["LANG","TERM","LANGUAGE","LC_ALL","LC_CTYPE","LC_MESSAGES","COLUMNS","LINES"].map b
  let vars := env.filter (fun (k,_) => keep.contains k)
  let spec : SpawnSpec := {
    program := b "/usr/bin/less"
    argv := [b "less",b "-FRX"]
    newProcessGroup := false
    fdMap := [(rd,0),(1,1),(2,2)]
    envOverride := some ((b "LESSSECURE",b "1")::(b "LESSHISTFILE",b "-")::vars)
  }
  let ch ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys procCap
  close rd
  match ch with
  | .ok id => return writer data wr (some id)
  | _ =>
    close wr
    return writer data 1 none

def step : State → FreeSys CoreCaps (State ⊕ UInt32)
  | .launch bs => do return .inl (← start bs)
  | .write fd child s => do
    match ← (writeAll fdCap {fd, remaining := []}).step s with
    | .inl next => return .inl (.write fd child next)
    | .inr (r,_) =>
      match child with
      | none => return .inr (match r with | .ok () => 0 | _ => 1)
      | some id =>
        close fd
        let _ ← FreeSys.call (PolyOp.observe (.childReap id false)).toSys procCap
        close id
        return .inr 0

end Xq.Pager
