import Cheat.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Cheat.Pager
open LojitaCtx.Posix LojitaCtx.Io Cheat.Types

def resolve (env : Env) (cmd : String) : Act (Option String) := do
  if cmd.contains '/' then return some cmd
  for dir in (envVal env "PATH").splitOn ":" do
    let p := joinPath dir cmd
    if let .ok st ← statPath p then
      if st.kind != .directory then
        if let .ok () ← FreeSys.call (PolyOp.getAttr (.access none (bytes p) 1 true)).toSys hFs then return some p
  return none

def close (fd : Fd) : Act Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  pure ()
def errorReply (s : String) := failMsg ("failed to write to pager: " ++ s)
def send (env : Env) (pager : String) (r : Reply) : Act Reply := do
  let args := commandWords pager
  let k :: vs := args | return r
  if r.code != 0 then return r
  let some exe ← resolve env k | return errorReply ("exec: " ++ reprStr k ++ ": executable file not found in $PATH")
  let .ok (reader, writer) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | return errorReply "pipe: input/output error"
  let .ok devnull ← FreeSys.call (PolyOp.acquire (.openFile none (bytes "/dev/null") {access := .writeOnly, cloexec := true} 0)).toSys hFs
    | close reader; close writer; return errorReply "open /dev/null: input/output error"
  let launch ← FreeSys.call (PolyOp.acquire (.spawnChild {
      program := bytes exe, argv := (k::vs).map bytes,
      fdMap := [(reader, 0), (1, 1), (devnull, 2)],
      newProcessGroup := false })).toSys hProc
  close reader
  close devnull
  match launch with
  | .ok child =>
    let wr ← runRet ((writeAll hIo {fd := writer, remaining := bytes r.out}).map Prod.fst)
    close writer
    let result ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc
    close child
    match result with
    | .ok (some {status := .exited 0, ..}) =>
      match wr with
      | .ok _ | .err .EPIPE => return {r with out := ""}
      | .err e => return errorReply ("write |1: " ++ errText e)
      | .wouldBlock _ => return errorReply "write |1: resource temporarily unavailable"
    | .ok (some {status := .exited c, ..}) => return errorReply ("exit status " ++ toString c)
    | _ => return errorReply "pager interrupted"
  | .err e =>
    close writer
    return errorReply ("fork/exec " ++ exe ++ ": " ++ errText e)
  | _ =>
    close writer
    return errorReply ("fork/exec " ++ exe ++ ": input/output error")

end Cheat.Pager
