import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
import Arena.Types
namespace Arena.Sys
open LojitaCtx.Posix LojitaCtx.Oracle Arena.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

abbrev Action := FreeSys CoreCaps

def args : Action (List String) := do
  let .ok xs ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return []
  return xs.map stringOf

def clock (wall : Bool := false) : Action Nat := do
  let .ok n ← (if wall then FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
                  else FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock : Action (Ret Nat)) | return 0
  return n

def close (fd : Fd) : Action Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def sendAux (fd : Fd) (b : ByteArray) (off : Nat) : Nat → Action Bool
  | 0 => pure false
  | n + 1 => do
    if off >= b.size then return true
    let chunk := if off == 0 then b else b.extract off b.size
    match ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo with
    | .ok k =>
      let k : Nat := k
      if k == 0 then return false
      if off + k >= b.size then return true
      sendAux fd b (off+k) n
    | .err .EINTR => sendAux fd b off n
    | _ => return false

def send (fd : Fd) (s : String) : Action Unit := do
  let _ ← sendAux fd s.toUTF8 0 (s.utf8ByteSize+1)
  return ()

def say (s : String) : Action Unit := send 1 s

def fileOut (path data : String) : Action Bool := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path)
    {access := .writeOnly, create := true, trunc := true, cloexec := true} 0o666)).toSys hFs
    | return false
  let ok ← sendAux fd data.toUTF8 0 (data.utf8ByteSize+1)
  close fd
  return ok

end Arena.Sys
