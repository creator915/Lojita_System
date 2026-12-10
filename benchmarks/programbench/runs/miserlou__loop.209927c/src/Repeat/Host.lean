import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import Repeat.Types
namespace Repeat.Host
open LojitaCtx.Posix Repeat.Types

abbrev Sys := FreeSys CoreCaps
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def decode (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""
def absolute (cwd path : String) : String :=
  if path.startsWith "/" || path.isEmpty then path
  else if cwd.endsWith "/" then cwd ++ path else cwd ++ "/" ++ path

def lookup (env : Env) (key : String) : Option String :=
  (env.find? fun kv => kv.1 == key).map Prod.snd

def setVar (env : Env) (key value : String) : Env :=
  (key, value) :: env.filter (fun p => p.1 != key)

def clock (real : Bool := false) : Sys Nat := do
  let r ← if real then FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
           else FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock
  return match r with | .ok n => n | _ => 0

def sleepNs (ns : Nat) : Sys Unit := do
  if ns > 0 then
    let _ ← FreeSys.call (PolyOp.await (.sleep ns)).toSys hClock
    pure ()

def release (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  pure ()

def openPath (p : String) (fl : OpenFlags := {}) (mode := 0o666) : Sys (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (bytes p) {fl with cloexec := true} mode)).toSys hFs

def rewindFd (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.setAttr (.seek fd 0 .set)).toSys hIo
  pure ()

def clearFd (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.setAttr (.truncate fd 0)).toSys hFs
  rewindFd fd

-- Only an exclusive, mode-0600 descriptor survives acquisition. The directory
-- entry is removed before the descriptor is used for any command's output.
def privateFile : Sys (Option Fd) := do
  let .ok nonce ← FreeSys.call (PolyOp.observe (.entropy 16)).toSys hClock | return none
  let tag := String.intercalate "-" (nonce.data.toList.map (fun x => toString x.toNat))
  let p := bytes ("/tmp/loop-" ++ tag)
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none p
      {access := .readWrite, create := true, excl := true, nofollow := true, cloexec := true} 0o600)).toSys hFs
    | return none
  let r ← FreeSys.call (PolyOp.mutate (.graph (.unlink none p false))).toSys hFs
  match r with
  | .ok () => return some fd
  | _ => release fd; return none

private def putAux (fd : Fd) : Nat → Bytes → Sys Unit
  | 0, _ | _, [] => pure ()
  | n+1, bs => do
    let res : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd bs.toByteArray none)).toSys hIo
    match res with
    | .ok m => if m > 0 && m < bs.length then putAux fd n (bs.drop m) else pure ()
    | .err .EINTR => putAux fd n bs
    | _ => pure ()

def putBytes (fd : Fd) (bs : ByteArray) : Sys Unit :=
  putAux fd (bs.size + 32) bs.data.toList

def put (fd : Fd) (s : String) : Sys Unit :=
  let bs := bytes s
  putAux fd (bs.length + 32) bs

private def readAux (fd : Fd) : Nat → Nat → List Bytes → Sys Bytes
  | 0, _, acc | _, 0, acc => pure acc.reverse.flatten
  | n+1, remaining, acc => do
    match ← FreeSys.call (PolyOp.observe (.stream fd (min remaining 65536) none)).toSys hIo with
    | .ok ba =>
      if ba.isEmpty then return acc.reverse.flatten
      else readAux fd n (remaining - ba.size) (ba.data.toList :: acc)
    | .err .EINTR => readAux fd n remaining acc
    | _ => return acc.reverse.flatten

def contents (fd : Fd) : Sys Bytes := do
  rewindFd fd
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo | return []
  readAux fd (st.size+32) st.size []

def environ : Sys Env := do
  let .ok e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return []
  return e.map fun (k,v) => (decode k,decode v)

def pwd : Sys String := do
  let .ok cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs | return "."
  return decode cwd

def pid : Sys Nat := do
  let .ok si ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv | return 1
  return si.pid

def lines (s : String) : List String :=
  let parts := s.splitOn "\n"
  match parts.reverse with
  | [] => []
  | final :: preceding =>
    (preceding.reverse.map fun l => if l.endsWith "\r" then (l.dropEnd 1).toString else l) ++
      (if final.isEmpty then [] else [final])

end Repeat.Host
