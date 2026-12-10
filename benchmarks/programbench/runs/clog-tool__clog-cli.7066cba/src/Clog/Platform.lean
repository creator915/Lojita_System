import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Clog.Platform
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""
def closeFd (f : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd f)).toSys hIo
  return ()

def startGit (args : List String) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  let .ok (r, w) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | return none
  let .ok nul ← FreeSys.call (PolyOp.acquire (.openFile none (bytes "/dev/null")
      { access := .readWrite, cloexec := true } 0)).toSys hFs
    | closeFd r; closeFd w; return none
  let process : SpawnSpec := {
    program := bytes "/usr/bin/git", argv := (("git" :: "--no-pager" :: args).map bytes)
    fdMap := [(nul, 0), (w, 1), (nul, 2)], newProcessGroup := false
  }
  let ch ← FreeSys.call (PolyOp.acquire (.spawnChild process)).toSys hProc
  closeFd nul
  closeFd w
  match ch with
  | .ok child => return some (child, r)
  | _ => closeFd r; return none

-- Git's fields are NUL-delimited, so even a long history with no commit
-- bodies may be a single "line". Accumulate whole packed reads, not lines.
def readPacked (fd : Fd) : PosixMachine CoreCaps (List ByteArray) (Ret ByteArray) where
  init := []
  step rev := do
    match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
    | .ok data =>
      if data.isEmpty then return .inr (.ok (rev.reverse.foldl (· ++ ·) ByteArray.empty))
      return .inl (data :: rev)
    | .err .EINTR => return .inl rev
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)

def childOk (fd : Fd) : PosixMachine CoreCaps Unit Bool where
  init := ()
  step _ := do
    match ← FreeSys.call (PolyOp.observe (.childReap fd false)).toSys hProc with
    | .ok (some {status := .exited 0, ..}) => return .inr true
    | .err .EINTR => return .inl ()
    | _ => return .inr false

def git (args : List String) :=
  (PosixMachine.ofFree (startGit args)).bind fun
    | none => PosixMachine.doneOr (.inl (none : Option String))
    | some (child, r) => PosixMachine.doneOr <| .inr <|
      (readPacked r).bind fun result =>
        (PosixMachine.ofFree (closeFd r)).andThen <| (childOk child).bind fun ok =>
          (PosixMachine.ofFree (closeFd child)).map fun _ =>
            match result with
            | .ok data => if ok then String.fromUTF8? data else none
            | _ => none

def readText (path : String) :=
  let acquire := FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {cloexec := true} 0)).toSys hFs
  (FsLib.withFd hIo acquire readPacked).map fun
    | .ok data => String.fromUTF8? data
    | _ => none

def arguments : FreeSys CoreCaps (List String) := do
  let r ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  match r with
  | .ok xs => return xs.map string
  | _ => return []

end Clog.Platform
