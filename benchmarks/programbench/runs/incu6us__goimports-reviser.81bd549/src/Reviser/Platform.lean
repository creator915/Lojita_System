import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Reviser.Platform
open LojitaCtx.Posix LojitaCtx.Io

abbrev Sys := FreeSys CoreCaps

def hIo   : .fdIoCap   ∈ CoreCaps := .head _
def hFs   : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet  : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""
def args : Sys (List String) := do
  let .ok a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return []
  return a.map str

def cwd : Sys String := do
  let .ok dir ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs | return "."
  return str dir

def env : Sys (List (String × String)) := do
  let .ok e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv | return []
  return e.map fun (k,v) => (str k, str v)

def stat (p : String) (follow := true) : Sys (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b p) follow))).toSys hFs

def clock : Sys Nat := do
  let .ok n ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock | return 0
  return n

def closeFd (fd : Fd) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

/-- Run bounded buffered operations, preserving short reads/writes. -/
def runSteps {S A : Type} (p : PosixMachine CoreCaps S A) (fallback : A) (s : S) : Nat → Sys A
  | 0 => pure fallback
  | n+1 => do
    match ← p.step s with
    | .inl s' => runSteps p fallback s' n
    | .inr x => return x

def buffered {S A : Type} (p : PosixMachine CoreCaps S (Ret A)) : Sys (Ret A) :=
  runSteps p (.err .EIO) p.init 1000000

def put (fd : Fd) (s : String) : Sys Unit := do
  if s.isEmpty then return
  let _ ← buffered ((writeAll hIo {fd, remaining := b s}).map Prod.fst)
  return ()

def readFd (fd : Fd) : Sys (Ret Bytes) :=
  buffered ((readAll hIo {fd}).map Prod.fst)

def read (p : String) : Sys (Ret Bytes) := buffered (FsLib.readFileAll hIo hFs (b p))
def write (p s : String) : Sys (Ret Unit) := buffered (FsLib.writeFileTrunc hIo hFs (b p) (b s))
def listDir (p : String) : Sys (Ret (List DirEntry)) := buffered (FsLib.readDir hIo hFs (b p))

end Reviser.Platform
