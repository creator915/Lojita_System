import CapsLog.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace CapsLog.Runtime
open CapsLog.Types LojitaCtx.Posix LojitaCtx.Io

-- A state-hidden machine. The continuation's state family is indexed by the
-- actual value returned; the runner never needs an untyped effect or cast.
structure Work (α : Type) where
  State : Type
  machine : PosixMachine CoreCaps State α

def liftMachine {S α : Type} (m : PosixMachine CoreCaps S α) : Work α := ⟨S, m⟩

def bindWork {α β : Type} (p : Work α) (f : α → Work β) : Work β :=
  let Next := (a : α) × ((f a).State × ((f a).State → FreeSys CoreCaps ((f a).State ⊕ β)))
  liftMachine (S := p.State ⊕ Next) ⟨Sum.inl p.machine.init, fun
    | .inl s => do
      match ← p.machine.step s with
      | .inl t => return .inl (.inl t)
      | .inr a =>
        let m := (f a).machine
        return .inl (.inr ⟨a, m.init, m.step⟩)
    | .inr ⟨a, t, step⟩ => do
      match ← step t with
      | .inl u => return .inl (.inr ⟨a, u, step⟩)
      | .inr b => return .inr b⟩

def workMonad : Monad Work where
  pure a := liftMachine (PosixMachine.ofFree (.pure a))
  bind := bindWork

def loopWork {S α : Type} (init : S) (body : S → Work (S ⊕ α)) : Work α :=
  let Step (s : S) := (body s).State → FreeSys CoreCaps ((body s).State ⊕ (S ⊕ α))
  let mk (s : S) : (s : S) × ((body s).State × Step s) :=
    let m := (body s).machine
    ⟨s, m.init, m.step⟩
  liftMachine ⟨mk init, fun ⟨s, t, step⟩ => do
    match ← step t with
    | .inl u => return .inl ⟨s, u, step⟩
    | .inr (.inl s') => return .inl (mk s')
    | .inr (.inr a) => return .inr a⟩

abbrev Job := ExceptT String Work

def jobOfWork {α : Type} (w : Work α) : Job α := letI := workMonad; ExceptT.lift w
def jobOfMachine {α S : Type} (m : PosixMachine CoreCaps S α) : Job α :=
  jobOfWork (liftMachine m)

def loopJob {S α : Type} (s : S) (f : S → Job (S ⊕ α)) : Job α := letI := workMonad
  ExceptT.mk <| loopWork s fun t => do
    match ← (f t).run with
    | .error e => return .inr (.error e)
    | .ok (.inl u) => return .inl u
    | .ok (.inr a) => return .inr (.ok a)

def finallyJob {α : Type} (p : Job α) (clean : Job Unit) : Job α := letI := workMonad
  ExceptT.mk do
    let a ← p.run
    let b ← clean.run
    match a,b with
    | .ok _,.error e => return .error e
    | _,_ => return a

def attempt {α : Type} (p : Job α) : Job (Except String α) := jobOfWork p.run

def checkE {α : Type} (r : Except String α) : Job α := letI := workMonad; match r with
  | .ok a => pure a
  | .error e => throw e

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def request {k : OpClass} (op : PolyOp k) (h : op.cap ∈ CoreCaps) : Job (Ret op.Result) :=
  jobOfMachine (PosixMachine.ofFree (FreeSys.call op.toSys h))

def errorText (ctx : String) (e : Errno) : String :=
  ctx ++ ": " ++ (match e with
    | .ENOENT => "No such file or directory"
    | .EACCES => "Permission denied"
    | .EEXIST => "File exists"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .ENOSPC => "No space left on device"
    | .EROFS => "Read-only file system"
    | _ => "OS error " ++ toString e.code)

def insist {α : Type} (ctx : String) (r : Ret α) : Job α := letI := workMonad; match r with
  | .err e => throw (errorText ctx e)
  | .wouldBlock _ => throw (ctx ++ ": would block")
  | .ok a => pure a

def console (fd : Fd) (s : String) : Job Unit := letI := workMonad; do
  let (r, _) ← jobOfMachine (writeAll hIo { fd, remaining := bytes s })
  insist "terminal output" r

def closeFd (fd : Fd) : Job Unit := letI := workMonad; do
  insist "close" (← request (.release (.fd fd)) hIo)

def loadFile (path : String) (nofollow : Bool := true) : Job (Ret Bytes) :=
  jobOfMachine (FsLib.withFd hIo
    (FreeSys.call (PolyOp.acquire (.openFile none (bytes path)
      {cloexec := true, nofollow, nonblock := true} 0)).toSys hFs) fun fd =>
      (readAll hIo {fd}).map Prod.fst)

def readFile (path : String) : Job Bytes := letI := workMonad; do
  insist path (← loadFile path)

def readOpt (path : String) (nofollow : Bool := true) : Job (Option Bytes) := letI := workMonad; do
  match ← loadFile path nofollow with
  | .err .ENOENT => return none
  | r => return some (← insist path r)

def saveFile (path : String) (data : Bytes) : Job Unit := letI := workMonad; do
  insist path (← jobOfMachine (FsLib.writeFileAtomic hIo hFs (bytes path) data 0o600))

def createOnly (path : String) (data : Bytes) : Job Unit := letI := workMonad; do
  let r ← jobOfMachine (FsLib.withFd hIo (FreeSys.call (PolyOp.acquire (.openFile none
    (bytes path) { access := .writeOnly, create := true, excl := true, nofollow := true, cloexec := true }
    0o600)).toSys hFs) fun fd => (writeAll hIo {fd, remaining := data}).map Prod.fst)
  insist path r

def mkdirs (path : String) : Job Unit := letI := workMonad; do
  insist path (← jobOfMachine (FsLib.mkdirP hFs (bytes path) 0o700))

def listDir (path : String) : Job (List DirEntry) := letI := workMonad; do
  insist path (← jobOfMachine (FsLib.readDir hIo hFs (bytes path)))

def remove (path : String) : Job Unit := letI := workMonad; do
  insist path (← request (.mutate (.graph (.unlink none (bytes path) false))) hFs)

def entropy (n : Nat) : Job Bytes := letI := workMonad; do
  let ba ← insist "entropy" (← request (.observe (.entropy n)) hClock)
  if ba.size != n then throw "Could not obtain sufficient entropy"
  return ba.data.toList

abbrev Env := List (String × String)
def getEnv (env : Env) (name : String) (fallback : String := "") : String :=
  ((env.find? (fun p => p.1 == name)).map Prod.snd).getD fallback

end CapsLog.Runtime
