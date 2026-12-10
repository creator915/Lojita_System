import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace CapsLog.Effects
open LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def asText (b : Bytes) := (String.fromUTF8? b.toByteArray).getD ""
def joinPath (dir name : String) : String :=
  if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name
def envVar (env : List (Bytes × Bytes)) (key : String) : Option String :=
  (env.lookup (bytes key)).bind fun b => String.fromUTF8? b.toByteArray

inductive Op where
  | kernel (op : SysOp) (allowed : op.cap ∈ CoreCaps)
  | read (path : String) (noFollow : Bool)
  | list (path : String)
  | save (path : String) (data : Bytes)
  | create (path : String) (data : Bytes)
  | mkdirs (path : String)
  | output (fd : Fd) (data : Bytes)

def Reply : Op → Type
  | .kernel o _ => Ret o.Result
  | .read .. => Ret Bytes
  | .list .. => Ret (List DirEntry)
  | .save .. | .create .. | .mkdirs .. | .output .. => Ret Unit

def Local : Op → Type
  | .kernel .. | .mkdirs .. => Unit
  | .read .. => Option (Fd × ReadProgress)
  | .list .. => Option (Fd × List DirEntry)
  | .save .. => FsLib.AtomicState
  | .create .. => Option (Fd × WriteProgress)
  | .output .. => WriteProgress

def openRegular (p : String) (noFollow : Bool) : FreeSys CoreCaps (Ret Fd) := do
  let result ← FreeSys.call (PolyOp.acquire (.openFile none (bytes p)
      {nofollow := noFollow, nonblock := true, cloexec := true} 0)).toSys hFs
  match result with
  | .ok fd =>
    let attrs ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
    match attrs with
    | .ok st =>
      if st.kind == .regular then return .ok fd
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return .err (if st.kind == .directory then .EISDIR else .EINVAL)
    | .err e =>
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return .err e
    | .wouldBlock w =>
      let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
      return .wouldBlock w
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w

def execute : (o : Op) → PosixMachine CoreCaps (Local o) (Reply o)
  | .kernel o h => PosixMachine.ofFree (FreeSys.call o h)
  | .read p noFollow => FsLib.withFd hIo (openRegular p noFollow) fun fd =>
        (readAll hIo {fd}).map Prod.fst
  | .list p => FsLib.readDir hIo hFs (bytes p)
  | .save p b => FsLib.writeFileAtomic hIo hFs (bytes p) b 0o600
  | .create p b => FsLib.withFd hIo
      (FreeSys.call (PolyOp.acquire (.openFile none (bytes p)
        {access := .writeOnly, create := true, excl := true, nofollow := true, cloexec := true} 0o600)).toSys hFs) fun fd =>
        (writeAll hIo {fd, remaining := b}).map Prod.fst
  | .mkdirs p => FsLib.mkdirP hFs (bytes p) 0o700
  | .output fd b => (writeAll hIo {fd, remaining := b}).map Prod.fst

inductive Script (α : Type) where
  | done (x : α)
  | ask (o : Op) (k : Reply o → Script α)

def Script.chain (p : Script α) (f : α → Script β) : Script β :=
  match p with
  | .done a => f a
  | .ask o k => .ask o fun x => (k x).chain f

def scriptMonad : Monad Script where
  pure := Script.done
  bind := Script.chain

def issue (o : Op) : Script (Reply o) := .ask o .done
def call (o : PolyOp c) (h : o.cap ∈ CoreCaps) : Script (Ret o.Result) :=
  issue (.kernel o.toSys h)

def free : FreeSys CoreCaps α → Script α
  | .pure x => .done x
  | .step o h k => .ask (.kernel o h) fun r => free (k r)

inductive Thread (α : Type) where
  | ready (job : Script α)
  | waiting (o : Op) (s : Local o) (k : Reply o → Script α)

/-- Run a finite action script each round; unbounded UI iteration is a state transition, not recursion. -/
def drive (initial : Script (σ ⊕ α)) (resume : σ → Script (σ ⊕ α)) :
    PosixMachine CoreCaps (Thread (σ ⊕ α)) α where
  init := .ready initial
  step
    | .ready (.done (.inl s)) => pure (.inl (.ready (resume s)))
    | .ready (.done (.inr a)) => pure (.inr a)
    | .ready (.ask o k) => pure (.inl (.waiting o (execute o).init k))
    | .waiting o s k => do
       match ← (execute o).step s with
       | .inl next => return .inl (.waiting o next k)
       | .inr r => return .inl (.ready (k r))

abbrev Journal := ExceptT String Script

def liftS (p : Script α) : Journal α := letI := scriptMonad; ExceptT.mk do return .ok (← p)
def check (r : Except String α) : Journal α :=
  letI := scriptMonad
  match r with
  | .ok a => pure a
  | .error m => throw m

def errnoText : Errno → String
  | .ENOENT => "No such file or directory"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .EACCES => "Permission denied"
  | .EPERM => "Operation not permitted"
  | .ENOSPC => "No space left on device"
  | .EROFS => "Read-only file system"
  | .EEXIST => "File exists"
  | .ELOOP => "Symbolic link not followed"
  | .EINVAL => "Invalid argument"
  | .ENOTEMPTY => "Directory not empty"
  | e => "operating system error " ++ toString e.code

def checked (what : String) (r : Ret α) : Journal α :=
  letI := scriptMonad
  match r with
  | .ok x => pure x
  | .err e => throw (what ++ ": " ++ errnoText e)
  | .wouldBlock _ => throw (what ++ ": temporarily unavailable")

def need (what : String) (job : Script (Ret α)) : Journal α := letI := scriptMonad; do
  checked what (← liftS job)

def emit (fd : Fd) (s : String) : Journal Unit := need "terminal write" (issue (.output fd (bytes s)))

def read (p : String) (noFollow := true) : Journal Bytes := need p (issue (.read p noFollow))
def directory (p : String) : Journal (List DirEntry) := need p (issue (.list p))
def save (p : String) (data : Bytes) : Journal Unit := need p (issue (.save p data))
def create (p : String) (data : Bytes) : Journal Unit := need p (issue (.create p data))
def mkdirs (p : String) : Journal Unit := need p (issue (.mkdirs p))
def unlink (p : String) (isDir := false) : Journal Unit :=
  need p (call (.mutate (.graph (.unlink none (bytes p) isDir))) hFs)
def entropy (n : Nat) : Journal Bytes := letI := scriptMonad; do
  let b ← need "entropy" (call (.observe (.entropy n)) hClock)
  if b.size != n then throw "short read from the system random number generator"
  return b.data.toList

def safeName (s : String) : Bool :=
  !s.isEmpty && s != "." && s != ".." && !s.contains '/' &&
     s.toList.all (fun c => c.toNat >= 32 && c.toNat != 127)

end CapsLog.Effects
