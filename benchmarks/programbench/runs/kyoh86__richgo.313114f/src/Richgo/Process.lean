import Richgo.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Richgo.Process

open LojitaCtx.Posix Richgo.Types

/-- The caller owns the readers, if any. Only `finish` consumes the child handle. -/
structure Running where
  child : Fd
  outFd : Option Fd := none
  errFd : Option Fd := none
  deriving Repr, Inhabited, DecidableEq

private abbrev Act (α : Type) := FreeSys CoreCaps α
private def goName := bytes "go"

-- Preserve raw Unix path bytes. Join and lexically clean the component as in
-- Go's filepath.Join(dir, "go"); keep leading ".." only on relative paths.
private def candidate (dir : Bytes) : Bytes := Id.run do
  let absolute := dir.head? == some 47
  let rev := (dir.splitOn 47).foldl (init := ([] : List Bytes)) fun acc part =>
    if part.isEmpty || part == bytes "." then acc
    else if part != bytes ".." then part :: acc
    else match acc with
      | [] => if absolute then [] else [part]
      | last :: rest => if last == part then part :: acc else rest
  let name := rev.foldl (fun tail part => part ++ (47 :: tail)) goName
  return if absolute then 47 :: name else name

private def allowRelative (env : Environment) : Bool :=
  ((value env "GODEBUG").splitOn 44).foldl (init := false) fun old setting =>
    if (bytes "execerrdot=").isPrefixOf setting then setting == bytes "execerrdot=0" else old

-- FreeSys is finite. Retry interrupted observations, never a close or spawn.
private def retryIntr {α : Type} (act : Act (Ret α)) : Nat → Act (Ret α)
  | 0 => act
  | n+1 => do
    match ← act with
    | .err .EINTR => retryIntr act n
    | r => return r

private def executable (p : Bytes) : Act Bool := do
  let stat := FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs
  let .ok st ← retryIntr stat 16 | return false
  if st.kind = .directory then return false
  let access := FreeSys.call (PolyOp.getAttr (.access none p 1 true)).toSys hFs
  match ← retryIntr access 16 with
  | .ok () => return true
  | .err .ENOSYS | .err .EPERM => return st.mode &&& 0o111 != 0
  | _ => return false

private def findGo (relativeOK : Bool) : List Bytes → Act (Except String Bytes)
  | [] => pure (.error "exec: \"go\": executable file not found in $PATH")
  | dir :: more => do
    let p := candidate dir
    if ← executable p then
      if p.head? == some 47 || relativeOK then return .ok p
      return .error "exec: \"go\": cannot run executable found relative to current directory"
    findGo relativeOK more

private def errnoText (e : Errno) : String :=
  match e.code with
  | 1 => "operation not permitted" | 2 => "no such file or directory"
  | 3 => "no such process" | 4 => "interrupted system call" | 5 => "input/output error"
  | 6 => "no such device or address" | 7 => "argument list too long" | 8 => "exec format error"
  | 9 => "bad file descriptor" | 10 => "no child processes"
  | 11 => "resource temporarily unavailable" | 12 => "cannot allocate memory"
  | 13 => "permission denied" | 14 => "bad address" | 16 => "device or resource busy"
  | 17 => "file exists" | 19 => "no such device" | 20 => "not a directory"
  | 21 => "is a directory" | 22 => "invalid argument" | 23 => "too many open files in system"
  | 24 => "too many open files" | 26 => "text file busy" | 28 => "no space left on device"
  | 30 => "read-only file system" | 32 => "broken pipe" | 36 => "file name too long"
  | 38 => "function not implemented" | 40 => "too many levels of symbolic links"
  | 80 => "accessing a corrupted shared library" | 95 => "operation not supported"
  | n => "errno " ++ toString n

private def result {α : Type} (op : String) : Ret α → Except String α
  | .ok x => .ok x
  | .err e => .error (op ++ ": " ++ errnoText e)
  | .wouldBlock _ => .error (op ++ ": " ++ errnoText .EAGAIN)

private def showPath (p : Bytes) : String :=
  match String.fromUTF8? p.toByteArray with
  | some s => s
  | none => p.foldl (init := "") fun s b =>
    if b >= 32 && b < 127 then s.push (Char.ofNat b.toNat)
    else ((s ++ "\\x").push (b.toNat / 16).digitChar).push (b.toNat % 16).digitChar

private def spawn (path : Bytes) (args : List Bytes) (outTo errTo : Fd) :
    Act (Except String Fd) := do
  let spec : SpawnSpec := {
    program := path, argv := goName :: args, envOverride := none, cwd := none
    fdMap := [(0, 0), (outTo, 1), (errTo, 2)], newProcessGroup := false }
  let r ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  return result ("fork/exec " ++ showPath path) r

private def closeFd (fd : Fd) : Act Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

-- Blocking writers for the child. The parent can poll the two readers and
-- read one chunk per ready descriptor. Original pipe fds are close-on-exec.
private def pipe : Act (Except String (Fd × Fd)) := do
  let r ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
  return result "pipe2" r

private def captured (path : Bytes) (args : List Bytes) : Act (Except String Running) := do
  match ← pipe with
  | .error e => return .error e
  | .ok (outR, outW) =>
    match ← pipe with
    | .error e =>
      closeFd outW
      closeFd outR
      return .error e
    | .ok (errR, errW) =>
      let child ← spawn path args outW errW
      closeFd outW
      closeFd errW
      match child with
      | .ok c => return .ok ⟨c, some outR, some errR⟩
      | .error e =>
        closeFd outR
        closeFd errR
        return .error e

/-- Launch go directly. The wrapper dispatches testfilter locally; it needs no child. -/
def start (env : Environment) (args : List Bytes) (capture : Bool) :
    FreeSys CoreCaps (Except String Running) := do
  if args.head? == some (bytes "testfilter") then return .error "testfilter runs locally"
  let path := value env "PATH"
  let dirs := if path.isEmpty then [] else path.splitOn 58
  match ← findGo (allowRelative env) dirs with
  | .error e => return .error e
  | .ok p =>
    if capture then captured p args
    else return (← spawn p args 1 2).map fun fd => { child := fd }

/-- Blocking wait with unbounded EINTR retries in separate machine rounds.
    The parent's readers have already been closed by its drain loop. -/
def finish (proc : Running) : PosixMachine CoreCaps Unit UInt32 :=
  let done := fun (code : UInt32) => do
    closeFd proc.child
    return (Sum.inr code : Unit ⊕ UInt32)
  ⟨(), fun _ => do
    let r : Ret (Option ChildReap) ← FreeSys.call
      (PolyOp.observe (.childReap proc.child false)).toSys hProc
    match r with
    | .ok (some {status := .exited c, ..}) => done (UInt32.ofNat c)
    | .ok (some {status := .signaled s, ..}) => done (UInt32.ofNat (128+s))
    | .err .EINTR => return .inl ()
    | .ok none | .wouldBlock _ =>
      match ← FreeSys.call (PolyOp.await (.poll [⟨proc.child, 1⟩] none false)).toSys hIo with
      | .ok _ | .err .EINTR | .wouldBlock _ => return .inl ()
      | .err _ => done 1
    | .err _ => done 1⟩

end Richgo.Process
