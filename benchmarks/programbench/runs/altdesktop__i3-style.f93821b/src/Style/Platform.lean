import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Style.Platform
open LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def stringOf (b : Bytes) := (String.fromUTF8? b.toByteArray).getD "�"

structure Inputs where
  args : List String
  exe : String
  home : String
  searchPath : List String
  tmpDir : String
  colorErrors : Bool

def inputs : FreeSys CoreCaps Inputs := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let p ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let tty ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty
  let vars := match e with | .ok xs => xs | _ => []
  let get := fun (key fallback : String) => ((vars.lookup (bytes key)).map stringOf).getD fallback
  return {
    args := match a with | .ok xs => xs.map stringOf | _ => []
    exe := match p with | .ok s => ((stringOf s).splitOn "/").getLast?.getD "executable" | _ => "executable"
    home := get "HOME" ""
    searchPath := (get "PATH" "/bin:/usr/bin").splitOn ":"
    tmpDir := get "TMPDIR" "/tmp"
    colorErrors := (match tty with | .ok v => v | _ => false) && get "TERM" "" != "dumb"
  }

def pathExists (p : String) : FreeSys CoreCaps Bool := do
  let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes p) true))).toSys hFs
  return match r with | .ok _ => true | _ => false

def osError (e : Errno) : String :=
  let reason := match e with
    | .ENOENT => "No such file or directory" | .EACCES => "Permission denied"
    | .EISDIR => "Is a directory" | .ENOTDIR => "Not a directory"
    | .EINVAL => "Invalid argument" | .EINTR => "Interrupted system call"
    | .EBADF => "Bad file descriptor" | .EROFS => "Read-only file system"
    | .ENOSPC => "No space left on device" | .EPIPE => "Broken pipe"
    | .EEXIST => "File exists" | .ELOOP => "Too many levels of symbolic links"
    | .ENAMETOOLONG => "File name too long" | .EMFILE => "Too many open files"
    | .EPERM => "Operation not permitted" | .EAGAIN => "Resource temporarily unavailable"
    | .ECHILD => "No child processes" | _ => "Input/output error"
  reason ++ " (os error " ++ toString e.code ++ ")"

def findProgram (cmd : String) (ds : List String) (last : Errno := .ENOENT) :
    FreeSys CoreCaps (Ret String) :=
  match ds with
  | [] => pure (.err last)
  | d :: rest => do
    let f := if d.isEmpty then cmd else d ++ "/" ++ cmd
    let stat ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes f) true))).toSys hFs
    match stat with
    | .ok st =>
      let acc ← FreeSys.call (PolyOp.getAttr (.access none (bytes f) 1 true)).toSys hFs
      match acc, st.kind with
      | .ok (), .regular => return .ok f
      | _, _ => findProgram cmd rest .EACCES
    | .err .EACCES => findProgram cmd rest .EACCES
    | _ => findProgram cmd rest last

def closeFd (fd : Fd) := FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

structure ProcessOutput where
  status : ExitStatus
  text : String

def startProcess (ds : List String) (cmd : String) (args : List String) :
    FreeSys CoreCaps (Ret (Fd × Fd)) := do
  let executable ← findProgram cmd ds
  match executable with
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w
  | .ok path =>
    let pipeRes ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    match pipeRes with
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w
    | .ok (r,w) =>
      let nullRes ← FreeSys.call (PolyOp.acquire (.openFile none (bytes "/dev/null") {cloexec := true} 0)).toSys hFs
      match nullRes with
      | .ok n =>
        let spec : SpawnSpec := { program := bytes path, argv := (cmd :: args).map bytes,
                                  fdMap := [(n,0), (w,1), (w,2)] }
        let child ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
        let _ ← closeFd n
        let _ ← closeFd w
        match child with
        | .ok c => return .ok (r,c)
        | err => let _ ← closeFd r; return err.map (fun c => (r,c))
      | err =>
        let _ ← closeFd w
        let _ ← closeFd r
        return err.map (fun n => (r,n))

inductive ProcState where
  | spawn
  | reading (r c : Fd) (s : ReadProgress)
  | reap (c : Fd) (output : String)

def process (ds : List String) (cmd : String) (args : List String) :
    PosixMachine CoreCaps ProcState (Ret ProcessOutput) :=
  ⟨.spawn, fun
    | .spawn => do
      match ← startProcess ds cmd args with
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
      | .ok (r,c) => return .inl (.reading r c (.ready {fd := r}))
    | .reading r c s => do
      match ← (readAll hIo {fd := r}).step s with
      | .inl next => return .inl (.reading r c next)
      | .inr (value,_) =>
        let _ ← closeFd r
        return .inl (.reap c (match value with | .ok b => stringOf b | _ => ""))
    | .reap c output => do
      match ← FreeSys.call (PolyOp.observe (.childReap c false)).toSys hProc with
      | .ok (some v) =>
        let _ ← closeFd c
        return .inr (.ok ⟨v.status,output⟩)
      | .err .EINTR | .ok none => return .inl (.reap c output)
      | .err e => let _ ← closeFd c; return .inr (.err e)
      | .wouldBlock _ => return .inl (.reap c output)⟩

end Style.Platform
