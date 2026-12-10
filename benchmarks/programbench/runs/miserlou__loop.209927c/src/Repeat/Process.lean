import Repeat.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
namespace Repeat.Process
open LojitaCtx.Posix

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def hProc : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def bytes (s : String) : Bytes := s.toUTF8.data.toList

private def joinPath (dir name : String) : String :=
  if dir.isEmpty || dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

-- These paths are relative to the *child's* cwd unless they start with '/'.
-- Empty PATH fields, including a present-but-empty PATH, mean that very cwd.
private def candidates (cmd : String) (env : Repeat.Types.Env) : List String :=
  if cmd.contains '/' then [cmd]
  else
    let path := ((env.find? (fun kv => kv.1 == "PATH")).map Prod.snd).getD "/bin:/usr/bin"
    (path.splitOn ":").map (fun dir => joinPath (if dir.isEmpty then "." else dir) cmd)

-- FreeSys trees are finite. Retry only transient failures, at most this many
-- times per call; blocking waits themselves have no time limit.
private def transientRetries : Nat := 32

private def retryTransient {α : Type} (act : FreeSys CoreCaps (Ret α)) (ready : Option PollReq) :
    Nat → FreeSys CoreCaps (Ret α)
  | 0 => act
  | n+1 => do
    let r ← act
    match r with
    | .err .EINTR => retryTransient act ready n
    | .err .EAGAIN | .wouldBlock _ =>
      match ready with
      | none => return r
      | some req =>
        match ← FreeSys.call (PolyOp.await (.poll [req] none false)).toSys hIo with
        | .err .EINTR => retryTransient act ready n
        | .err e => return .err e
        | _ => retryTransient act ready n
    | _ => return r

private def asExcept {α : Type} : Ret α → Except Errno α
  | .ok a => .ok a
  | .err e => .error e
  | .wouldBlock _ => .error .EAGAIN

-- Follow symlinks and ask for *effective* X_OK; inspecting only the x bits
-- cannot distinguish which permission class applies.
private def checkPath (name : String) (kind : FileKind) (mismatch : Errno) :
    FreeSys CoreCaps (Except Errno Unit) := do
  let p := bytes name
  let stat := FreeSys.call (PolyOp.getAttr (.stat (.atPath none p true))).toSys hFs
  match asExcept (← retryTransient stat none transientRetries) with
  | .error e => return .error e
  | .ok s =>
    if s.kind ≠ kind then return .error mismatch
    let access := FreeSys.call (PolyOp.getAttr (.access none p 1 true)).toSys hFs
    return asExcept (← retryTransient access none transientRetries)

private def trySpawn (cwd : String) (specFor : String → SpawnSpec) (prog : String) :
    FreeSys CoreCaps (Except Errno Fd) := do
  let parentPath := if prog.startsWith "/" then prog else joinPath cwd prog
  match ← checkPath parentPath .regular .EACCES with
  | .error e => return .error e
  | .ok () =>
    -- Do not prepend cwd to the execve path: the child changes into it.
    return asExcept (← FreeSys.call (PolyOp.acquire (.spawnChild (specFor prog))).toSys hProc)

-- Preserve a permission failure across subsequent misses, but allow a later
-- executable to win. A spawn-time error counts even if the checks succeeded.
private def search (attempt : String → FreeSys CoreCaps (Except Errno Fd)) :
    List String → Bool → FreeSys CoreCaps (Except Errno Fd)
  | [], denied => pure (.error (if denied then .EACCES else .ENOENT))
  | prog :: rest, denied => do
    match ← attempt prog with
    | .error .ENOENT | .error .ENOTDIR => search attempt rest denied
    | .error .EACCES | .error .EISDIR => search attempt rest true
    | other => return other

private def reason : Errno → String
  | .ENOENT | .ENOTDIR => "not found"
  | .EACCES | .EISDIR => "Permission denied"
  | .EPERM => "Operation not permitted"
  | .ELOOP => "Too many levels of symbolic links"
  | .ENAMETOOLONG => "File name too long"
  | .EMFILE => "Too many open files"
  | .EBADF => "Bad file descriptor"
  | .EAGAIN => "Resource temporarily unavailable"
  | .EINTR => "Interrupted system call"
  | .EINVAL => "Invalid argument"
  | .EIO => "Input/output error"
  | .other 7 => "Argument list too long"
  | .other 8 => "Exec format error"
  | .other 12 => "Cannot allocate memory"
  | .other 26 => "Text file busy"
  | e => "cannot execute (errno " ++ toString e.code ++ ")"

-- Diagnostic writes are best-effort. Each positive short write consumes at
-- least one byte; the byte count therefore bounds the number of writes needed.
private def writeDiag (fd : Fd) (msg : ByteArray) : Nat → Nat → FreeSys CoreCaps Unit
  | 0, _ => pure ()
  | n+1, off => do
    let chunk := if off == 0 then msg else msg.extract off msg.size
    let put := FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo
    match ← retryTransient put (some { fd := fd, events := 4 }) transientRetries with
    | .ok (k+1) => if off + (k+1) < msg.size then writeDiag fd msg n (off + (k+1)) else pure ()
    | _ => return ()

private def failure (fd : Fd) (name msg : String) (status : Nat) :
    FreeSys CoreCaps (Except Nat Fd) := do
  let line := ("sh: 1: " ++ name ++ ": " ++ msg ++ "\n").toUTF8
  writeDiag fd line line.size 0
  return .error status

private def hasNul (s : String) : Bool := s.contains (Char.ofNat 0)

/-- Start one external command. Borrow all three I/O fds; transfer the owned
    child handle to the caller on success. Empty cwd means inherit. `env` is
    the complete child environment, not a patch to the parent environment. -/
def startMapped (argv : List String) (env : Repeat.Types.Env) (cwd : String) (fin fout ferr : Fd)
    (more : List (Nat × Fd)) :
    FreeSys CoreCaps (Except Nat Fd) := do
  let cmd := argv.headD ""
  if cmd.isEmpty then return ← failure ferr cmd "not found" 127
  if argv.any hasNul || hasNul cwd ||
      env.any (fun (k,v) => k.isEmpty || k.contains '=' || hasNul k || hasNul v) then
    return ← failure ferr cmd "Invalid argument" 126
  if !cwd.isEmpty then
    match ← checkPath cwd .directory .ENOTDIR with
    | .error e => return ← failure ferr cmd ("cannot use working directory " ++ cwd ++ ": " ++ reason e) 126
    | .ok () => pure ()
  let args := argv.map bytes
  let environ := env.map (fun (k,v) => (bytes k, bytes v))
  let specFor := fun path => ({
    program := bytes path, argv := args, envOverride := some environ
    cwd := if cwd.isEmpty then none else some (bytes cwd)
    fdMap := [(fin,0), (fout,1), (ferr,2)] ++ more.map (fun (target,src) => (src,target)), newProcessGroup := false
  } : SpawnSpec)
  match ← search (trySpawn cwd specFor) (candidates cmd env) false with
  | .ok child => return .ok child
  | .error e => failure ferr cmd (reason e) (if e = .ENOENT then 127 else 126)

def start (argv : List String) (env : Repeat.Types.Env) (cwd : String) (fin fout ferr : Fd) :
    FreeSys CoreCaps (Except Nat Fd) :=
  startMapped argv env cwd fin fout ferr []

private def reap (child : Fd) : FreeSys CoreCaps (Ret ChildReap) := do
  match ← FreeSys.call (PolyOp.observe (.childReap child false)).toSys hProc with
  | .ok (some r) => return .ok r
  | .ok none => return .wouldBlock .readable
  | .wouldBlock w => return .wouldBlock w
  | .err e => return .err e

/-- Consume the child handle. A signal yields 128 + signo; an unreapable
    handle yields 127. Never retry close (the descriptor may be reused). -/
def wait (child : Fd) : FreeSys CoreCaps Nat := do
  let r ← retryTransient (reap child) (some { fd := child, events := 1 }) transientRetries
  let _ ← FreeSys.call (PolyOp.release (.fd child)).toSys hIo
  match r with
  | .ok { status := .exited code, .. } => return code
  | .ok { status := .signaled sig, .. } => return 128 + sig
  | _ => return 127

end Repeat.Process
