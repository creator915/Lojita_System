import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Ds.Types
namespace Ds.Host
open LojitaCtx.Posix LojitaCtx.Io Ds.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

-- Each instruction owns the state of exactly one buffered operation or primitive call.
inductive Action where
  | sys (op : SysOp) (h : op.cap ∈ CoreCaps)
  | read (path : String)
  | ls (path : String)
  | write (path : String) (data : Bytes)
  | print (fd : Fd) (s : String)

def Action.State : Action → Type
  | .sys .. => Unit
  | .read .. => Option (Fd × ReadProgress)
  | .ls .. => Option (Fd × List DirEntry)
  | .write .. => Option (Fd × WriteProgress)
  | .print .. => WriteProgress

def Action.Answer : Action → Type
  | .sys op _ => Ret op.Result
  | .read .. => Ret Bytes
  | .ls .. => Ret (List DirEntry)
  | .write .. => Ret Unit
  | .print .. => Unit

def Action.machine : (a : Action) → PosixMachine CoreCaps a.State a.Answer
  | .sys op h => PosixMachine.ofFree (FreeSys.call op h)
  | .read p => FsLib.readFileAll hIo hFs (b p)
  | .ls p => FsLib.readDir hIo hFs (b p)
  | .write p data => FsLib.writeFileTrunc hIo hFs (b p) data 0o600
  | .print fd t => (writeAll hIo {fd, remaining := b t}).map fun _ => ()

inductive Job (A : Type) where
  | done (result : A)
  | step (a : Action) (state : a.State) (next : a.Answer → Job A)

def Job.bind {A B : Type} (j : Job A) (f : A → Job B) : Job B :=
  match j with
  | .done x => f x
  | .step a s k => .step a s fun r => (k r).bind f

def jobMonad : Monad Job where
  pure := Job.done
  bind := Job.bind

def launch {A : Type} (job : Job A) : PosixMachine CoreCaps (Job A) A :=
  ⟨job, fun
    | .done x => pure (.inr x)
    | .step a s k => (a.machine.step s).bind fun
      | .inr x => pure (.inl (k x))
      | .inl s' => pure (.inl (.step a s' k))⟩

def run (a : Action) : Job a.Answer := .step a a.machine.init .done
def call {c : OpClass} (op : PolyOp c) (h : op.cap ∈ CoreCaps) : Job (Ret op.Result) :=
  run (.sys op.toSys h)

def printOut (s : String) : Job Unit := run (.print 1 s)
def printErr (s : String) : Job Unit := run (.print 2 s)
def emit (r : Output) : Job UInt32 := letI := jobMonad; do
  if !r.out.isEmpty then printOut r.out
  if !r.err.isEmpty then printErr r.err
  return r.code

def mkdir (p : String) := call (.mutate (.graph (.mkdir none (b p) 0o700))) hFs
def unlink (p : String) := call (.mutate (.graph (.unlink none (b p) false))) hFs
def stat (p : String) := call (.getAttr (.stat (.atPath none (b p) true))) hFs
def clock : Job Nat := letI := jobMonad; do
  let .ok ns ← call (.getAttr (.clock true)) hClock | return 0
  return ns

def spawn (prog : String) (args : List String) (cwd : Option String := none)
    (fds : List (Fd × Fd) := [(0,0),(1,1),(2,2)]) : Job Nat := letI := jobMonad; do
  let spec : SpawnSpec := {
    program := b prog, argv := (prog :: args).map b,
    cwd := cwd.map b, fdMap := fds }
  let .ok child ← call (.acquire (.spawnChild spec)) hProc | return 127
  let result ← call (.observe (.childReap child false)) hProc
  let _ ← call (.release (.fd child)) hIo
  match result with
  | .ok (some { status := .exited c, .. }) => return c
  | _ => return 1

def git (repo : String) (args : List String) : Job Nat :=
  spawn "/usr/bin/git" args (some repo)

structure Config where
  repo : String
  args : List String
  env : List (String × String)
  realTTY : Bool
  tty : Bool
  cols : Nat
  rows : Nat

def getenv (env : List (String × String)) (k : String) (d := "") : String :=
  match env.lookup k with
  | none | some "" => d
  | some v => v

def joinPath (repo name : String) : String :=
  let path := ((repo ++ "/" ++ name).splitOn "/").filter fun s => !s.isEmpty && s != "."
  (if repo.startsWith "/" then "/" else "") ++ String.intercalate "/" path

def config : Job Config := letI := jobMonad; do
  let e ← call (.getAttr .environ) hEnv
  let a ← call (.getAttr .args) hEnv
  let w ← call (.getAttr (.ttyWinsize 1)) hTty
  let (tty,cols,rows) := match w with
    | .ok sz => (true,sz.cols,sz.rows)
    | _ => (false,80,24)
  let args := match a with | .ok x => x.map str | _ => []
  let env := match e with | .ok xs => xs.map fun (k,v) => (str k, str v) | _ => []
  let repo := getenv env "DSTASK_GIT_REPO" (getenv env "HOME" ++ "/.dstask")
  return {repo, args, env, realTTY := tty, tty := tty || getenv env "DSTASK_FAKE_PTY" != "", cols, rows}

end Ds.Host
