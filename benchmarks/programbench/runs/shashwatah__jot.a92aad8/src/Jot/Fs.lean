import Jot.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Jot.Fs
open Jot.Types LojitaCtx.Posix LojitaCtx.Io

-- A small existential wrapper lets command handlers sequence streaming machines
-- with different private state spaces without losing the frozen syscall boundary.
structure Act (α : Type) where
  St : Type
  run : PosixMachine CoreCaps St α

def machine {S α : Type} (p : PosixMachine CoreCaps S α) : Act α := ⟨S, p⟩
def finite {α : Type} (p : FreeSys CoreCaps α) : Act α := machine (PosixMachine.ofFree p)

def bindAct {α β : Type} (p : Act α) (f : α → Act β) : Act β :=
  let T := (x : α) × (f x).St × ((f x).St → FreeSys CoreCaps ((f x).St ⊕ β))
  ⟨p.St ⊕ T, .inl p.run.init, fun
    | .inl s => do
      match ← p.run.step s with
      | .inl n => return .inl (.inl n)
      | .inr a =>
        let q := (f a).run
        return .inl (.inr ⟨a, q.init, q.step⟩)
    | .inr ⟨a,s,step⟩ => do
      match ← step s with
      | .inl n => return .inl (.inr ⟨a,n,step⟩)
      | .inr b => return .inr b⟩

def actMonad : Monad Act where
  pure a := finite (pure a)
  bind := bindAct

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def bytes (s : String) := s.toUTF8.data.toList
def str (b : Bytes) := (String.fromUTF8? b.toByteArray).getD "�"
def call {k : OpClass} (op : PolyOp k) (h : op.cap ∈ CoreCaps) : Act (Ret op.Result) :=
  finite (FreeSys.call op.toSys h)

def ok {α : Type} : Ret α → Bool | .ok _ => true | _ => false
def val? {α : Type} : Ret α → Option α | .ok a => some a | _ => none

def getArgs : Act (List String) := letI := actMonad; do
  return ((val? (← call (.getAttr .args) hEnv)).getD []).map str
def progName : Act String := letI := actMonad; do
  return baseName (str ((val? (← call (.getAttr .argv0) hEnv)).getD []))
def env : Act (List (String × String)) := letI := actMonad; do
  return ((val? (← call (.getAttr .environ) hEnv)).getD []).map fun (k,v) => (str k,str v)
def getEnv (es : List (String × String)) (k dflt : String) : String :=
  ((es.find? (fun x => x.1 == k)).map Prod.snd).getD dflt
def pid : Act Nat := letI := actMonad; do
  return ((val? (← call (.getAttr .sysInfo) hEnv)).map (fun i => i.pid)).getD 1

def writeFd (fd : Fd) (s : String) : Act Unit :=
  machine ((writeAll hIo {fd, remaining := bytes s}).map fun _ => ())
def inputLine : Act String :=
  machine ((readLine hIo {fd := 0}).map fun (r,_) =>
    match r with | .ok (some b) => str b | _ => "")
def fileText (path : String) : Act (Option String) :=
  machine ((FsLib.readFileAll hIo hFs (bytes path)).map fun r => (val? r).bind (fun b => String.fromUTF8? b.toByteArray))
def writeText (path content : String) : Act Bool :=
  machine ((FsLib.writeFileTrunc hIo hFs (bytes path) (bytes content)).map ok)
def atomicText (path content : String) : Act Bool :=
  machine ((FsLib.writeFileAtomic hIo hFs (bytes path) (bytes content)).map ok)
def mkdirs (path : String) : Act Bool :=
  machine ((FsLib.mkdirP hFs (bytes path)).map ok)
def mkdir (path : String) : Act Bool := letI := actMonad; do
  return ok (← call (.mutate (.graph (.mkdir none (bytes path) 0o777))) hFs)
def info? (path : String) (follow : Bool := true) : Act (Option StatObs) := letI := actMonad; do
  return val? (← call (.getAttr (.stat (.atPath none (bytes path) follow))) hFs)
def isDir (path : String) : Act Bool := letI := actMonad; do
  return ((← info? path).map (fun st => st.kind == .directory)).getD false
-- Resolve a freshly opened directory handle before persisting a vault path;
-- locations containing symlinks or "." keep denoting the same directory after
-- the invoking process changes working directory.
def resolvedDir (path : String) : Act String := letI := actMonad; do
  let .ok fd ← call (.acquire (.openFile none (bytes path) {directory := true, cloexec := true} 0)) hFs
    | return path
  let r ← call (.getAttr (.readlink none (bytes ("/proc/self/fd/" ++ toString (show Nat from fd))))) hFs
  let _ ← call (.release (.fd fd)) hIo
  let some target := (val? r).bind (fun b => String.fromUTF8? b.toByteArray) | return path
  return if target.startsWith "/" then target else path

def existsPath (path : String) : Act Bool := letI := actMonad; do return (← info? path).isSome
def entries (path : String) : Act (List (String × FileKind)) :=
  machine ((FsLib.readDir hIo hFs (bytes path)).map fun r =>
    ((val? r).getD []).map fun e => (str e.name,e.kind))
def unlink (path : String) (directory : Bool) : Act Bool := letI := actMonad; do
  return ok (← call (.mutate (.graph (.unlink none (bytes path) directory))) hFs)
def renamePath (src dest : String) : Act Bool := letI := actMonad; do
  return ok (← call (.mutate (.graph (.rename none (bytes src) none (bytes dest) false false))) hFs)

def findProgram (prog : String) : List String → Act (Option String)
  | [] => finite (pure none)
  | dir :: rest => letI := actMonad; do
    let path := joinPath dir prog
    if ok (← call (.getAttr (.access none (bytes path) 1 false)) hFs) && !(← isDir path) then
      return some path
    findProgram prog rest

-- Search PATH like execvp, but never interpret a command string as a shell script.
def launch (prog : String) (args : List String) : Act Bool := letI := actMonad; do
  if prog.isEmpty || prog.contains '\x00' || args.any (fun a => a.contains '\x00') then return false
  let path? ← if prog.contains '/' then pure (some prog) else do
    let searchPath := getEnv (← env) "PATH" "/bin:/usr/bin"
    findProgram prog (searchPath.splitOn ":")
  let some path := path? | return false
  if !(ok (← call (.getAttr (.access none (bytes path) 1 false)) hFs)) || (← isDir path) then return false
  let spec : SpawnSpec := {program := bytes path, argv := (prog :: args).map bytes, fdMap := [(0,0),(1,1),(2,2)], newProcessGroup := false}
  let .ok fd ← call (.acquire (.spawnChild spec)) hProc | return false
  let _ ← call (.observe (.childReap fd false)) hProc
  let _ ← call (.release (.fd fd)) hIo
  return true

end Jot.Fs
