import Statix.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Statix.Files

open LojitaCtx.Posix LojitaCtx.Io
def ioCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string (b : Bytes) := (String.fromUTF8? b.toByteArray).getD ""

/-- Finite scripts over the buffered file interface. The interpreter saves each
    in-flight descriptor/reader inside the enclosing process state. -/
inductive Job (A : Type) where
  | done (a : A)
  | sys (op : SysOp) (h : op.cap ∈ CoreCaps) (k : Ret op.Result → Job A)
  | contents (path : String) (k : Ret Bytes → Job A)
  | stdin (k : Ret Bytes → Job A)
  | listDir (path : String) (k : Ret (List DirEntry) → Job A)
  | rewrite (path contents : String) (k : Ret Unit → Job A)
  | output (fd : Fd) (s : String) (k : Job A)

def Job.bind (j : Job A) (f : A → Job B) : Job B :=
  match j with
  | .done a => f a
  | .sys op h k => .sys op h (fun x => (k x).bind f)
  | .contents p k => .contents p (fun x => (k x).bind f)
  | .stdin k => .stdin (fun x => (k x).bind f)
  | .listDir p k => .listDir p (fun x => (k x).bind f)
  | .rewrite p s k => .rewrite p s (fun x => (k x).bind f)
  | .output fd s k => .output fd s (k.bind f)

def jobMonad : Monad Job where
  pure := .done
  bind := Job.bind

def contents (path : String) : Job (Ret Bytes) := .contents path .done
def getStdin : Job (Ret Bytes) := .stdin .done
def entries (p : String) : Job (List DirEntry) := .listDir p fun
  | .ok es => .done es
  | _ => .done []
def rewrite (p data : String) : Job (Ret Unit) := .rewrite p data .done
def put (fd : Nat) (s : String) : Job Unit := if s.isEmpty then .done () else .output fd s (.done ())

def stat (p : String) (follow : Bool := true) : Job (Ret StatObs) :=
  .sys (PolyOp.getAttr (.stat (.atPath none (bytes p) follow))).toSys fsCap .done
def args : Job (List String) :=
  .sys (PolyOp.getAttr .args).toSys envCap fun
    | .ok xs => .done (xs.map string)
    | _ => .done []
def env : Job (List (String × String)) :=
  .sys (PolyOp.getAttr .environ).toSys envCap fun
    | .ok xs => .done (xs.map fun (k,v) => (string k, string v))
    | _ => .done []
def cwd : Job String :=
  .sys (PolyOp.getAttr .cwd).toSys fsCap fun
    | .ok p => .done (string p)
    | _ => .done "."
def pid : Job Nat :=
  .sys (PolyOp.getAttr .sysInfo).toSys envCap fun
    | .ok info => .done info.pid
    | _ => .done 7
def isTTY (fd : Nat) : Job Bool :=
  .sys (PolyOp.getAttr (.isatty fd)).toSys (.tail _ (.tail _ (.head _))) fun
    | .ok b => .done b
    | _ => .done false

inductive Cursor (A : Type) where
  | start (j : Job A)
  | reading (p : String) (k : Ret Bytes → Job A) (state : Option (Fd × ReadProgress))
  | readingIn (k : Ret Bytes → Job A) (state : ReadProgress)
  | listing (p : String) (k : Ret (List DirEntry) → Job A) (state : Option (Fd × List DirEntry))
  | writing (p s : String) (k : Ret Unit → Job A) (state : Option (Fd × WriteProgress))
  | printing (fd : Fd) (s : String) (k : Job A) (state : WriteProgress)

def fileReader (p : String) := FsLib.readFileAll ioCap fsCap (bytes p)
def inputReader := readAll ioCap {fd := 0}
def dirReader (p : String) := FsLib.readDir ioCap fsCap (bytes p)
def fileWriter (p s : String) := FsLib.writeFileTrunc ioCap fsCap (bytes p) (bytes s)
def outputWriter (fd : Fd) (s : String) := writeAll ioCap {fd, remaining := bytes s}

private def advance (m : PosixMachine CoreCaps S B) (s : S) (again : S → Cursor A)
    (k : B → Job A) : FreeSys CoreCaps (Cursor A ⊕ A) := do
  match ← m.step s with
  | .inl s' => return .inl (again s')
  | .inr a => return .inl (.start (k a))

def step : Cursor A → FreeSys CoreCaps (Cursor A ⊕ A)
  | .start (.done a) => pure (.inr a)
  | .start (.sys op h k) => do return .inl (.start (k (← FreeSys.call op h)))
  | .start (.contents p k) => pure (.inl (.reading p k (fileReader p).init))
  | .start (.stdin k) => pure (.inl (.readingIn k inputReader.init))
  | .start (.listDir p k) => pure (.inl (.listing p k (dirReader p).init))
  | .start (.rewrite p s k) => pure (.inl (.writing p s k (fileWriter p s).init))
  | .start (.output fd s k) => pure (.inl (.printing fd s k (outputWriter fd s).init))
  | .reading p k t => advance (fileReader p) t (.reading p k) k
  | .readingIn k t => advance inputReader t (.readingIn k) (fun a => k a.1)
  | .listing p k t => advance (dirReader p) t (.listing p k) k
  | .writing p s k t => advance (fileWriter p s) t (.writing p s k) k
  | .printing fd s k t => advance (outputWriter fd s) t (.printing fd s k) (fun _ => k)

def machine (initial : P) (transition : P → Job (P ⊕ A)) :
    PosixMachine CoreCaps (Cursor (P ⊕ A)) A where
  init := .start (transition initial)
  step := fun c => do
    match ← step c with
    | .inl c' => return .inl c'
    | .inr (.inl p) => return .inl (.start (transition p))
    | .inr (.inr a) => return .inr a

def errmsg (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory"
    | .EACCES => "Permission denied"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .EROFS => "Read-only file system"
    | .ELOOP => "Too many levels of symbolic links"
    | .ENAMETOOLONG => "File name too long"
    | _ => "Input/output error"
  msg ++ " (os error " ++ toString e.code ++ ")"

end Statix.Files


