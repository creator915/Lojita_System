import Caps.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Caps.Runtime
open LojitaCtx.Posix LojitaCtx.Io Caps.Types

inductive Op where
  | one (s : SysOp) (cap : s.cap ∈ CoreCaps)
  | listDir (path : String)
  | makeDir (path : String)
  | load (path : String)
  | save (path : String) (data : Bytes)
  | drain (fd : Fd)
  | emit (fd : Fd) (data : Bytes)

def Op.Result : Op → Type
  | .one s _ => Ret s.Result
  | .listDir _ => Ret (List DirEntry)
  | .makeDir _ | .save _ _ | .emit _ _ => Ret Unit
  | .load _ | .drain _ => Ret Bytes

def Op.State : Op → Type
  | .one _ _ | .makeDir _ => Unit
  | .listDir _ => Option (Fd × List DirEntry)
  | .load _ => Option (Fd × ReadProgress)
  | .save _ _ => Option (Fd × WriteProgress)
  | .emit _ _ => WriteProgress
  | .drain _ => ReadProgress

def Op.machine : (op : Op) → PosixMachine CoreCaps op.State op.Result
  | .one s h => PosixMachine.ofFree (FreeSys.call s h)
  | .listDir p => FsLib.readDir hIo hFs (bs p)
  | .makeDir p => FsLib.mkdirP hFs (bs p)
  | .load p => readPath p
  | .drain fd => (readAll hIo {fd}).map Prod.fst
  | .save p data => writePath p data
  | .emit fd data => (writeAll hIo {fd, remaining := data}).map Prod.fst

inductive Cmd (A : Type) where
  | ret (x : A)
  | act (op : Op) (cont : op.Result → Cmd A)

def Cmd.bind (p : Cmd A) (f : A → Cmd B) : Cmd B :=
  match p with
  | .ret x => f x
  | .act op k => .act op (fun r => (k r).bind f)

@[instance] def cmdMonad : Monad Cmd where
  pure := Cmd.ret
  bind := Cmd.bind

inductive Cursor (A : Type) where
  | enter (p : Cmd A)
  | progress (op : Op) (s : op.State) (cont : op.Result → Cmd A)

def advance : Cursor A → FreeSys CoreCaps (Sum (Cursor A) A)
  | .enter (.ret a) => pure (.inr a)
  | .enter (.act op k) => pure (.inl (.progress op op.machine.init k))
  | .progress op s k => do
    match ← op.machine.step s with
    | .inr x => return .inl (.enter (k x))
    | .inl t => return .inl (.progress op t k)

abbrev M := ExceptT String Cmd
def perform (op : Op) : M op.Result := ExceptT.lift (.act op Cmd.ret)
def call {c : OpClass} (p : PolyOp c) (h : p.toSys.cap ∈ CoreCaps) :=
  perform (.one p.toSys h)

def fromFree (p : FreeSys CoreCaps A) : Cmd A :=
  match p with
  | .pure x => .ret x
  | .step op h k => .act (.one op h) (fun r => fromFree (k r))

def free (p : FreeSys CoreCaps A) : M A := ExceptT.lift (fromFree p)

def printTo (fd : Nat) (s : String) : M Unit := do
  let _ ← perform (.emit fd (bs s))
  return ()
def output (s : String) := printTo 1 s

def errnoText : Errno → String
  | .ENOENT => "No such file or directory"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .EROFS => "Read-only file system"
  | .EACCES => "Permission denied"
  | .EPERM => "Operation not permitted"
  | .ENOTEMPTY => "Directory not empty"
  | .EEXIST => "File exists"
  | .ELOOP => "Too many levels of symbolic links"
  | .ENAMETOOLONG => "File name too long"
  | .ENOSPC => "No space left on device"
  | _ => "Input/output error"

def unwrapFs (what path : String) (r : Ret A) : M A :=
  match r with
  | .ok a => pure a
  | .err e => throw ("filesystem error: " ++ what ++ ": " ++ errnoText e ++ " [" ++ path ++ "]")
  | .wouldBlock _ => throw ("filesystem error: " ++ what ++ ": Resource temporarily unavailable [" ++ path ++ "]")

def stat (path : String) := call (.getAttr (.stat (.atPath none (bs path) true))) hFs
def existsPath (path : String) : M Bool := do
  match ← stat path with
  | .ok _ => return true
  | _ => return false
def listPath (path : String) : M (List DirEntry) := do
  unwrapFs "directory iterator cannot open directory" path (← perform (.listDir path))
def makePath (path : String) : M Unit := do
  unwrapFs "cannot create directories" path (← perform (.makeDir path))
def removePath (path : String) (dir := false) : M Unit := do
  let r ← call (.mutate (.graph (.unlink none (bs path) dir))) hFs
  match r with
  | .err .ENOENT => return ()
  | _ => unwrapFs "cannot remove" path r

def drive (initial : S) (body : S → M (S ⊕ UInt32)) :=
  let round := fun s => (body s).run.bind fun
    | .ok r => .ret r
    | .error msg => .act (.emit 2 (bs ("Captain's log encountered an error: \n " ++ msg ++ "\n"))) (fun _ => .ret (.inr 1))
  { init := Cursor.enter (round initial)
    step := fun cur => do
      match ← advance cur with
      | .inl next => return .inl next
      | .inr (.inl s) => return .inl (.enter (round s))
      | .inr (.inr code) => return .inr code : PosixMachine CoreCaps (Cursor (S ⊕ UInt32)) UInt32 }

end Caps.Runtime
