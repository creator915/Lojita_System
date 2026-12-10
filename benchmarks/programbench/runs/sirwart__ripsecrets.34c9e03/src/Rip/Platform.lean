import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Rip.Platform
open LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD "�"

def args : FreeSys CoreCaps (List String) := do
  match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
  | .ok xs => return xs.map str
  | _ => return []

def output (fd : Fd) (s : String) :=
  writeAll hIo {fd := fd, remaining := bytes s}

def reply (r : UInt32 × String × String) :=
  (output 1 r.2.1).andThen <| (output 2 r.2.2).map (fun _ => r.1)

def eitherM {S T A : Type} (m : PosixMachine CoreCaps S A ⊕ PosixMachine CoreCaps T A) :
    PosixMachine CoreCaps (S ⊕ T) A :=
  match m with
  | .inl p =>
    ⟨.inl p.init, fun
      | .inl s => (p.step s).bind fun
        | .inl n => pure (.inl (.inl n))
        | .inr a => pure (.inr a)
      | .inr _ => pure (.inl (.inl p.init))⟩
  | .inr p =>
    ⟨.inr p.init, fun
      | .inr s => (p.step s).bind fun
        | .inl n => pure (.inl (.inr n))
        | .inr a => pure (.inr a)
      | .inl _ => pure (.inl (.inr p.init))⟩

def errorText (e : Errno) : String :=
  let s := match e with
    | .ENOENT => "No such file or directory"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .ELOOP => "Too many levels of symbolic links"
    | .ENAMETOOLONG => "File name too long"
    | .EIO => "Input/output error"
    | .EEXIST => "File exists"
    | .EROFS => "Read-only file system"
    | .ENOSPC => "No space left on device"
    | .EINVAL => "Invalid argument"
    | _ => "OS error"
  s ++ " (os error " ++ toString e.code ++ ")"

end Rip.Platform
