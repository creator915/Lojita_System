import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Ws.SystemAccess
open LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def decode (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""
def strError : Errno → String
  | .ENOENT => "no such file or directory"
  | .ENOTDIR => "not a directory"
  | .EISDIR => "is a directory"
  | .EACCES => "permission denied"
  | .EROFS => "read-only file system"
  | .ENAMETOOLONG => "file name too long"
  | .EPERM => "operation not permitted"
  | .ELOOP => "too many levels of symbolic links"
  | .EINVAL => "invalid argument"
  | .ENOSPC => "no space left on device"
  | .ECONNREFUSED => "connection refused"
  | .ETIMEDOUT => "connection timed out"
  | .other 101 => "network is unreachable"
  | _ => "input/output error"

def print (msg : String) (fd : Fd := 1) :=
  (writeAll hIo {fd, remaining := bytes msg}).map fun _ => ()

def line (msg : String) := "🍀  " ++ msg ++ "\n"

def startup : FreeSys CoreCaps (List String × String) := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return ([],".")
  let .ok cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs | return (args.map decode,".")
  return (args.map decode,decode cwd)

def mkdir (dir : String) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (bytes dir) 0o744))).toSys hFs
  return ()

def readLocal (path : String) : PosixMachine CoreCaps (Option (Fd × ReadProgress)) (Except String Bytes) :=
  (FsLib.readFileAll hIo hFs (bytes path)).map fun r =>
    match r with
    | .ok data => .ok data
    | .err e => .error ((if e == .EISDIR then "read " else "open ") ++ path ++ ": " ++ strError e)
    | .wouldBlock _ => Except.error ("read " ++ path ++ ": resource temporarily unavailable")

def writeGo (path body : String) :=
  (FsLib.writeFileTrunc hIo hFs (bytes path) (bytes body) 0o644).map fun r =>
    match r with
    | .ok _ => none
    | .err e => some ("open " ++ path ++ ": " ++ strError e)
    | .wouldBlock _ => some ("write " ++ path ++ ": resource temporarily unavailable")

abbrev Machine := PosixMachine CoreCaps

def choose {S T A : Type} : Machine S A ⊕ Machine T A → Machine (S ⊕ T) A
  | .inl m => ⟨.inl m.init, fun
      | .inl s => (m.step s).bind fun
        | .inl next => .pure (.inl (.inl next))
        | .inr a => .pure (.inr a)
      | .inr _ => .pure (.inl (.inl m.init))⟩
  | .inr m => ⟨.inr m.init, fun
      | .inr s => (m.step s).bind fun
        | .inl next => .pure (.inl (.inr next))
        | .inr a => .pure (.inr a)
      | .inl _ => .pure (.inl (.inr m.init))⟩

-- Store the running continuation with its local state, so a large input
-- is parsed only once, independently of the number of I/O rounds.
def chain {S T A B : Type} (m : Machine S A) (next : A → Machine T B) :
    Machine (S ⊕ Machine T B) B :=
  ⟨.inl m.init,fun
    | .inl s => (m.step s).bind fun
      | .inl s' => .pure (.inl (.inl s'))
      | .inr v => .pure (.inl (.inr (next v)))
    | .inr n => (n.step n.init).bind fun
      | .inl t => .pure (.inl (.inr {n with init := t}))
      | .inr v => .pure (.inr v)⟩

def iterate {S T A : Type} (seed : S) (body : S → Machine T (S ⊕ A)) :
    Machine (Machine T (S ⊕ A)) A :=
  ⟨body seed,fun m => (m.step m.init).bind fun
    | .inl t => .pure (.inl {m with init := t})
    | .inr (.inl s) => .pure (.inl (body s))
    | .inr (.inr a) => .pure (.inr a)⟩

end Ws.SystemAccess
