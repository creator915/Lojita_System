import Hck.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
namespace Hck.Runtime

open LojitaCtx.Posix LojitaCtx.Io Hck.Types

abbrev M (S A : Type) := PosixMachine CoreCaps S A

def hFd : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def now (a : A) : M Unit A := PosixMachine.ofFree (.pure a)

def choice : M S A ⊕ M T A → M (S ⊕ T) A
  | .inl m => ⟨.inl m.init, fun
    | .inl s => Functor.map (Sum.map Sum.inl id) (m.step s)
    | .inr _ => pure (.inl (.inl m.init))⟩
  | .inr m => ⟨.inr m.init, fun
    | .inr t => Functor.map (Sum.map Sum.inr id) (m.step t)
    | .inl _ => pure (.inl (.inr m.init))⟩

abbrev Next (S A : Type) := S → FreeSys CoreCaps (S ⊕ A)

/-- Retain the chosen continuation rather than rebuilding its initial, possibly
    expensive, pure computation each time control returns from a syscall. -/
def follow (m : M S A) (k : A → M T B) : M (S ⊕ (Next T B × T)) B :=
  ⟨.inl m.init, fun
    | .inl s => (m.step s).bind fun reply => pure <| match reply with
      | .inl s' => .inl (.inl s')
      | .inr a => let n := k a; .inl (.inr (n.step, n.init))
    | .inr (step, t) => (step t).bind fun reply => pure <| match reply with
      | .inl t' => .inl (.inr (step, t'))
      | .inr b => .inr b⟩

def iterate (x : X) (round : X → M S (X ⊕ A)) :
    M (X ⊕ (Next S (X ⊕ A) × S)) A :=
  ⟨.inl x, fun
    | .inl seed => let m := round seed; pure (.inl (.inr (m.step, m.init)))
    | .inr (step, s) => (step s).bind fun reply => pure <| match reply with
      | .inl s' => .inl (.inr (step,s'))
      | .inr (.inl seed) => .inl (.inl seed)
      | .inr (.inr a) => .inr a⟩

def errnoText (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory"
    | .EINTR => "Interrupted system call"
    | .EIO => "Input/output error"
    | .EBADF => "Bad file descriptor"
    | .EAGAIN => "Resource temporarily unavailable"
    | .EACCES => "Permission denied"
    | .EEXIST => "File exists"
    | .EXDEV => "Invalid cross-device link"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .EINVAL => "Invalid argument"
    | .EMFILE => "Too many open files"
    | .ENOSPC => "No space left on device"
    | .ESPIPE => "Illegal seek"
    | .EROFS => "Read-only file system"
    | .EPIPE => "Broken pipe"
    | .ENAMETOOLONG => "File name too long"
    | .ENOTEMPTY => "Directory not empty"
    | .ELOOP => "Too many levels of symbolic links"
    | .EPERM => "Operation not permitted"
    | .ENXIO => "No such device or address"
    | .ERANGE => "Numerical result out of range"
    | _ => "Unknown error " ++ toString e.code
  msg ++ " (os error " ++ toString e.code ++ ")"

def convert : Ret A → Except String A
  | .ok x => .ok x
  | .err e => .error (errnoText e)
  | .wouldBlock _ => .error (errnoText .EAGAIN)

def readArgs : FreeSys CoreCaps (List String) := do
  let r ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  return match r with
    | .ok args => args.map (fun bs => (String.fromUTF8? bs.toByteArray).getD "")
    | _ => []

def openOutput (cfg : Opts) : FreeSys CoreCaps (Except String Fd) := do
  match cfg.output with
  | none | some "-" => return .ok 1
  | some path =>
    let r ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path)
      { access := .writeOnly, create := true, trunc := true, cloexec := true } 0o666)).toSys hFs
    return (convert r).mapError fun s => "Failed to open " ++ path ++ " for writing.\n\nCaused by:\n    " ++ s

def openInput (path : String) : FreeSys CoreCaps (Except String Fd) := do
  if path == "-" then return .ok 0
  let r ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {cloexec := true} 0)).toSys hFs
  return convert r

def closeFd (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hFd
  return ()

def digits2 (n : Nat) := (if n < 10 then "0" else "") ++ toString n

/-- Gregorian UTC date by partition into March-based four-hundred-year eras. -/
def utcStamp (sec : Nat) : String :=
  let z := sec / 86400 + 719468
  let era := z / 146097
  let day := z % 146097
  let year := (day - day/1460 + day/36524 - day/146096) / 365
  let dy := day - (365 * year + year/4 - year/100)
  let m := (5*dy+2)/153
  let d := dy - (153*m+2)/5 + 1
  let y := year + era*400 + (if m < 10 then 0 else 1)
  let mon := if m < 10 then m+3 else m-9
  toString y ++ "-" ++ digits2 mon ++ "-" ++ digits2 d ++ "T" ++
    digits2 (sec/3600%24) ++ ":" ++ digits2 (sec/60%60) ++ ":" ++ digits2 (sec%60) ++ "Z"

inductive Failure where
  | logged (msg : String)
  | raw (code : UInt32) (msg : String)
  deriving Inhabited

def diagnostic : Failure → FreeSys CoreCaps (UInt32 × String)
  | .raw code msg => pure (code, msg)
  | .logged msg => do
    let r : Ret Nat ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
    let sec := match r with | .ok ns => ns/1000000000 | _ => 0
    return (1, "[" ++ utcStamp sec ++ " ERROR hck] " ++ (msg.replace "\n" "\n    ") ++ "\n")

def printExit (fd : Fd) (s : String) (code : UInt32) : M WriteProgress UInt32 :=
  (writeAll hFd { fd := fd, remaining := bytes s }).map fun _ => code

def failExit (e : Failure) :=
  follow (PosixMachine.ofFree (diagnostic e)) fun (code, s) => printExit 2 s code

end Hck.Runtime
