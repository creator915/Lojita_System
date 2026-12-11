import Rnr.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import LojitaCtx.Oracle.PosixFunctor
namespace Rnr.Util

open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle Rnr.Types

abbrev Machine (S A : Type) := PosixMachine CoreCaps S A

-- Select a machine once, without changing either branch's private state.
def eitherM {S T A : Type} : Machine S A ⊕ Machine T A → Machine (S ⊕ T) A
  | .inl m =>
    ⟨.inl m.init, fun
      | .inl s => (Sum.map Sum.inl id) <$> m.step s
      | .inr _ => pure (.inl (.inl m.init))⟩
  | .inr m =>
    ⟨.inr m.init, fun
      | .inr t => (Sum.map Sum.inr id) <$> m.step t
      | .inl _ => pure (.inl (.inr m.init))⟩

-- Keep the current round's step function together with its state. This
-- avoids recomputing planning and encoding functions at every write.
def thenM {S T A B : Type} (p : Machine S A) (f : A → Machine T B) :
    Machine (S ⊕ Machine T B) B :=
  ⟨.inl p.init, fun
    | .inl s => do
      match ← p.step s with
      | .inl next => return .inl (.inl next)
      | .inr a => return .inl (.inr (f a))
    | .inr q => do
      match ← q.step q.init with
      | .inl t => return .inl (.inr {q with init := t})
      | .inr a => return .inr a⟩

def loopM {I S A : Type} (start : I) (body : I → Machine S (I ⊕ A)) :
    Machine (Machine S (I ⊕ A)) A :=
  ⟨body start, fun q => do
    match ← q.step q.init with
    | .inl s => return .inl {q with init := s}
    | .inr (.inl i) => return .inl (body i)
    | .inr (.inr a) => return .inr a⟩

def say (fd : Fd) (s : String) := (writeAll hIo {fd, remaining := b s}).map fun _ => ()

def ink (enabled : Bool) (code s : String) : String :=
  if enabled then "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m" else s

def errorText (color : Bool) (msg detail : String) : String :=
  ink color "31" "Error: " ++ msg ++ ink color "31" detail ++ "\n"

def dryNotice (cfg : Config) (color : Bool) : String :=
  if cfg.force || cfg.silent then "" else ink color "1" "This is a DRY-RUN" ++ "\n"

def num2 (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n

-- Proleptic Gregorian UTC date from Unix seconds, in a March-based 400-year cycle.
def stamps (sec : Nat) : String × String :=
  let z := sec / 86400 + 719468
  let era := z / 146097
  let day := z % 146097
  let yo := (day - day / 1460 + day / 36524 - day / 146096) / 365
  let dy := day - (365 * yo + yo / 4 - yo / 100)
  let mp := (5 * dy + 2) / 153
  let d := dy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yo + era * 400 + (if m ≤ 2 then 1 else 0)
  let date := toString y ++ "-" ++ num2 m ++ "-" ++ num2 d
  let hh := num2 ((sec / 3600) % 24)
  let mm := num2 ((sec / 60) % 60)
  let ss := num2 (sec % 60)
  (date ++ " " ++ hh ++ ":" ++ mm ++ ":" ++ ss, date ++ "_" ++ hh ++ mm ++ ss)

def errDesc (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory" | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted" | .EEXIST => "File exists"
    | .EISDIR => "Is a directory" | .ENOTDIR => "Not a directory"
    | .EROFS => "Read-only file system" | .ENOTEMPTY => "Directory not empty"
    | .ELOOP => "Too many levels of symbolic links" | .EXDEV => "Invalid cross-device link"
    | .ENAMETOOLONG => "File name too long" | .EINVAL => "Invalid argument"
    | .ENOSPC => "No space left on device" | .EPIPE => "Broken pipe"
    | .other 16 => "Device or resource busy" | _ => "Input/output error"
  msg ++ " (os error " ++ toString e.code ++ ")"

def pathStat (p : String) (follow : Bool) : FreeSys CoreCaps (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b p) follow))).toSys hFs

def pathExists (p : String) (follow : Bool) : FreeSys CoreCaps Bool := do
  match ← pathStat p follow with
  | .ok _ => return true
  | _ => return false

end Rnr.Util
