import Amber.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Io.FsLib
namespace Amber.Platform
open LojitaCtx.Posix LojitaCtx.Io Amber.Types

abbrev F := FreeSys CoreCaps
abbrev Machine (S A : Type) := PosixMachine CoreCaps S A

def output (fd : Fd) (data : Bytes) : F Unit :=
  let rec drain (xs : Bytes) (n : Nat) := do
    match n with
    | 0 => pure ()
    | rem + 1 =>
      if xs.isEmpty then pure () else
        match ← FreeSys.call (PolyOp.mutate (.stream fd xs.toByteArray none)).toSys hIo with
        | .ok (k : Nat) => if k == 0 then pure () else drain (xs.drop k) rem
        | _ => pure ()
  drain data data.length

def say (fd : Fd) (msg : String) : F Unit := output fd (b msg)

def argsEnv : F (List String × List (String × String)) := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let as := match a with | .ok xs => xs.map s | _ => []
  let es := match e with
    | .ok xs => xs.map fun (k,v) =>
        ((String.fromUTF8? k.toByteArray).getD "", (String.fromUTF8? v.toByteArray).getD "")
    | _ => []
  return (as, es)

def clockNs : F Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok tm => pure tm
  | _ => pure 0

def stat (path : Bytes) : F (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none path true))).toSys hFs

structure Document where
  attr : StatObs
  data : Bytes
  deriving Inhabited

private def collect (fd : Fd) (remaining : Nat) (chunks : List Bytes) : F (Ret Bytes) := do
  if remaining == 0 then return .ok chunks.reverse.flatten
  match ← FreeSys.call (PolyOp.observe (.stream fd (min 65536 remaining) none)).toSys hIo with
  | .ok bs =>
    if h : 0 < bs.size ∧ bs.size ≤ remaining then
      collect fd (remaining - bs.size) (bs.data.toList :: chunks)
    else if bs.size == 0 then return .ok chunks.reverse.flatten else return .err .EIO
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w
termination_by remaining
decreasing_by omega

def readDoc (path : Bytes) : F (Ret Document) := do
  let opened ← FreeSys.call (PolyOp.acquire (.openFile none path { cloexec := true, nonblock := true } 0)).toSys hFs
  match opened with
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w
  | .ok fd =>
    let attr ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys hIo
    let res ← match attr with
      | .ok st =>
        if st.kind == .directory then pure (.err .EISDIR)
        else if st.kind != .regular then pure (.err .EINVAL)
        else do
          let buf ← collect fd st.size []
          return buf.map (Document.mk st)
      | .err e => pure (.err e)
      | .wouldBlock w => pure (.wouldBlock w)
    let cl ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
    return FsLib.afterClose res cl

def resolveDest : Nat → Bytes → F Bytes
  | 0, path => pure path
  | left+1, path => do
    match ← FreeSys.call (PolyOp.getAttr (.readlink none path)).toSys hFs with
    | .ok (link : Bytes) =>
      if link.head? == some 47 then resolveDest left link
      else
        let (dir,_) := FsLib.parentAndName path
        let base := if dir.getLast? == some 47 then dir else dir ++ [47]
        resolveDest left (base ++ link)
    | _ => return path

def setMeta (path : Bytes) (st : StatObs) (preserveTime : Bool) : F Unit := do
  let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none path) (st.mode % 4096))).toSys (by change Cap.fsPathCap ∈ CoreCaps; exact hFs)
  if preserveTime then
    let _ ← FreeSys.call
      (PolyOp.setAttr (.utimes none (some path) (.ns st.atimeNs) (.ns st.mtimeNs) true)).toSys hFs
    pure ()

def readKey : F (Option UInt8) := do
  let old ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty
  if let .ok tty := old then
    let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now {tty with echo := false, icanon := false, vmin := 1, vtime := 0})).toSys hTty
    pure ()
  let r ← FreeSys.call (PolyOp.observe (.stream 0 1 none)).toSys hIo
  if let .ok tty := old then
    let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now tty)).toSys hTty
    pure ()
  match r with
  | .ok (arr : ByteArray) => return arr[0]?
  | _ => return none

def errnoText (e : Errno) : String :=
  let msg := match e with
    | .ENOENT => "No such file or directory" | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted" | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory" | .EROFS => "Read-only file system"
    | .ENOSPC => "No space left on device" | .ELOOP => "Too many levels of symbolic links"
    | _ => "I/O error"
  msg ++ " (os error " ++ toString e.code ++ ")"

def quoted (x : String) : String :=
  "\"" ++ (x.replace "\\" "\\\\" |>.replace "\"" "\\\"" |>.replace "\n" "\\n" |>.replace "\r" "\\r" |>.replace "\t" "\\t") ++ "\""

def choose {S T A : Type} : Sum (Machine S A) (Machine T A) → Machine (Sum S T) A
  | .inl p => ⟨.inl p.init, fun st =>
      let s := match st with | .inl x => x | _ => p.init
      (p.step s).bind fun | .inl x => pure (.inl (.inl x)) | .inr a => pure (.inr a)⟩
  | .inr p => ⟨.inr p.init, fun st =>
      let s := match st with | .inr x => x | _ => p.init
      (p.step s).bind fun | .inl x => pure (.inl (.inr x)) | .inr a => pure (.inr a)⟩

def thenM {S T A B : Type} (p : Machine S A) (k : A → Machine T B) :
    Machine (S ⊕ (T × (T → F (T ⊕ B)))) B :=
  ⟨.inl p.init, fun
    | .inl st => do
      match ← p.step st with
      | .inl n => return .inl (.inl n)
      | .inr a =>
        let q := k a
        return .inl (.inr (q.init, q.step))
    | .inr (st,next) => do
      match ← next st with
      | .inl t => return .inl (.inr (t,next))
      | .inr b => return .inr b⟩

end Amber.Platform
