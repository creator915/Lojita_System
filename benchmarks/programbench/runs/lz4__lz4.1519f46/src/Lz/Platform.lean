import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
import Lz.Types
namespace Lz.Platform
open LojitaCtx.Posix LojitaCtx.Io Lz.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := String.fromUTF8! bs.toByteArray

abbrev Ancestors := List (Nat × Nat)
abbrev Paths := List (String × Ancestors)
inductive Walk where
  | next (pending : Paths) (rev : List String)
  | inside (parent : String) (anc : Ancestors) (pending : Paths) (rev : List String)
     (ds : Option (Fd × List DirEntry))

def walkStep (s : Walk) : FreeSys CoreCaps (Walk ⊕ List String) := do
  match s with
  | .next [] rev => return .inr rev.reverse
  | .next ((p,anc)::ps) rev =>
    let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b p) true))).toSys hFs
    if let .ok st := r then
      if st.kind == .directory then
        if anc.contains (st.dev,st.ino) then return .inl (.next ps rev)
        return .inl (.inside p ((st.dev,st.ino)::anc) ps rev none)
    return .inl (.next ps (p::rev))
  | .inside p anc ps rev ds =>
    match ← (FsLib.readDir hIo hFs (b p)).step ds with
    | .inl next => return .inl (.inside p anc ps rev next)
    | .inr (.ok children) =>
      let dir := if p.endsWith "/" then p else p ++ "/"
      let ps' := children.map (fun e => (dir ++ str e.name,anc))
      return .inl (.next (ps' ++ ps) rev)
    | .inr _ => return .inl (.next ps (p::rev))

inductive Action (α : Type) where
  | done (a : α)
  | call (op : SysOp) (cap : op.cap ∈ CoreCaps) (k : Ret op.Result → Action α)
  | reading (fd : Fd) (acc : ByteArray) (k : Ret ByteArray → Action α)
  | writing (fd : Fd) (data : ByteArray) (pos : Nat) (k : Ret Unit → Action α)
  | walking (w : Walk) (k : List String → Action α)
  | answer (first : Option UInt8) (k : Bool → Action α)

def Action.chain {α β : Type} (m : Action α) (f : α → Action β) : Action β :=
  match m with
  | .done a => f a
  | .call op h k => .call op h fun r => (k r).chain f
  | .reading fd acc k => .reading fd acc fun r => (k r).chain f
  | .writing fd data pos k => .writing fd data pos fun r => (k r).chain f
  | .walking w k => .walking w fun r => (k r).chain f
  | .answer c k => .answer c fun r => (k r).chain f

def actionMonad : Monad Action where
  pure := .done
  bind := Action.chain

def runAction {α : Type} (init : Action α) : PosixMachine CoreCaps (Action α) α :=
  ⟨init, fun s => do
    match s with
    | .done a => return .inr a
    | .call op h k => return .inl (k (← FreeSys.call op h))
    | .reading fd acc k =>
      match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
      | .ok more => if more.size == 0 then return .inl (k (.ok acc))
                    else return .inl (.reading fd (ByteArray.append acc more) k)
      | .err .EINTR => return .inl s
      | .err e => return .inl (k (.err e))
      | .wouldBlock _ =>
        let _ ← FreeSys.call (PolyOp.await (.poll [{ fd, events := 1 }] none false)).toSys hIo
        return .inl s
    | .writing fd data pos k =>
      if pos >= data.size then return .inl (k (.ok ()))
      let n := min (data.size - pos) 262144
      let part := if pos == 0 && n == data.size then data else data.extract pos (pos+n)
      match ← FreeSys.call (PolyOp.mutate (.stream fd part none)).toSys hIo with
      | .ok (m : Nat) =>
        if m == 0 then return .inl (k (.err .EIO))
        else return .inl (.writing fd data (pos+m) k)
      | .err .EINTR => return .inl s
      | .err e => return .inl (k (.err e))
      | .wouldBlock _ =>
        let _ ← FreeSys.call (PolyOp.await (.poll [{ fd, events := 4 }] none false)).toSys hIo
        return .inl s
    | .walking w k =>
      match ← walkStep w with
      | .inl w' => return .inl (.walking w' k)
      | .inr xs => return .inl (k xs)
    | .answer first k =>
      match ← FreeSys.call (PolyOp.observe (.stream 0 1 none)).toSys hIo with
      | .ok a =>
        let c := a.data[0]?.getD 0
        if a.isEmpty || c == 10 then return .inl (k (first == some 121 || first == some 89))
        return .inl (.answer (first.orElse (fun _ => some c)) k)
      | .err .EINTR => return .inl s
      | _ => return .inl (k false)⟩

def perform {c : OpClass} (op : PolyOp c) (h : op.toSys.cap ∈ CoreCaps) :
    Action (Ret op.toSys.Result) := .call op.toSys h .done

def writeFd (fd : Fd) (data : ByteArray) : Action (Ret Unit) := .writing fd data 0 .done
def readFd (fd : Fd) : Action (Ret ByteArray) := .reading fd ByteArray.empty .done
def printAt (fd : Fd) (msg : String) : Action Unit := letI := actionMonad; do
  if !msg.isEmpty then
    let _ ← writeFd fd msg.toUTF8
  return ()
def perror (msg : String) := printAt 2 msg
def stat (p : String) := perform (.getAttr (.stat (.atPath none (b p) true))) hFs
def openIn (p : String) := perform (.acquire (.openFile none (b p) {cloexec := true} 0)) hFs
def openOut (p : String) := perform (.acquire (.openFile none (b p)
    {access := .writeOnly, trunc := true, create := true, cloexec := true} 0o666)) hFs
def close (fd : Fd) := perform (.release (.fd fd)) hIo

def readPath (p : String) : Action (Ret ByteArray) := letI := actionMonad; do
  match ← openIn p with
  | .ok fd =>
    let r ← readFd fd
    let _ ← close fd
    return r
  | .err e => return .err e
  | .wouldBlock w => return .wouldBlock w

def expand (ps : List String) : Action (List String) := letI := actionMonad; do
  let xs ← Action.walking (.next (ps.map fun s => (s,[])) []) Action.done
  return if xs.isEmpty then ps else xs

def errText : Errno → String
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .EPERM => "Operation not permitted"
  | .EISDIR => "Is a directory"
  | .ENOTDIR => "Not a directory"
  | .ENOSPC => "No space left on device"
  | .EROFS => "Read-only file system"
  | .ENAMETOOLONG => "File name too long"
  | .ELOOP => "Too many levels of symbolic links"
  | .EPIPE => "Broken pipe"
  | _ => "Input/output error"

end Lz.Platform
