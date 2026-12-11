import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Xsv.Types
namespace Xsv.Files
open LojitaCtx.Posix Xsv.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

abbrev F := FreeSys CoreCaps
def reason (e : Errno) : String :=
  let m := match e with
    | .ENOENT => "No such file or directory"
    | .EPERM => "Operation not permitted"
    | .EACCES => "Permission denied"
    | .ENOTDIR => "Not a directory"
    | .EISDIR => "Is a directory"
    | .EEXIST => "File exists"
    | .EIO => "Input/output error"
    | .EINVAL => "Invalid argument"
    | .EINTR => "Interrupted system call"
    | .ENOTEMPTY => "Directory not empty"
    | .EROFS => "Read-only file system"
    | .ENAMETOOLONG => "File name too long"
    | .ELOOP => "Too many levels of symbolic links"
    | .ESPIPE => "Illegal seek"
    | .ENOSPC => "No space left on device"
    | .EBADF => "Bad file descriptor"
    | .EPIPE => "Broken pipe"
    | .EAGAIN => "Resource temporarily unavailable"
    | _ => "Unknown error " ++ toString e.code
  m ++ " (os error " ++ toString e.code ++ ")"

def re (r : Ret α) : String := match r with
  | .err e => reason e
  | .wouldBlock _ => reason .EAGAIN
  | .ok _ => ""

def stat (path : String) : F (Ret StatObs) :=
  FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys hFs

def openR (path : String) : F (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (b path) {cloexec := true} 0)).toSys hFs

def openW (path : String) : F (Ret Fd) :=
  FreeSys.call (PolyOp.acquire (.openFile none (b path) {access := .writeOnly, create := true, trunc := true, cloexec := true} 0o666)).toSys hFs

def close (fd : Fd) : F Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  pure ()

def be (bs : Bytes) : Nat := bs.foldl (fun acc x => acc * 256 + x.toNat) 0

def indexCount (path : String) : F (Except String (Option Nat)) := do
  let pathI := path ++ ".idx"
  let .ok si ← stat pathI | return .ok none
  let .ok sd ← stat path | return .ok none
  if sd.mtimeNs / 1000000000 > si.mtimeNs / 1000000000 then
    return .error "The CSV file was modified after the index file. Please re-create the index."
  let rr ← openR pathI
  let .ok fd := rr | return .error (re rr)
  if si.size < 8 then
    close fd
    return .error (reason .EINVAL)
  let off := si.size - 8
  let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 8 (some off))).toSys (by exact hIo)
  close fd
  match r with
  | .ok bs => if bs.size == 8 then return .ok (some (be bs.data.toList)) else return .error "failed to fill whole buffer"
  | _ => return .error (re r)

def indexOffset (path : String) (n : Nat) : F (Except String Nat) := do
  let rr ← openR (path ++ ".idx")
  let .ok fd := rr | return .error (re rr)
  let off := n * 8
  let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 8 (some off))).toSys (by exact hIo)
  close fd
  match r with
  | .ok xs => if xs.size == 8 then return .ok (be xs.data.toList) else return .error "failed to fill whole buffer"
  | _ => return .error (re r)

def dirParts (base : String) : List String → F (Ret Unit)
  | [] => pure (.ok ())
  | n :: ns => do
    let p := base ++ n
    let r ← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b p) 0o777))).toSys hFs
    match r with
    | .ok _ => dirParts (p ++ "/") ns
    | .err .EEXIST =>
      let s ← stat p
      match s with
      | .ok st => if st.kind == .directory then dirParts (p ++ "/") ns else return .err (if ns.isEmpty then .EEXIST else .ENOTDIR)
      | _ => return r
    | _ => return r

def mkdirs (p : String) : F (Ret Unit) :=
  dirParts (if p.startsWith "/" then "/" else "") ((p.splitOn "/").filter (!·.isEmpty))

inductive Action where
  | dir (path : String)
  | file (path : String) (data : Bytes)
  | stream (fd : Fd) (data : Bytes)

inductive Emit where
  | next (actions : List Action) (code : UInt32)
  | writing (fd : Fd) (owned : Bool) (buf : ByteArray) (off : Nat) (actions : List Action) (code : UInt32)

def problem (msg : String) : Emit :=
  .next [.stream 2 (b (msg ++ "\n"))] 1

def putStep : Emit → F (Sum Emit UInt32)
  | .next [] code => pure (.inr code)
  | .next (act::ops) code => do
    match act with
    | .dir path =>
      let r ← mkdirs path
      match r with
      | .ok _ => return .inl (.next ops code)
      | _ => return .inl (problem (re r))
    | .stream fd data => return .inl (.writing fd false data.toByteArray 0 ops code)
    | .file path data =>
      let r ← openW path
      match r with
      | .ok fd => return .inl (.writing fd true data.toByteArray 0 ops code)
      | _ => return .inl (problem (re r))
  | .writing fd own bs off ops code => do
    if off >= bs.size then
      if own then close fd
      return .inl (.next ops code)
    let chunk := bs.extract off (min (off+65536) bs.size)
    let w : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo
    match w with
    | .ok n =>
      if n > 0 then return .inl (.writing fd own bs (off+n) ops code)
      if own then close fd
      return .inl (problem (reason .EIO))
    | .err .EINTR => return .inl (.writing fd own bs off ops code)
    | _ =>
      if own then close fd
      if fd == 2 then return .inr 1
      if w matches .err .EPIPE then return .inr 0
      return .inl (problem (re w))

def deliver (o : Output) : PosixMachine CoreCaps Emit UInt32 :=
  let ops := o.dirs.map Action.dir ++ o.files.map (fun (p,v) => Action.file p v)
          ++ (if o.out.isEmpty then [] else [.stream 1 o.out])
          ++ (if o.err.isEmpty then [] else [.stream 2 (b o.err)])
  ⟨.next ops o.code, putStep⟩
end Xsv.Files
