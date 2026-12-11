import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Ztool.Types
namespace Ztool.Fs
open LojitaCtx.Posix Ztool.Types

def ioCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def ttyCap : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string (s : Bytes) := (String.fromUTF8? s.toByteArray).getD ""

inductive Job (α : Type) where
  | ret (a : α)
  | effect {c : OpClass} (op : PolyOp c) (h : op.cap ∈ CoreCaps) (k : Ret op.Result → Job α)
  | reading (fd : Fd) (acc : Data) (k : Ret Data → Job α)
  | writing (fd : Fd) (data : ByteArray) (pos : Nat) (k : Ret Unit → Job α)
  | entries (fd : Fd) (acc : List DirEntry) (k : Ret (List DirEntry) → Job α)

def Job.thenDo {α β : Type} (j : Job α) (f : α → Job β) : Job β :=
  match j with
  | .ret a => f a
  | .effect op h k => .effect op h fun r => (k r).thenDo f
  | .reading fd a k => .reading fd a fun r => (k r).thenDo f
  | .writing fd bs p k => .writing fd bs p fun r => (k r).thenDo f
  | .entries fd a k => .entries fd a fun r => (k r).thenDo f

def jobMonad : Monad Job where
  pure := Job.ret
  bind := Job.thenDo

def Job.machine {α : Type} (init : Job α) : PosixMachine CoreCaps (Job α) α :=
  ⟨init, fun
    | .ret a => pure (.inr a)
    | .effect op h k => .step op.toSys h (fun r => pure (.inl (k r)))
    | .reading fd acc k =>
      .step (PolyOp.observe (.stream fd 131072 none)).toSys ioCap fun
        | .ok bs => pure <| .inl <| if bs.size == 0 then k (.ok acc) else .reading fd (acc ++ bs.data) k
        | .err .EINTR => pure (.inl (.reading fd acc k))
        | .err e => pure (.inl (k (.err e)))
        | .wouldBlock w => pure (.inl (k (.wouldBlock w)))
    | .writing fd data pos k =>
      if pos >= data.size then pure (.inl (k (.ok ()))) else
      let chunk := data.extract pos (min (pos+131072) data.size)
      .step (PolyOp.mutate (.stream fd chunk none)).toSys ioCap fun
        | .ok (n : Nat) => pure <| .inl <| if n == 0 || n > chunk.size then k (.err .EIO)
                                   else .writing fd data (pos+n) k
        | .err .EINTR => pure (.inl (.writing fd data pos k))
        | .err e => pure (.inl (k (.err e)))
        | .wouldBlock w => pure (.inl (k (.wouldBlock w)))
    | .entries fd acc k =>
      .step (PolyOp.observe (.dirEntries fd 256)).toSys fsCap fun
        | .ok [] => pure (.inl (k (.ok acc.reverse)))
        | .ok es =>
          let filtered := es.filter fun e => e.name != [46] && e.name != [46,46]
          pure (.inl (.entries fd (filtered.reverse ++ acc) k))
        | .err .EINTR => pure (.inl (.entries fd acc k))
        | .err e => pure (.inl (k (.err e)))
        | .wouldBlock w => pure (.inl (k (.wouldBlock w)))⟩

def call {c} (op : PolyOp c) (h : op.cap ∈ CoreCaps) : Job (Ret op.Result) :=
  .effect op h .ret
def stat (s : String) (follow := true) := call (.getAttr (.stat (.atPath none (bytes s) follow))) fsCap
def closeFd (fd : Fd) := call (.release (.fd fd)) ioCap
def removeFile (s : String) := call (.mutate (.graph (.unlink none (bytes s) false))) fsCap
def mkDir (s : String) := call (.mutate (.graph (.mkdir none (bytes s) 0o777))) fsCap
def readFd (fd : Fd) : Job (Ret Data) := .reading fd #[] .ret
def writeFd (fd : Fd) (bs : Data) : Job (Ret Unit) := .writing fd ⟨bs⟩ 0 .ret
def put (fd : Fd) (s : String) : Job Unit :=
  letI := jobMonad
  do
    let _ ← writeFd fd s.toUTF8.data
    pure ()
def withFile {α : Type} (path : String) (flags : OpenFlags) (mode : Nat)
    (use : Fd → Job (Ret α)) : Job (Ret α) :=
  letI := jobMonad
  do
    match ← call (.acquire (.openFile none (bytes path) flags mode)) fsCap with
    | .ok fd =>
      let r ← use fd
      let c ← closeFd fd
      return match r,c with
      | .ok _, .err e => .err e
      | _,_ => r
    | .err e => return .err e
    | .wouldBlock w => return .wouldBlock w

def readFile (s : String) := withFile s {} 0 readFd
def readInput (s : String) := if s == "-" then readFd 0 else readFile s
def readDir (s : String) : Job (Ret (List DirEntry)) :=
  withFile s {directory := true} 0 fun fd => .entries fd [] .ret
def writeFile (s : String) (bs : Data) (append : Bool) (mode := 0o666) :=
  withFile s {access := .writeOnly, create := true, trunc := !append, append := append} mode (fun fd => writeFd fd bs)

def getArgs : Job (List String) :=
  letI := jobMonad
  do
    let .ok a ← call (.getAttr .args) envCap | return []
    return a.map string

def getEnv : Job (List (String × String)) :=
  letI := jobMonad
  do
    let .ok a ← call (.getAttr .environ) envCap | return []
    return a.map fun (k,v) => (string k, string v)

def isTerminal (fd : Fd) : Job Bool :=
  letI := jobMonad
  do
    let .ok b ← call (.getAttr (.isatty fd)) ttyCap | return false
    return b

def strerror : Errno → String
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .EISDIR => "Is a directory"
  | .ENOTDIR => "Not a directory"
  | .ENOSPC => "No space left on device"
  | .EEXIST => "File exists"
  | .ELOOP => "Too many levels of symbolic links"
  | .EPERM => "Operation not permitted"
  | .EROFS => "Read-only file system"
  | .EPIPE => "Broken pipe"
  | .ENAMETOOLONG => "File name too long"
  | .EINVAL => "Invalid argument"
  | _ => "Input/output error"

def reason {α} : Ret α → String
  | .err e => strerror e
  | .wouldBlock _ => "Resource temporarily unavailable"
  | .ok _ => ""

def syncMeta (s : String) (st : StatObs) : Job Unit :=
  letI := jobMonad
  do
    let _ ← call (.setAttr (.chmod (.atPath none (bytes s)) (st.mode % 512))) (by change Cap.fsPathCap ∈ CoreCaps; exact fsCap)
    let _ ← call (.setAttr (.utimes none (some (bytes s)) (.ns st.atimeNs) (.ns st.mtimeNs) true)) fsCap
    pure ()


-- Retain runs of zero buffers as holes. A trailing hole needs a last byte
-- to give the file its logical length. Both seeks are checked (pipes are
-- not seekable, including when sparse output was explicitly requested).
def sparseFd (fd : Fd) (data : Data) : Job (Ret UInt32) := letI := jobMonad; do
  let mut skip := 0
  for i in [:(data.size+32767)/32768] do
    let lo := i*32768
    let hi := min data.size (lo+32768)
    let mut p := lo
    for j in [lo:hi] do
      if data[j]?.getD 0 != 0 then break
      p := j+1
    skip := skip+p-lo
    if p < hi then
      let .ok _ ← call (.setAttr (.seek fd (Int.ofNat skip) .cur)) ioCap | return .ok 92
      let wr ← writeFd fd (data.extract p hi)
      if let .err e := wr then return .err e
      if let .wouldBlock w := wr then return .wouldBlock w
      skip := 0
  if skip > 0 then
    let .ok _ ← call (.setAttr (.seek fd (Int.ofNat (skip-1)) .cur)) (by change Cap.fdIoCap ∈ CoreCaps; exact ioCap) | return .ok 69
    return (← writeFd fd #[0]).map (fun _ => 0)
  return .ok 0

def sparseFile (path : String) (data : Data) (append : Bool) : Job (Ret UInt32) := letI := jobMonad; do
  return ← withFile path {access := .writeOnly} 0 fun fd => do
    if append then
      let r ← call (.setAttr (.seek fd 0 .«end»)) ioCap
      if let .err e := r then return .err e
    sparseFd fd data

def cleanup (s : String) : Job Unit := letI := jobMonad; do
  if let .ok st ← stat s false then
    if st.kind == .regular then let _ ← removeFile s

def cpuTicks : Job (Option Nat) := letI := jobMonad; do
  let .ok data ← readFile "/proc/self/schedstat" | return none
  let some ln := String.fromUTF8? ⟨data⟩ | return none
  return (ln.splitOn " ").head?.bind String.toNat?

end Ztool.Fs
