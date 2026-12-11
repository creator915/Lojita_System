import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Tty
import B3sum.Types
namespace B3sum.Platform

open LojitaCtx.Posix B3sum.Types

abbrev Calls := FreeSys CoreCaps
def hIO : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

structure Input where
  fd : Fd
  borrowed : Bool

def stdinHandle : Input := ⟨0, true⟩

def openInput (name : Operand) : Calls (Ret Input) :=
  if name.isStdin then pure (.ok stdinHandle)
  else do
    let r ← FreeSys.call (PolyOp.acquire (.openFile none name.raw { cloexec := true } 0)).toSys hFs
    return r.map fun fd => ⟨fd, false⟩

def closeInput (src : Input) : Calls Unit := do
  if !src.borrowed then
    let _ ← FreeSys.call (PolyOp.release (.fd src.fd)).toSys hIO
  return ()

def pull (fd n : Nat) : Calls (Ret ByteArray) :=
  FreeSys.call (PolyOp.observe (.stream fd n none)).toSys hIO

def push (fd : Fd) (bs : ByteArray) : Calls (Ret Nat) :=
  FreeSys.call (PolyOp.mutate (.stream fd bs none)).toSys hIO

def args : Calls (Ret (List Bytes)) :=
  FreeSys.call (PolyOp.getAttr .args).toSys hEnv

def invocationName : Calls String := do
  let r ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  if let .ok full := r then
    if let some last := (full.splitOn (47 : UInt8)).getLast? then
      if !last.isEmpty then return (Operand.fromRaw last).text
  return "executable"

def osMessage (e : Errno) : String :=
  let gloss := match e with
    | .ENOENT => "No such file or directory"
    | .EACCES => "Permission denied"
    | .EISDIR => "Is a directory"
    | .ENOTDIR => "Not a directory"
    | .ELOOP => "Too many levels of symbolic links"
    | .ENAMETOOLONG => "File name too long"
    | .EINVAL => "Invalid argument"
    | .EPERM => "Operation not permitted"
    | .EIO => "Input/output error"
    | .EINTR => "Interrupted system call"
    | .EBADF => "Bad file descriptor"
    | .EPIPE => "Broken pipe"
    | .ENOSPC => "No space left on device"
    | .EAGAIN => "Resource temporarily unavailable"
    | .ENXIO => "No such device or address"
    | .EMFILE => "Too many open files"
    | .EOPNOTSUPP => "Operation not supported"
    | .EROFS => "Read-only file system"
    | .EEXIST => "File exists"
    | .EXDEV => "Invalid cross-device link"
    | .ESPIPE => "Illegal seek"
    | .ENOTEMPTY => "Directory not empty"
    | .ECONNREFUSED => "Connection refused"
    | .ETIMEDOUT => "Connection timed out"
    | .ENOTTY => "Inappropriate ioctl for device"
    | .ERANGE => "Numerical result out of range"
    | .ENOTCONN => "Transport endpoint is not connected"
    | .EISCONN => "Transport endpoint is already connected"
    | .ENOTSOCK => "Socket operation on non-socket"
    | .ESRCH => "No such process"
    | .ECHILD => "No child processes"
    | .ENOSYS => "Function not implemented"
    | .EADDRINUSE => "Address already in use"
    | .other 12 => "Cannot allocate memory"
    | .other 19 => "No such device"
    | .other 23 => "Too many open files in system"
    | .other 27 => "File too large"
    | .other 75 => "Value too large for defined data type"
    | .other n => "Unknown error " ++ toString n
  gloss ++ " (os error " ++ toString e.code ++ ")"

def lookup (env : List (Bytes × Bytes)) (name : String) : String :=
  match env.find? (fun kv => kv.1 == bytes name) with
  | none => ""
  | some (_, v) => (String.fromUTF8? v.toByteArray).getD ""

def useAnsi (env : List (Bytes × Bytes)) (tty : Bool) : Bool :=
  let v := lookup env
  (v "NO_COLOR").isEmpty &&
    (!(v "CLICOLOR_FORCE").isEmpty ||
     (tty && v "CLICOLOR" != "0" && (v "TERM" != "dumb" || !(v "CLICOLOR").isEmpty)))

def workerLimit (opts : Options) : Calls Nat := do
  if opts.noMmap then return 1
  if opts.numThreads != 0 then return opts.numThreads
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  if let .ok kvs := env then
    let value := lookup kvs "RAYON_NUM_THREADS"
    let dec := if value.startsWith "+" then (value.drop 1).toString else value
    if let some n := dec.toNat? then
      if n > 0 && n ≤ 18446744073709551615 then return n
  let si ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  match si with
  | .ok info => return max 1 info.cpuCount
  | _ => return 1

structure Layout where
  width : Nat
  ansi : Bool

def layout (fd : Fd) : Calls Layout := do
  let er ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let tr ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty
  let tty := match tr with | .ok b => b | _ => false
  let env := match er with | .ok es => es | _ => []
  let cols := ((lookup env "COLUMNS").toNat?).getD 100
  if tty then
    let wr ← FreeSys.call (PolyOp.getAttr (.ttyWinsize fd)).toSys hTty
    if let .ok w := wr then
      if w.cols != 0 then return ⟨w.cols, useAnsi env tty⟩
  return ⟨cols, useAnsi env tty⟩

end B3sum.Platform
