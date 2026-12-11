import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Age.Types
import Age.Stream
import Age.Plugin
namespace Age.Runtime

open Age.Types LojitaCtx.Posix

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

inductive Script (α : Type) where
  | done (result : α)
  | request {cls : OpClass} (op : PolyOp cls) (h : op.cap ∈ CoreCaps)
      (next : Ret op.Result → Script α)
  | pluginTask (st : Age.Plugin.PluginState)
      (advance : Age.Plugin.PluginState → FreeSys CoreCaps (Age.Plugin.PluginState ⊕ Except String Age.Plugin.Wrapped))
      (next : Except String Age.Plugin.Wrapped → Script α)
  | transfer (st : Age.Stream.State)
      (advance : Age.Stream.State → FreeSys CoreCaps (Age.Stream.State ⊕ Except String Age.Stream.Value))
      (next : Except String Age.Stream.Value → Script α)
  | readEnd (fd : Fd) (acc : ByteArray) (limit : Nat) (next : Ret Data → Script α)
  | writeEnd (fd : Fd) (data : ByteArray) (pos : Nat) (next : Ret Unit → Script α)

def Script.seq (s : Script α) (f : α → Script β) : Script β :=
  match s with
  | .done a => f a
  | .request op h k => .request op h fun x => (k x).seq f
  | .pluginTask state step k => .pluginTask state step fun v => (k v).seq f
  | .transfer state step k => .transfer state step fun v => (k v).seq f
  | .readEnd fd a l k => .readEnd fd a l fun x => (k x).seq f
  | .writeEnd fd d p k => .writeEnd fd d p fun x => (k x).seq f

def scriptMonad : Monad Script where
  pure := .done
  bind := Script.seq

def perform {cls} (op : PolyOp cls) (h : op.cap ∈ CoreCaps) : Script (Ret op.Result) :=
  .request op h .done

def runStep : Script α → FreeSys CoreCaps (Script α ⊕ α)
  | .done x => pure (.inr x)
  | .request op h k => do
    return .inl (k (← FreeSys.call op.toSys h))
  | .pluginTask state step k => do
    match ← step state with
    | .inl s => return .inl (.pluginTask s step k)
    | .inr v => return .inl (k v)
  | .transfer state step k => do
    match ← step state with
    | .inl s => return .inl (.transfer s step k)
    | .inr v => return .inl (k v)
  | .readEnd fd acc limit k => do
    if limit > 0 && acc.size >= limit then return .inl (k (.ok acc.data.toList))
    let count := if limit == 0 then 65536 else min 65536 (limit - acc.size)
    let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd count none)).toSys hIo
    match r with
    | .ok bs =>
      if bs.size == 0 then return .inl (k (.ok acc.data.toList))
      return .inl (.readEnd fd (acc ++ bs) limit k)
    | .err .EINTR => return .inl (.readEnd fd acc limit k)
    | .err e => return .inl (k (.err e))
    | .wouldBlock w => return .inl (k (.wouldBlock w))
  | .writeEnd fd d pos k => do
    if pos >= d.size then return .inl (k (.ok ()))
    let chunk := d.extract pos (min d.size (pos+65536))
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo
    match r with
    | .ok n =>
      if n == 0 || n > chunk.size then return .inl (k (.err .EIO))
      return .inl (.writeEnd fd d (pos+n) k)
    | .err .EINTR => return .inl (.writeEnd fd d pos k)
    | .err e => return .inl (k (.err e))
    | .wouldBlock w => return .inl (k (.wouldBlock w))

def machine (s : Script α) : PosixMachine CoreCaps (Script α) α := ⟨s, runStep⟩

def runPlugin (m : PosixMachine CoreCaps Age.Plugin.PluginState (Except String Age.Plugin.Wrapped)) :
    Script (Except String Age.Plugin.Wrapped) := .pluginTask m.init m.step .done

def readFd (fd : Fd) (limit : Nat := 0) : Script (Ret Data) := .readEnd fd ByteArray.empty limit .done
def writeFd (fd : Fd) (d : Data) : Script (Ret Unit) := .writeEnd fd d.toByteArray 0 .done
def printFd (fd : Fd) (s : String) : Script Unit :=
  letI := scriptMonad
  do
    let _ ← writeFd fd (bytes s)
    pure ()

def errMsg : Errno → String
  | .ENOENT => "no such file or directory"
  | .ENXIO => "no such device or address"
  | .EACCES => "permission denied"
  | .EPERM => "operation not permitted"
  | .EISDIR => "is a directory"
  | .ENOTDIR => "not a directory"
  | .EROFS => "read-only file system"
  | .EEXIST => "file exists"
  | .EINVAL => "invalid argument"
  | .EINTR => "interrupted system call"
  | .ELOOP => "too many levels of symbolic links"
  | .EIO => "input/output error"
  | .EAGAIN => "resource temporarily unavailable"
  | .EBADF => "bad file descriptor"
  | .ENOSPC => "no space left on device"
  | .EPIPE => "broken pipe"
  | .ENAMETOOLONG => "file name too long"
  | .ENOTTY => "inappropriate ioctl for device"
  | e => "errno " ++ toString e.code

abbrev Run := ExceptT String Script

def runStream (m : Age.Stream.Machine) : Run Age.Stream.Value :=
  ExceptT.mk (.transfer m.init m.step .done)

def result (r : Ret α) (label : String) : Run α :=
  letI := scriptMonad
  match r with
  | .ok x => pure x
  | .err e => throw (label ++ errMsg e)
  | .wouldBlock _ => throw (label ++ errMsg .EAGAIN)

def checked (x : Except String α) : Run α :=
  letI := scriptMonad
  match x with
  | .ok a => pure a
  | .error e => throw e

def openFd (path : String) (flags : OpenFlags := {}) (mode : Nat := 0) : Script (Ret Fd) :=
  perform (.acquire (.openFile none (bytes path) { flags with cloexec := true } mode)) hFs

def closeFd (fd : Fd) : Script Unit :=
  letI := scriptMonad
  do
    let _ ← perform (.release (.fd fd)) hIo
    pure ()

def withClose (fd : Fd) (own : Bool) (s : Run α) : Run α :=
  letI := scriptMonad
  ExceptT.mk do
    let r ← s.run
    if own then closeFd fd
    return r

def entropy (n : Nat) : Run Data :=
  letI := scriptMonad
  do
    let r ← perform (.observe (.entropy n)) hClock
    let v ← result r "reading system entropy: "
    if v.size != n then throw "short read from system entropy source"
    return v.data.toList

def isTTY (fd : Fd) : Script Bool :=
  letI := scriptMonad
  do
    match ← perform (.getAttr (.isatty fd)) hTty with
    | .ok b => pure b
    | _ => pure false

def readPassword (prompt : String) : Run Data :=
  letI := scriptMonad
  do
    let stdinIsTty ← isTTY 0
    let opened ← if stdinIsTty then pure (.ok 0 : Ret Fd) else openFd "/dev/tty" {access := .readWrite}
    let fd ← result opened "standard input is not a terminal, and /dev/tty is not available: open /dev/tty: "
    withClose fd (!stdinIsTty) do
      let old ← result (← perform (.getAttr (.ttyAttr fd)) hTty) "tcgetattr: "
      let _ ← result (← perform (.setAttr (.ttyAttr fd .now {old with echo := false, icanon := true})) hTty) "tcsetattr: "
      printFd (if stdinIsTty then 2 else fd) prompt
      let rd ← perform (.observe (.stream fd 65536 none)) hIo
      let _ ← perform (.setAttr (.ttyAttr fd .now old)) hTty
      printFd (if stdinIsTty then 2 else fd) "\r\n\x1b[F\x1b[K"
      let ba ← result rd "reading passphrase: "
      return ba.data.toList.takeWhile fun b => b != 10 && b != 13

def wrapError (label : String) (s : Run α) : Run α :=
  letI := scriptMonad
  ExceptT.mk do
    match ← s.run with
    | .ok x => return .ok x
    | .error e => return .error (label ++ e)

end Age.Runtime
