import Elfcat.Types
import Elfcat.Parser
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Elfcat.Command
open Elfcat.Types Elfcat.Parser LojitaCtx.Posix

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def usage := "Usage: elfcat <filename>\nWrites <filename>.html to CWD.\n"

def errnoMessage (e : Errno) : String :=
  let what := match e.code with
    | 1 => "Operation not permitted"
    | 2 => "No such file or directory"
    | 4 => "Interrupted system call"
    | 5 => "Input/output error"
    | 6 => "No such device or address"
    | 9 => "Bad file descriptor"
    | 11 => "Resource temporarily unavailable"
    | 12 => "Cannot allocate memory"
    | 13 => "Permission denied"
    | 17 => "File exists"
    | 20 => "Not a directory"
    | 21 => "Is a directory"
    | 22 => "Invalid argument"
    | 23 => "Too many open files in system"
    | 24 => "Too many open files"
    | 26 => "Text file busy"
    | 27 => "File too large"
    | 28 => "No space left on device"
    | 30 => "Read-only file system"
    | 32 => "Broken pipe"
    | 36 => "File name too long"
    | 40 => "Too many levels of symbolic links"
    | 122 => "Disk quota exceeded"
    | n => "Unknown error " ++ toString n
  what ++ " (os error " ++ toString e.code ++ ")"

def asText (path : Bytes) := (String.fromUTF8? path.toByteArray).getD ""

inductive State where
  | start
  | openInput (path : Bytes)
  | reading (path : Bytes) (fd : Fd) (acc : ByteArray)
  | decode (path : Bytes) (bytes : ByteArray)
  | openOutput (path : Bytes) (doc : ByteArray)
  | writing (fd : Fd) (owned : Bool) (text : ByteArray) (pos : Nat) (code : UInt32)
  deriving Inhabited

def say (fd : Fd) (s : String) (rc : UInt32) : Sum State UInt32 :=
  .inl (.writing fd false s.toUTF8 0 rc)

def readErr (path : Bytes) (e : Errno) : Sum State UInt32 :=
  say 2 ("Failed to read file \"" ++ asText path ++ "\": " ++ errnoMessage e ++ "\n") 1

def writeErr (e : Errno) : Sum State UInt32 :=
  say 2 ("Failed to write report: " ++ errnoMessage e ++ "\n") 1

def closeFd (fd : Fd) := FreeSys.call (Δ := CoreCaps) (PolyOp.release (.fd fd)).toSys hIo

abbrev Renderer := String → String → Elf → String

def step (render : Renderer) : State → FreeSys CoreCaps (Sum State UInt32)
  | .start => do
    let ar : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    match ar with
    | .ok [path] =>
      let a := asText path
      if a == "-h" || a == "--help" then return say 1 usage 0
      if a == "-v" || a == "--version" then return say 1 "elfcat 0.1.10\n" 0
      return .inl (.openInput path)
    | _ => return say 1 usage 1
  | .openInput path => do
    match ← FreeSys.call (PolyOp.acquire (.openFile none path {cloexec := true} 0)).toSys hFs with
    | .ok fd => return .inl (.reading path fd ByteArray.empty)
    | .err .EINTR => return .inl (.openInput path)
    | .err e => return readErr path e
    | .wouldBlock _ => return readErr path .EAGAIN
  | .reading path fd acc => do
    let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
    match r with
    | .ok bs =>
      if bs.size != 0 then return .inl (.reading path fd (acc ++ bs))
      let _ ← closeFd fd
      return .inl (.decode path acc)
    | .err .EINTR => return .inl (.reading path fd acc)
    | .err e =>
      let _ ← closeFd fd
      return readErr path e
    | .wouldBlock _ =>
      let _ ← closeFd fd
      return readErr path .EAGAIN
  | .decode path bs => do
    match parse bs with
    | .error e =>
      let pid ← match e with
        | .format _ => pure 0
        | .bounds _ _ => do
          match ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv with
          | .ok si => pure si.pid
          | _ => pure 0
      return say 2 (e.message pid) e.code
    | .ok e =>
      let base := (LojitaCtx.Io.FsLib.parentAndName path).2
      let doc := render (asText path) (asText base) e
      return .inl (.openOutput (base ++ [46,104,116,109,108]) doc.toUTF8)
  | .openOutput path doc => do
    match ← FreeSys.call (PolyOp.acquire (.openFile none path
             {access := .writeOnly, create := true, trunc := true, cloexec := true} 0o666)).toSys hFs with
    | .ok fd => return .inl (.writing fd true doc 0 0)
    | .err .EINTR => return .inl (.openOutput path doc)
    | .err e => return writeErr e
    | .wouldBlock _ => return writeErr .EAGAIN
  | .writing fd owned doc pos code => do
    if pos >= doc.size then
      if owned then
        let cr ← closeFd fd
        if let .err e := cr then return writeErr e
      return .inr code
    let chunk := doc.extract pos (min doc.size (pos+131072))
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo
    let next (e : Errno) : Sum State UInt32 := if owned then writeErr e else .inr 1
    match r with
    | .ok n =>
      if n == 0 || n > chunk.size then
        if owned then let _ ← closeFd fd
        return next .EIO
      return .inl (.writing fd owned doc (pos+n) code)
    | .err .EINTR => return .inl (.writing fd owned doc pos code)
    | .err e =>
      if owned then let _ ← closeFd fd
      return next e
    | .wouldBlock _ =>
      if owned then let _ ← closeFd fd
      return next .EAGAIN

def run (render : Renderer) : PosixMachine CoreCaps State UInt32 :=
  ⟨.start, step render⟩

end Elfcat.Command
