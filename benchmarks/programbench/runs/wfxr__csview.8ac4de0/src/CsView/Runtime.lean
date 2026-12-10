import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import CsView.Types
namespace CsView.Runtime

open LojitaCtx.Posix CsView.Types

def fdCap : Cap.fdIoCap ∈ CoreCaps := .head _
def fsCap : Cap.fsPathCap ∈ CoreCaps := .tail _ (.head _)
def envCap : Cap.envCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def osError (e : Errno) : String :=
  let what := match e with
    | .ENOENT => "No such file or directory"
    | .EISDIR => "Is a directory"
    | .ENOTDIR => "Not a directory"
    | .EACCES => "Permission denied"
    | .EPERM => "Operation not permitted"
    | .ENAMETOOLONG => "File name too long"
    | .ELOOP => "Too many levels of symbolic links"
    | .EBADF => "Bad file descriptor"
    | .EINTR => "Interrupted system call"
    | .EINVAL => "Invalid argument"
    | .EAGAIN => "Resource temporarily unavailable"
    | .ENOSPC => "No space left on device"
    | .EMFILE => "Too many open files"
    | .EPIPE => "Broken pipe"
    | .ENXIO => "No such device or address"
    | .EIO => "Input/output error"
    | _ => "Unknown error " ++ toString e.code
  "csview: " ++ what ++ " (os error " ++ toString e.code ++ ")\n"

abbrev PagerHandle := Option (Fd × Fd)
structure Sink where
  openOutput : Bool → FreeSys CoreCaps PagerHandle
  finishOutput : PagerHandle → FreeSys CoreCaps Unit

private inductive Destination where
  | unchecked
  | opened (pager : PagerHandle)

private def Destination.fd : Destination → Fd
  | .opened (some (w, _)) => w
  | _ => 1

private def Destination.handle : Destination → PagerHandle
  | .opened h => h
  | _ => none

structure Source (S : Type) where
  cfg : Config
  fd : Fd
  owned : Bool
  state : S

private inductive Continuation (S : Type) where
  | resume (src : Source S)
  | finish (err : String) (rc : UInt32)

inductive State (S : Type) where
  | arguments
  | inputFile (cfg : Config) (path : Bytes)
  | reading (source : Source S) (dest : Destination)
  | writing (dest : Destination) (data : ByteArray) (pos : Nat) (k : Continuation S)
  | stderr (err : ByteArray) (pos : Nat) (rc : UInt32)

private def closeInput (src : Source S) : FreeSys CoreCaps Unit := do
  if src.owned then
    let _ ← FreeSys.call (PolyOp.release (.fd src.fd)).toSys fdCap
    pure ()

private def writeFrom (fd : Fd) (data : ByteArray) (pos : Nat) : FreeSys CoreCaps (Ret Nat) :=
  let span := if pos == 0 && data.size <= 65536 then data else
    data.extract pos (min data.size (pos + 65536))
  show FreeSys CoreCaps (Ret Nat) from FreeSys.call (PolyOp.mutate (.stream fd span none)).toSys fdCap

private def afterWrite (sink : Sink) (dest : Destination) (k : Continuation S) :
    FreeSys CoreCaps (State S) := do
  match k with
  | .resume src => return .reading src dest
  | .finish err rc =>
    sink.finishOutput dest.handle
    return .stderr err.toUTF8 0 rc

private def onWriteError (sink : Sink) (dest : Destination) (k : Continuation S)
    (e : Errno) : FreeSys CoreCaps (State S) := do
  if let .resume src := k then closeInput src
  sink.finishOutput dest.handle
  if dest.handle.isSome && e == .EPIPE then return .stderr ByteArray.empty 0 0
  return .stderr (osError e).toUTF8 0 1

abbrev ChunkStep (S : Type) := Config → S → ByteArray → Bool → S × String × Option String

-- Input, layout and output advance in lockstep, retaining the decoder and
-- renderer between reads and draining a short write before reading again.
def machine (parseArgs : List String → CliResult) (initial : S) (advance : ChunkStep S)
    (sink : Sink) : PosixMachine CoreCaps (State S) UInt32 := ⟨.arguments, fun
  | .arguments => do
    match ← FreeSys.call (PolyOp.getAttr .args).toSys envCap with
    | .ok argv =>
      let args := argv.map fun v => (String.fromUTF8? v.toByteArray).getD "�"
      match parseArgs args with
      | .exit out err rc =>
        if out.isEmpty then return .inl (.stderr err.toUTF8 0 rc)
        return .inl (.writing (.opened none) out.toUTF8 0 (.finish err rc))
      | .run cfg =>
        match cfg.file with
        | some name =>
          let path := (args.zip argv).find? (fun (s, _) => s == name)
          return .inl (.inputFile cfg (path.map Prod.snd |>.getD name.toUTF8.data.toList))
        | none => return .inl (.reading ⟨cfg, 0, false, initial⟩ .unchecked)
    | .err e => return .inl (.stderr (osError e).toUTF8 0 1)
    | .wouldBlock _ => return .inl (.stderr (osError .EAGAIN).toUTF8 0 1)
  | .inputFile cfg path => do
    match ← FreeSys.call (PolyOp.acquire (.openFile none path {cloexec := true} 0)).toSys fsCap with
    | .ok fd => return .inl (.reading ⟨cfg, fd, true, initial⟩ .unchecked)
    | .err .EINTR => return .inl (.inputFile cfg path)
    | .err e => return .inl (.stderr (osError e).toUTF8 0 1)
    | .wouldBlock _ => return .inl (.stderr (osError .EAGAIN).toUTF8 0 1)
  | .reading src dest => do
    match ← FreeSys.call (PolyOp.observe (.stream src.fd 65536 none)).toSys fdCap with
    | .ok b =>
      let eof := b.isEmpty
      let (state', out, err) := advance src.cfg src.state b eof
      let k ← (if eof || err.isSome then do
        closeInput src
        pure (Continuation.finish (err.getD "") (if err.isSome then 1 else 0))
        else pure (.resume { src with state := state' }))
      if out.isEmpty then return .inl (← afterWrite sink dest k)
      let dest' ← (match dest with
        | .unchecked => do return Destination.opened (← sink.openOutput src.cfg.disablePager)
        | _ => pure dest)
      return .inl (.writing dest' out.toUTF8 0 k)
    | .err .EINTR => return .inl (.reading src dest)
    | err =>
      closeInput src
      sink.finishOutput dest.handle
      return .inl (.stderr (osError (match err with | .err e => e | _ => .EAGAIN)).toUTF8 0 1)
  | .writing dest data pos k => do
    match ← writeFrom dest.fd data pos with
    | .ok n =>
      if n == 0 then return .inl (← onWriteError sink dest k .EIO)
      if pos+n >= data.size then return .inl (← afterWrite sink dest k)
      return .inl (.writing dest data (pos+n) k)
    | .err .EINTR => return .inl (.writing dest data pos k)
    | .err e => return .inl (← onWriteError sink dest k e)
    | .wouldBlock _ => return .inl (← onWriteError sink dest k .EAGAIN)
  | .stderr bs pos rc => do
    if pos >= bs.size then return .inr rc
    match ← writeFrom 2 bs pos with
    | .ok n => if n > 0 then return .inl (.stderr bs (pos+n) rc) else return .inr 1
    | .err .EINTR => return .inl (.stderr bs pos rc)
    | _ => return .inr 1⟩

end CsView.Runtime
