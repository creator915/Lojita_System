import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Tty
import Hexyl.Types
import Hexyl.Texts
import Hexyl.Settings
import Hexyl.Stream
namespace Hexyl.Runtime

open LojitaCtx.Posix
open Hexyl.Types (Options Command)
open Hexyl.Settings (Display)
open Hexyl.Stream (Printer)

private def ioCap : .fdIoCap ∈ CoreCaps := .head _
private def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def ttyCap : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
private def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def decode (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD "�"

structure SeekPlan where
  block : Nat := 512
  delta : Int := 0
  whence : Option Whence := none

/-- Pure interfaces at the points where the CLI depends on successful file open and seek. -/
structure Interface where
  parse : List String → Command
  planSeek : Options → Except String (Option SeekPlan)
  printer : Options → Display → Nat → Nat → Except String (Printer × Option Nat)
  legend : Options → Display → String

structure Input where
  fd : Fd
  owned : Bool

def Input.closeFd (s : Input) : Option Fd := if s.owned then some s.fd else none

inductive Phase where
  | init
  | openInput (o : Options) (d : Display)
  | setup (o : Options) (d : Display) (src : Input)
  | seek (o : Options) (d : Display) (src : Input) (plan : SeekPlan) (w : Whence)
  | skipBytes (o : Options) (d : Display) (src : Input) (block remaining skipped : Nat)
  | scan (src : Input) (p : Printer) (remaining : Option Nat)
  | finish (releaseFd : Option Fd) (rc : UInt32)

inductive State where
  | work (phase : Phase)
  | write (fd : Fd) (chunk : ByteArray) (next : Phase)

def output (fd : Fd) (s : String) (next : Phase) : State :=
  if s.isEmpty then .work next else .write fd s.toUTF8 next

private def failMsg (fd : Option Fd) (s : String) : State := output 2 s (.finish fd 1)

private def errorText : Errno → String
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .ELOOP => "Too many levels of symbolic links"
  | .ENAMETOOLONG => "File name too long"
  | .EBADF => "Bad file descriptor"
  | .EIO => "Input/output error"
  | .EINVAL => "Invalid argument"
  | .EPIPE => "Broken pipe"
  | .ENOSPC => "No space left on device"
  | .ENXIO => "No such device or address"
  | .EMFILE => "Too many open files"
  | .ESPIPE => "Illegal seek"
  | .EPERM => "Operation not permitted"
  | .EAGAIN => "Resource temporarily unavailable"
  | .ETIMEDOUT => "Connection timed out"
  | _ => "Unknown error"

private def osError (e : Errno) : String :=
  "Error: " ++ errorText e ++ " (os error " ++ toString e.code ++ ")\n"

private def readDisplay : FreeSys CoreCaps Display := do
  let envRes ← FreeSys.call (PolyOp.getAttr .environ).toSys envCap
  let env := match envRes with
    | .ok kv => kv.filterMap fun (k,v) =>
      let name := decode k
      if name.startsWith "HEXYL_" || name == "NO_COLOR" then some (name, decode v) else none
    | _ => []
  let term ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys ttyCap
  let sizeOfFd := fun fd => FreeSys.call (PolyOp.getAttr (.ttyWinsize fd)).toSys ttyCap
  let size ← sizeOfFd 1
  let width ← match size with
    | .ok w => pure w.cols
    | _ => do
      match ← sizeOfFd 2 with
      | .ok w => pure w.cols
      | _ =>
        match ← sizeOfFd 0 with
        | .ok w => pure w.cols
        | _ => pure 80
  return {env, width, tty := match term with | .ok v => v | _ => false}

private def seekError : String :=
  "Error: Failed to jump to the desired input position. This could be caused by a negative offset that is too large or by an input that is not seek-able (e.g. if the input comes from a pipe).\n"

private def beginScan (api : Interface) (o : Options) (d : Display)
    (src : Input) (block pos : Nat) : State :=
  match api.printer o d block pos with
  | .error msg => failMsg src.closeFd msg
  | .ok (p, n) => output 1 p.heading (.scan src p n)

private def ownedBy : Phase → Option Fd
  | .scan src .. | .setup _ _ src | .seek _ _ src .. | .skipBytes _ _ src .. => src.closeFd
  | .finish fd _ => fd
  | _ => none

private def awaitReady (fd events : Nat) (retry : State) : FreeSys CoreCaps State := do
  let _ ← FreeSys.call (PolyOp.await (.poll [{fd, events}] none false)).toSys ioCap
  return retry

private def work (api : Interface) (phase : Phase) : FreeSys CoreCaps (State ⊕ UInt32) := do
  match phase with
  | .init =>
    let .ok raw ← FreeSys.call (PolyOp.getAttr .args).toSys envCap
      | return .inl (failMsg none "Error: Could not read command line\n")
    match api.parse (raw.map decode) with
    | .help longForm => return .inl (output 1 (if longForm then Hexyl.Texts.help else Hexyl.Texts.shortHelp) (.finish none 0))
    | .version => return .inl (output 1 Hexyl.Texts.version (.finish none 0))
    | .error s => return .inl (output 2 s (.finish none 2))
    | .run o =>
      let d ← readDisplay
      if o.printTable then return .inl (output 1 (api.legend o d) (.finish none 0))
      if let some shell := o.completion then return .inl (output 1 (Hexyl.Texts.completion shell) (.finish none 0))
      return .inl (.work (.openInput o d))
  | .openInput o d =>
    if let some file := o.file then
      match ← FreeSys.call (PolyOp.acquire (.openFile none file.toUTF8.data.toList {cloexec := true} 0)).toSys fsCap with
      | .ok fd =>
        match ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys ioCap with
        | .ok st =>
          if st.kind == .directory then
            return .inl (failMsg (some fd) ("Error: '" ++ file ++ "' is a directory.\n"))
        | _ => pure ()
        return .inl (.work (.setup o d ⟨fd, true⟩))
      | .err .EINTR => return .inl (.work phase)
      | .err e => return .inl (failMsg none (osError e))
      | .wouldBlock _ => return .inl (failMsg none (osError .EAGAIN))
    else return .inl (.work (.setup o d ⟨0, false⟩))
  | .setup o d src =>
    match api.planSeek o with
    | .error msg => return .inl (failMsg src.closeFd msg)
    | .ok none => return .inl (.work (.finish src.closeFd 0))
    | .ok (some plan) =>
      match plan.whence with
      | some w => return .inl (.work (.seek o d src plan w))
      | none => return .inl (beginScan api o d src plan.block 0)
  | .seek o d src plan w =>
    -- Standard input is a stream even when its OS descriptor happens to refer
    -- to a regular file. A named input, including /dev/stdin, supports seek.
    if !src.owned then
      match w with
      | .end => return .inl (failMsg none seekError)
      | _ => return .inl (.work (.skipBytes o d src plan.block plan.delta.toNat 0))
    match ← FreeSys.call (PolyOp.setAttr (.seek src.fd plan.delta w)).toSys ioCap with
    | .ok pos => return .inl (beginScan api o d src plan.block pos)
    | .err .EINTR => return .inl (.work phase)
    | _ =>
      match w with
      | .end => return .inl (failMsg src.closeFd seekError)
      | _ => return .inl (.work (.skipBytes o d src plan.block plan.delta.toNat 0))
  | .skipBytes o d src block rem skipped =>
    if rem == 0 then return .inl (beginScan api o d src block skipped)
    match ← FreeSys.call (PolyOp.observe (.stream src.fd (min rem 65536) none)).toSys ioCap with
    | .ok bs =>
      if bs.isEmpty then return .inl (beginScan api o d src block skipped)
      return .inl (.work (.skipBytes o d src block (rem-bs.size) (skipped+bs.size)))
    | .err .EINTR => return .inl (.work phase)
    | .err .EAGAIN | .wouldBlock _ => return .inl (← awaitReady src.fd 1 (.work phase))
    | .err _ => return .inl (failMsg src.closeFd seekError)
  | .scan src p remaining =>
    let n := min 4096 (remaining.getD 4096)
    let done := fun _ : Unit => output 1 p.finish (.finish src.closeFd 0)
    if n == 0 then return .inl (done ())
    match ← FreeSys.call (PolyOp.observe (.stream src.fd n none)).toSys ioCap with
    | .ok bs =>
      if bs.isEmpty then return .inl (done ())
      let (p', s) := p.feed bs.data.toList
      return .inl (output 1 s (.scan src p' (remaining.map (· - bs.size))))
    | .err .EINTR => return .inl (.work phase)
    | .err .EAGAIN | .wouldBlock _ => return .inl (← awaitReady src.fd 1 (.work phase))
    | .err e => return .inl (failMsg src.closeFd (osError e))
  | .finish fd rc =>
    if let some f := fd then
      let _ ← FreeSys.call (PolyOp.release (.fd f)).toSys ioCap
    return .inr rc

def machine (api : Interface) : PosixMachine CoreCaps State UInt32 :=
  ⟨.work .init, fun
    | .work phase => work api phase
    | .write fd chunk next => do
      match ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys ioCap with
      | .ok count =>
        let n : Nat := count
        if n == 0 then return .inl (.work (.finish (ownedBy next) 1))
        if n >= chunk.size then return .inl (.work next)
        else return .inl (.write fd (chunk.extract n chunk.size) next)
      | .err .EINTR => return .inl (.write fd chunk next)
      | .err .EAGAIN | .wouldBlock _ => return .inl (← awaitReady fd 4 (.write fd chunk next))
      | .err .EPIPE => return .inl (.work (.finish (ownedBy next) 0))
      | .err _ => return .inl (.work (.finish (ownedBy next) 1))⟩

end Hexyl.Runtime
