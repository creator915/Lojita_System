import Dutree.Types
import Dutree.Colors
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Dutree.Runtime
open Dutree.Types LojitaCtx.Posix

private def hEnv : .envCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
private def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
private def hIo : .fdIoCap ∈ CoreCaps := .head _

structure Invocation where
  program : String
  args : List String
  width : Nat
  pid : Nat
  palette : Dutree.Colors.Palette

private def stringOf (bs : Bytes) : String :=
  (String.fromUTF8? bs.toByteArray).getD "�"

def invocation : FreeSys CoreCaps Invocation := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let procInfo : Ret SysInfo ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let p ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let w ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  let tty : Ret Bool ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let env : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let colors := match env with
    | .ok vars => vars.filterMap (fun (k,v) =>
        let key := stringOf k
        if ["LS_COLORS", "NO_COLOR", "CLICOLOR", "CLICOLOR_FORCE"].contains key then
          some (key, stringOf v) else none)
    | _ => []
  return {
    palette := Dutree.Colors.palette (match tty with | .ok t => t | _ => false) colors
    program := match p with | .ok bs => stringOf bs | _ => "dutree"
    pid := match procInfo with | .ok proc => proc.pid | _ => 0
    args := match a with | .ok args => args.map stringOf | _ => []
    width := match w with | .ok sz => if sz.cols == 0 then 80 else sz.cols | _ => 80
  }

/-- Byte offset is preserved across short writes and interrupted system calls. -/
private def writeText (fd : Fd) (data : ByteArray) : PosixMachine CoreCaps Nat Bool where
  init := 0
  step := fun pos => do
    if pos >= data.size then return .inr true
    let bs := data.extract pos (min data.size (pos + 65536))
    let sent : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd bs none)).toSys hIo
    match sent with
    | .ok n => return if n > 0 && n ≤ bs.size then .inl (pos+n) else .inr false
    | .err .EINTR => return .inl pos
    | _ => return .inr false

def emit (r : Reply) :=
  (writeText 1 r.stdout.toUTF8).bind fun okOut =>
    (writeText 2 r.stderr.toUTF8).map fun okErr =>
      if okOut && okErr then r.code else (1 : UInt32)

def launch {S : Type} (run : Invocation → PosixMachine CoreCaps S Reply) :=
  ((PosixMachine.ofFree invocation).bind run).bind emit

end Dutree.Runtime
