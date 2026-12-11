import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Xcp.Types
import Xcp.Cli
import Xcp.Platform
import Xcp.Plan
import Xcp.Engine
import Xcp.Pool
namespace Xcp.Main
open LojitaCtx.Posix Xcp.Types Xcp.Platform

def startup : F (Except Output (Context × Invocation)) := do
  let args := value (← FreeSys.call (PolyOp.getAttr .args).toSys envCap) []
  let env := value (← FreeSys.call (PolyOp.getAttr .environ).toSys envCap) []
  let tty := value (← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys ttyCap) false
  let plainTerm := env.any (fun (k,v) => k == bytes "TERM" && v == bytes "dumb")
  let color := tty && !plainTerm && !env.any (fun (k,_) => k == bytes "NO_COLOR")
  let force := env.any (fun (k,v) => k == bytes "CLICOLOR_FORCE" && v != bytes "0" && !v.isEmpty)
  let noAnsi := env.any (fun (k,v) =>
    (k == bytes "NO_COLOR" && !v.isEmpty) || (k == bytes "CLICOLOR" && v == bytes "0"))
  let cliColor := !noAnsi && (force || (tty && !plainTerm))
  match Xcp.Cli.parse cliColor (args.map str) with
  | .error out => return .error out
  | .ok v =>
    let cwd := str (value (← FreeSys.call (PolyOp.getAttr .cwd).toSys fsCap) (bytes "."))
    let mut o := v.opts
    if o.workers == 0 then
      let sys := value (← FreeSys.call (PolyOp.getAttr .sysInfo).toSys envCap) {}
      o := { o with workers := max 1 sys.cpuCount }
    let mut width := 0
    if tty && !o.noProgress then
      let size := value (← FreeSys.call (PolyOp.getAttr (.ttyWinsize 2)).toSys ttyCap) {}
      width := size.cols
    let c : Context := { o, cwd, color, width, started := ← clock }
    if o.reflink == "never" then
      logLine c "WARN" "--reflink=never is selected, however the Linux kernel may override this."
    if o.noClobber && o.force then
      return .error (failure "Invalid arguments: --force and --noclobber cannot be set at the same time.")
    if v.paths.isEmpty && o.target.isNone then
      return .error (failure "Invalid arguments: Insufficient arguments")
    return .ok (c, v)

def manager :=
  (PosixMachine.ofFree startup).bind fun parsed =>
    let (c, v) := parsed.toOption.getD (default, default)
    (Xcp.Plan.prepare c v).bind fun plan =>
      Xcp.Engine.run c (match parsed with | .error err => .error err | .ok _ => plan)

def app := Xcp.Pool.route manager

end Xcp.Main
