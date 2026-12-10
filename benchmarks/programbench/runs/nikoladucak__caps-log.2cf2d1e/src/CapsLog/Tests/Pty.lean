import CapsLog.Types
import CapsLog.Runtime
import CapsLog.Boot
import CapsLog.Main
import CapsLog.Command
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
namespace CapsLog.Tests.Pty
open LojitaCtx.Posix CapsLog.Types CapsLog.Runtime

private def waitForText (master : Fd) (needle : String) : Job String := letI := workMonad; do
  loopJob ([] : Bytes) fun seen => do
    if seen.length > 500000 then throw "Excessive terminal transcript"
    let masks ← insist "poll test PTY" (← request (.await (.poll [{fd := master,events := 1}] (some 5000) false)) hIo)
    if !masks.any (· != 0) then throw ("PTY timeout awaiting " ++ needle)
    let b : ByteArray ← insist "read test PTY" (← request (.observe (.stream master 8192 none)) hIo)
    if b.isEmpty then throw "Unexpected EOF on test PTY"
    let acc := seen ++ b.data.toList
    let txt := stringOf acc
    return if txt.contains needle then .inr txt else .inl acc

def child (env : Env) : Job UInt32 := CapsLog.Command.execute CapsLog.Main.services env ["--log-dir-path","pty-journal"]

def dialogue (master slave : Fd) (old : Termios) : Job Unit := letI := workMonad; do
  let _ ← waitForText master "Password: "
  let attrs ← insist "check password tty" (← request (.getAttr (.ttyAttr slave)) hTty)
  if attrs.echo then throw "Password prompt left echo on"
  console master "public-fixture-secret\r"
  let painted ← waitForText master "December"
  if painted.contains "public-fixture-secret" then throw "Password echoed to terminal"
  if !painted.contains "Today is:" || !painted.contains "\x1b[?1049h" then throw "Missing alternate-screen year display"
  let editing ← insist "check raw input" (← request (.getAttr (.ttyAttr slave)) hTty)
  if editing.icanon || editing.echo then throw "Terminal was not in raw mode"
  console master "s"
  let _ ← waitForText master "Scratchpad"
  console master "q"
  let _ ← waitForText master "\x1b[?25h"
  let restored ← insist "check restored terminal" (← request (.getAttr (.ttyAttr slave)) hTty)
  if old != restored then throw "Original terminal attributes were not restored"

def parent : Job UInt32 := letI := workMonad; do
  let env := [("HOME","."),("TZ","UTC"),("PATH","/usr/bin:/bin"),("EDITOR","/bin/true")]
  let code ← CapsLog.Command.execute CapsLog.Main.services env
    ["--log-dir-path","pty-journal","--encrypt","--password","public-fixture-secret"]
  if code != 0 then throw "Failed to seed encrypted fixture"
  let (master,slave) ← insist "open PTY" (← request (.acquire (.ptyPair false true)) hTty)
  finallyJob (do
    let old ← insist "get original attrs" (← request (.getAttr (.ttyAttr slave)) hTty)
    let _ ← insist "resize fixture" (← request (.setAttr (.ttyWinsize slave {cols := 168,rows := 46})) hTty)
    let exe ← insist "locate self" (← request (.getAttr (.readlink none (bytes "/proc/self/exe"))) hFs)
    let spec : SpawnSpec := {
      program := exe
      argv := [exe,bytes "child"]
      envOverride := some (env.map fun (k,v) => (bytes k,bytes v))
      fdMap := [(slave,0),(slave,1),(slave,2)]
      controllingPty := some slave
      newProcessGroup := true }
    let fd ← insist "start TUI child" (← request (.acquire (.spawnChild spec)) hProc)
    finallyJob (do
      let r ← attempt (dialogue master slave old)
      if let .error _ := r then
        let _ ← request (.mutate (.signalChild fd 9 false)) hProc
      let status ← insist "reap TUI" (← request (.observe (.childReap fd false)) hProc)
      let _ ← checkE r
      match status with
      | some {status := .exited 0, ..} =>
        console 1 "PTY password/no-echo, full year, alternate screen, scratchpad and tty restoration passed\n"
        return 0
      | _ => throw "TUI child exited unsuccessfully") (closeFd fd)
    ) (finallyJob (closeFd slave) (closeFd master))

def command : Job UInt32 := letI := workMonad; do
  if (← CapsLog.Boot.args) == ["child"] then child (← CapsLog.Boot.environment) else parent

def app := (CapsLog.Boot.result command).machine

end CapsLog.Tests.Pty
