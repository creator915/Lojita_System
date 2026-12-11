import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import Seven.Types
import Seven.Cli
import Seven.Fs
import Seven.Display
namespace Seven.Console
open LojitaCtx.Posix Seven.Types Seven.Cli Seven.Fs

def fatal (o : Options) (code : UInt32) (msg : String) : M UInt32 := do
  printTo (errFd o) msg
  return code

def askPassword (o : Options) : M (Option Options) := do
  let fd := defaultFd o
  let ar : Ret Termios ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys Seven.Display.hTty
  if let .ok t := ar then
    let .ok () ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now {t with echo:=false})).toSys Seven.Display.hTty | return none
  printTo fd "\nEnter password:\n"
  let line ← getline
  if let .ok t := ar then
    let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now t)).toSys Seven.Display.hTty
    printTo fd "\n"
  return line.map (fun s => {o with switches:=o.switches.filter (fun w => !w.toLower.startsWith "-p") ++ ["-p" ++ s]})

def main (run : Options → M UInt32) : M UInt32 := do
  let argv ← args
  match splitArgs argv with
  | .error s => printTo 2 (cmdError s); return 7
  | .ok (ss,ns) =>
    let base : Options := {switches:=ss}
    if argv.isEmpty || ["-?","-h","--help"].any base.has then
      printTo 1 helpText
      return 0
    printTo (defaultFd base) (title base)
    match parse ss ns with
    | .error s => fatal base 7 (cmdError s)
    | .ok opt =>
      let t := forced opt
      let tags := ((((opt.val? "-t").getD "").toLower).splitOn ":").drop 1
      if tags.any (fun s => !(["e","a","r"].contains s || (s.startsWith "s" && (volSize? (s.drop 1).toString).isSome))) then return ← fatal opt 2 (genError "Unsupported archive type")
      if t != "" && t != "*" && t != "#" && !knownFmt t then return ← fatal opt 2 (genError "Unsupported archive type")
      let timed := opt.has "-bt"
      let t0 ← if timed then Seven.Display.procTimes else pure (0,0,0)
      let rc ← (do
        if opt.cmd == "i" then printTo (if defaultFd opt == 0 then 1 else defaultFd opt) infoText; return 0
        match ← expand opt with
        | .error err => fatal opt 7 (cmdError err)
        | .ok o => run o : M UInt32)
      if timed then Seven.Display.printTimes (defaultFd opt) t0 (← Seven.Display.procTimes)
      return rc

end Seven.Console
