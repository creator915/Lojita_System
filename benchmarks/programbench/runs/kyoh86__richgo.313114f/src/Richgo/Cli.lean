import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Richgo.Types
namespace Richgo.Cli
open LojitaCtx.Posix Richgo.Types

inductive Mode where
  | go
  | test
  | testfilter
  deriving Inhabited, BEq

/-- This is a drop-in wrapper for go, not an option parser. Only the first
    argument selects a richgo operation. Never re-tokenize the command line. -/
def modeOf : List Bytes → Mode
  | arg :: _ =>
    if arg == bytes "testfilter" then .testfilter
    else if arg == bytes "test" then .test
    else .go
  | [] => .go

structure Invocation where
  args : List Bytes := []
  env : Environment := []
  ttyOut : Bool := false
  ttyErr : Bool := false

def Invocation.color (i : Invocation) (dst : Fd) : Bool :=
  value i.env "RICHGO_FORCE_COLOR" == bytes "1" ||
    (if dst == 2 then i.ttyErr else i.ttyOut)

def Invocation.inspect : FreeSys CoreCaps Invocation := do
  let args : Ret (List Bytes) ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let env : Ret Environment ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let mode := match args with | .ok a => modeOf a | _ => Mode.go
  let outT : Ret Bool ← if mode != .go then
    FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty else pure (.ok false)
  let errT : Ret Bool ← if mode != .go then
    FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty else pure (.ok false)
  return {
    args := match args with | .ok as => as | _ => []
    env := match env with | .ok es => es | _ => []
    ttyOut := match outT with | .ok b => b | _ => false
    ttyErr := match errT with | .ok b => b | _ => false
  }

def panicText (env : Environment) (cause : String) : Bytes :=
  let level := value env "GOTRACEBACK"
  let trace := if level == bytes "none" || level == bytes "0" then ""
    else "\ngoroutine 1 [running]:\nmain.main()\n\tgithub.com/kyoh86/richgo/main.go:74 +0x465\n"
  bytes ("panic: " ++ cause ++ "\n" ++ trace)

end Richgo.Cli
