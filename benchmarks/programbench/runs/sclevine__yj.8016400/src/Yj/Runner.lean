import Yj.Types
import Yj.Cli
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Yj.Runner
open LojitaCtx.Posix Yj.Cli

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

inductive State where
  | start
  | readInput (mode : Mode) (acc : ByteArray)
  | writeOutput (code : UInt32) (data : ByteArray) (offset : Nat)

def emit (code : UInt32) (s : String) : State := .writeOutput code s.toUTF8 0
def asString (bs : Bytes) := (String.fromUTF8? bs.toByteArray).getD ""
def readCommand : FreeSys CoreCaps Action := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let n ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let cmd := match n with | .ok b => asString b | _ => "yj"
  match a with
  | .ok args => return parseArgs cmd (args.map asString)
  | _ => return .failure "Error: could not read command line\n"

def onReady (fd events : Nat) (s : State) : FreeSys CoreCaps (State ⊕ UInt32) := do
  let r ← FreeSys.call (PolyOp.await (.poll [{fd, events}] none false)).toSys hIo
  match r with
  | .ok _ | .err .EINTR => return .inl s
  | _ => return .inr 1

def machine (convert : Mode → ByteArray → Except String String) : PosixMachine CoreCaps State UInt32 :=
  { init := .start
    step := fun
      | .start => do
        match ← readCommand with
        | .showText s => return .inl (emit 0 s)
        | .failure s => return .inl (emit 1 s)
        | .run mode => return .inl (.readInput mode ByteArray.empty)
      | .readInput m acc => do
        let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream 0 65536 none)).toSys hIo
        match r with
        | .ok b =>
          if b.isEmpty then
            match convert m acc with
            | .ok s => return .inl (emit 0 s)
            | .error s => return .inl (emit (if s.startsWith "panic: " then 2 else 1) (s ++ "\n"))
          else return .inl (.readInput m (acc ++ b))
        | .err .EINTR => return .inl (.readInput m acc)
        | .wouldBlock _ => onReady 0 1 (.readInput m acc)
        | _ => return .inl (emit 1 "Error reading stdin\n")
      | .writeOutput code b off => do
        if off >= b.size then return .inr code
        let fd := if code == 0 then 1 else 2
        let buf := b.extract off (min b.size (off + 65536))
        let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd buf none)).toSys hIo
        match r with
        | .ok n =>
          if n == 0 || n > buf.size then return .inr 1
          return .inl (.writeOutput code b (off+n))
        | .err .EINTR => return .inl (.writeOutput code b off)
        | .wouldBlock _ => onReady fd 4 (.writeOutput code b off)
        | _ => return .inr 1 }

end Yj.Runner
