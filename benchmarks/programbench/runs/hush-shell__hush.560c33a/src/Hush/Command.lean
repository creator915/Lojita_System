import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Hush.Types
import Hush.CmdFS
import Hush.CmdWords
import Hush.CmdPlan
import Hush.CmdExec
namespace Hush.Command
open LojitaCtx.Posix Hush.Types Hush.CmdFS Hush.CmdWords Hush.CmdPlan Hush.CmdExec

structure CmdResult where
  out : String := ""
  err : String := ""
  status : Nat := 0
  panic : String := ""
  message : String := ""
  pos : Pos := {}
  failures : List Problem := []
  deriving Inhabited

def typeError (shown : String) : String :=
  "value (" ++ shown ++ ") has unexpected type, expected nil, bool, int, float, byte or string"

def position (file : String) (p : Pos) : String := file ++ " (" ++ loc p ++ ")"

private def result (file out err : String) (es : List Problem) : CmdResult :=
  let first := (es.find? (·.isPanic)).orElse (fun _ => es.head?)
  match first with
  | none => {out, err}
  | some f =>
    {out, err, status := f.status, message := f.message, pos := f.pos, failures := es,
     panic := if f.isPanic then "Panic in " ++ position file f.pos ++ ": " ++ f.message else ""}

private def readyJob (env : Env) (resolve : Resolver) (rev : List Ready) :
    List Stage → Act (Except (Problem × Bool) (List Ready))
  | [] => pure (.ok rev.reverse)
  | s :: ss => do
    match ← prepare env resolve s with
    | .error e => return .error (e, s.tolerate)
    | .ok r => readyJob env resolve (r :: rev) ss

private def currentPwd (env : Env) : Act Env := do
  match ← syscall (α := Bytes) (FreeSys.call (PolyOp.getAttr .cwd).toSys fsCap) with
  | .ok bs => return putEnv env "PWD" (decode bs.toByteArray)
  | .error _ => return env

private def didCd : List Ready → Bool
  | [s] => s.argv.head? == some "cd"
  | _ => false

-- Expand per job, not per block: cd, file creation, and failure short circuits
-- affect whether and where a later glob/interpolation is evaluated.
private def jobs (env : Env) (resolve : Resolver) (output errorFd : Fd) (rev : List Problem) :
    List (List Stage) → Act (List Problem)
  | [] => pure rev.reverse
  | j :: rest => do
    match ← readyJob env resolve [] j with
    | .error (e,tolerate) =>
      if e.isPanic || !tolerate then return (e :: rev).reverse
      jobs env resolve output errorFd (e :: rev) rest
    | .ok ss =>
      let report ← stages none output errorFd ss
      let acc := report.issues.reverse ++ rev
      if report.stop || rest.isEmpty then return acc.reverse
      let env ← if didCd ss && report.issues.isEmpty then
          currentPwd (match envVal env "PWD" with | some p => putEnv env "OLDPWD" p | none => env)
        else pure env
      jobs env resolve output errorFd acc rest

private def captured (file : String) (p : Pos) (action : Fd → Fd → Act (List Problem)) : Act CmdResult := do
  match ← spool with
  | .error e => return result file "" "" [osProblem p e]
  | .ok outFd =>
    match ← spool with
    | .error e =>
      closeFd outFd
      return result file "" "" [osProblem p e]
    | .ok errFd =>
      let es ← action outFd errFd
      let output ← readSpool outFd
      closeFd outFd
      let errorOutput ← readSpool errFd
      closeFd errFd
      let out := output.toOption.getD ""
      let err := errorOutput.toOption.getD ""
      let es := match output with | .error e => es ++ [osProblem p e] | .ok _ => es
      let es := match errorOutput with | .error e => es ++ [osProblem p e] | .ok _ => es
      return result file out err es

private def isolatedCwd (file : String) (p : Pos) (action : Act (List Problem)) : Act CmdResult := do
  match ← openFd "." {directory := true} with
  | .error e => return result file "" "" [osProblem p e]
  | .ok fd =>
    let es ← action
    let restored ← syscall (FreeSys.call (PolyOp.setAttr (.chdir (.fd fd))).toSys fsCap)
    closeFd fd
    match restored with
    | .ok () => return result file "" "" es
    | .error e => return result file "" "" (es ++ [osProblem p e])

-- The checked resolver returns a panic *body*, or zero or more literal argv
-- elements. No whitespace splitting, shell quoting, or shell invocation occurs.
def runChecked (cmd : Node) (resolve : String → Except String (List String)) (file : String) (overrideEnv : Option Env := none) :
    FreeSys CoreCaps CmdResult := do
  match parseJobs cmd with
  | .error e => return result file "" "" [e]
  | .ok [] => return {}
  | .ok js =>
    match ← (match overrideEnv with | some e => pure (.ok e) | none => getEnv) with
    | .error e => return result file "" "" [osProblem cmd.pos e]
    | .ok initial =>
      let env ← currentPwd initial
      let act := fun outFd errFd => jobs env resolve outFd errFd [] js
      if cmd.val == "${" then captured file cmd.pos act
      else if cmd.val == "&{" then isolatedCwd file cmd.pos (act 1 2)
      else return result file "" "" (← act 1 2)

def run (cmd : Node) (resolve : String → List String) (file : String) :
    FreeSys CoreCaps CmdResult :=
  runChecked cmd (fun name => .ok (resolve name)) file

end Hush.Command

