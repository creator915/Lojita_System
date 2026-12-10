import Fine.Types
import Fine.Script
import Fine.Support
import Fine.Control
import Fine.Process
import Fine.Syntax
import Fine.Subst
import Fine.Glob
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
namespace Fine.Worker
open Fine.Script Fine.Support Fine.Control Fine.Types LojitaCtx.Posix
open Fine.Process (ShellState)

def privateKey := "FINE_INTERNAL"
def marker := (privateKey, "worker")
def workerEnv (env : Env) := marker :: env.filter (fun p => p.1 != privateKey)
def isWorker (env : Env) := env.lookup privateKey == some "worker"

def evalArgv (env : Env) (argv : List String) (input output orig : String) :=
  Fine.Process.measuredArgv env argv input output orig

-- The implicit command interpreter is another entry mode of this same static
-- binary. It has its own PID, rusage, working directory, stdin and streams.
def evalScript (env : Env) (cmd input output : String) :=
  evalArgv (workerEnv env) ["/proc/self/exe", "--internal-command", cmd] input output cmd

def syntaxErr (s : String) := "sh: 1: Syntax error: " ++ (if s == "missing closing quote" || s == "unterminated single quote" || s == "unterminated double quote" then "Unterminated quoted string" else s) ++ "\n"

def visible (pid : Nat) (sh : ShellState) : Env :=
  [("?",toString (if sh.last < 0 then 128-sh.last else sh.last)),("$",toString pid)] ++ sh.localVars ++ [("0","sh"),("#","0")] ++ sh.env

abbrev Checked := Except String ShellState
def line (pid : Nat) (st : Checked) (src : String) : F Checked := do
  let .ok sh := st | return st
  let env := visible pid sh
  let raw := src.trimAsciiStart.toString
  let negate := raw.startsWith "! " || raw.startsWith "!\t"
  let text := if negate then (raw.drop 1).toString else src
  let subst ← Fine.Subst.expand env text
  if let .error e := subst then return .error (syntaxErr e)
  let (env,fragment) := subst.toOption.getD (env,text)
  let expanded ← Fine.Glob.expand env fragment
  match Fine.Syntax.script env expanded with
  | .error e => return .error (syntaxErr e)
  | .ok cs =>
    let r ← Fine.Process.statement sh src cs
    if let .ok sh' := r then
      if sh'.cwd != sh.cwd then
        if let some path := sh'.cwd then
          let _ ← FreeSys.call (PolyOp.setAttr (.chdir (.path (b path)))).toSys fsCap
          pure ()
    return if negate then r.map (fun s => {s with last := if s.last == 0 then 1 else 0}) else r

def actions (pid : Nat) : Actions F Checked where
  execLine := line pid
  exitCode := fun | .error _ => 2 | .ok s => s.last
  stopped := fun | .error _ => true | .ok s => s.stopped
  success := fun r => r.map fun s => {s with last := 0}
  values := fun st vs => do
    let .ok sh := st | return []
    let env := visible pid sh
    let .ok (env,text) ← Fine.Subst.expand env ("v " ++ vs) | return []
    let expanded ← Fine.Glob.expand env text
    let .ok [ch] := Fine.Syntax.script env expanded | return []
    return (ch.pipeline.head?.map Cmd.args).getD [] |>.drop 1
  setVar := fun st k v => st.map fun sh =>
    {sh with localVars := (k,v) :: sh.localVars.filter (fun p => p.1 != k)}

abbrev Cursor := Fine.Control.ControlState Checked
def start (env : Env) (script : String) (locals : Env := []) : F (Except String (Nat × Cursor)) := do
  let t := Fine.Control.parse script
  if let .error msg := t then return .error (syntaxErr msg)
  let env := env.filter (fun p => p.1 != privateKey)
  let pwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys fsCap
  let env := match pwd with
    | .ok v => ("PWD",str v) :: env.filter (fun p => p.1 != "PWD")
    | _ => env
  let pid ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys envCap
  let sh : ShellState := { env := env, localVars := locals }
  return .ok ((match pid with | .ok a => a.pid | _ => 1), .ok sh, [.run (t.toOption.getD .skip)])

def resume (pid : Nat) (cursor : Cursor) : F (Cursor ⊕ Checked) :=
  let setCode := fun (s : Checked) (c : Int) => s.map fun sh => {sh with last := c}
  (Fine.Control.machineWithExitCode (actions pid) setCode .skip (.error "")).step cursor

private def readScriptBytes (fd : Fd) : Nat → List Bytes → F (Option String)
  | 0, chunks => return String.fromUTF8? chunks.reverse.flatten.toByteArray
  | n+1, chunks => do
    match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys fdCap with
    | .ok bs =>
      if bs.isEmpty then return String.fromUTF8? chunks.reverse.flatten.toByteArray
      readScriptBytes fd n (bs.data.toList::chunks)
    | _ => return none

def scriptFile (path : String) : F (Option String) := do
  let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none (b path) {cloexec := true} 0)).toSys fsCap
    | return none
  let r ← FreeSys.call (PolyOp.getAttr (.stat (.fd fd))).toSys fdCap
  let out ← (match r with
    | .ok st => readScriptBytes fd (st.size+1) []
    | _ => pure none)
  closeFd fd
  return out

def positional (path : String) (argv : List String) : Env :=
  [("0",path),("#",toString argv.length),("@",String.intercalate " " argv),("*",String.intercalate " " argv)] ++
    argv.zipIdx.map (fun (v,n) => (toString (n+1),v))

def status : Checked → CliExit
  | .error e => {code := 2, stderr := e}
  | .ok sh => {code := UInt32.ofNat (if sh.last < 0 then (128-sh.last).toNat else sh.last.toNat)}

-- A drainer never stores old chunks. Each blocking read runs in a separate
-- machine round; the benchmark, drainer, and timed parent can all progress.
def drain : PosixMachine CoreCaps Unit UInt32 :=
  { init := (), step := fun _ => do
      match ← FreeSys.call (PolyOp.observe (.stream 0 65536 none)).toSys fdCap with
      | .ok bytes => if bytes.isEmpty then return .inr 0 else return .inl ()
      | .err .EINTR => return .inl ()
      | _ => return .inr 1 }

end Fine.Worker
