import Fine.Support
import Fine.Types
import Fine.Script
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Fine.Payload
open Fine.Support Fine.Types Fine.Script LojitaCtx.Posix

structure Interpreters where
  split : String → Except String (List String)
  evalScript : Env → String → String → String → F (Except String Sample)
  evalArgv : Env → List String → String → String → String → F (Except String Sample)

def envFor (base : Env) (iteration : Option String) : F Env := do
  let r ← FreeSys.call (PolyOp.observe (.entropy 2)).toSys clockCap
  let n := match r with
    | .ok bs => bs.data.toList.foldl (fun n b => (n*256 + b.toNat) % 4096) 0
    | _ => 0
  let k := "HYPERFINE_RANDOMIZED_ENVIRONMENT_OFFSET"
  let withOffset := (k, String.ofList (List.replicate n 'X')) :: base.filter (fun p => p.1 != k)
  match iteration with
  | none => return withOffset
  | some i =>
    return ("HYPERFINE_ITERATION",i) :: withOffset.filter (fun p => p.1 != "HYPERFINE_ITERATION")

def interpreterArgs (d : Interpreters) (shell : String) : Except String (List String) := do
  let args ← (d.split shell).mapError (fun e => "Error: Failed to parse '--shell <command>' expression as command line: " ++ e ++ "\n")
  if args.head?.getD "" == "" then
    throw "Error: An empty command has been specified for the '--shell <command>' option\n"
  return args

-- In direct mode, execute exactly the tokenized target argv. The implicit
-- command language is evaluated in Lean. Only an explicitly requested -S
-- interpreter becomes an executable being benchmarked in its own right.
def launch (d : Interpreters) (p : Plan) (env : Env) (ben : Bench) (cmd : String) (it : Option String) :
    F (Except String Sample) := do
  let env ← envFor env it
  if p.shell == "none" then
    match d.split cmd with
    | .error e => return .error ("Error: Failed to parse command '" ++ cmd ++ "': " ++ e ++ "\n")
    | .ok [] => return .error "Error: Can not execute empty command\n"
    | .ok args => d.evalArgv env args ben.input ben.output cmd
  else if p.shell == "default" then
    d.evalScript env cmd ben.input ben.output
  else
    match interpreterArgs d p.shell with
    | .error msg => return .error msg
    | .ok args => d.evalArgv env (args ++ ["-c",cmd]) ben.input ben.output cmd

def total (s v : Sample) : Sample :=
  { realNs := s.realNs + v.realNs, userNs := s.userNs + v.userNs, sysNs := s.sysNs + v.sysNs }

def calibrationError (p : Plan) :=
  "Error: Could not measure shell execution time. Make sure you can run '" ++ p.shell ++ " -c \"\"'.\n"

def calibrate (d : Interpreters) (p : Plan) (env : Env) : F (Except String Sample) := do
  if p.shell == "none" then return .ok default
  if p.shell != "default" then
    if let .error e := interpreterArgs d p.shell then return .error e
  let rec collect : Nat → Sample → F (Except String Sample)
    | 0, s => return .ok {realNs := s.realNs / 50, userNs := s.userNs / 50, sysNs := s.sysNs / 50}
    | n+1, s => do
      let .ok v ← launch d p env { cmd := "", name := "" } "" none
        | return .error (calibrationError p)
      if v.exitCode != 0 then return .error (calibrationError p)
      collect n (total s v)
  collect 50 default

end Fine.Payload
