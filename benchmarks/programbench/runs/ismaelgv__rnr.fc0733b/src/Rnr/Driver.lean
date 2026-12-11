import Rnr.Types
import Rnr.Util
import Rnr.Plan
import Rnr.Ops
import Rnr.Walk
import Rnr.Display
import Rnr.Dump
import Rnr.CliStyle
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
namespace Rnr.Driver

open Rnr.Types Rnr.Util LojitaCtx.Posix LojitaCtx.Oracle

abbrev Prepare := Config → (String → String) → Except String (String → String)

def getOps (cfg : Config) (color : Bool) (f : String → String) :=
  eitherM <| match cfg.mode with
  | .fromFile => .inl (Rnr.Ops.loadPlan Rnr.Dump.decode cfg color)
  | _ => .inr <| thenM (Rnr.Walk.gather cfg) fun paths =>
    PosixMachine.ofFree <| match paths with
      | .ok ps => Rnr.Plan.build color f ps
      | .error e => pure (.error e)

def finish (cfg : Config) (failure : Option Rnr.Ops.Failure) :=
  let (code, message) := failure.getD (0, "")
  (say 2 (if cfg.silent then "" else message)).map fun _ => code

def process (cfg : Config) (color : Bool) (f : String → String) :=
  thenM (getOps cfg color f) fun result => eitherM <| match result with
    | .error e => .inl (finish cfg (some (1, e)))
    | .ok ops => .inr <| thenM (Rnr.Ops.savePlan Rnr.Dump.encode cfg color ops) fun writeErr =>
      eitherM <| match writeErr with
      | some e => .inl (finish cfg (some (1, e)))
      | none => .inr <| thenM (Rnr.Ops.runList Rnr.Display.line Rnr.Display.backup cfg color ops) (finish cfg)

def regexError (color : Bool) (msg : String) : String :=
  let start := "Error: Bad expression provided\n\n"
  if color && msg.startsWith start && msg.endsWith "\n" then
    errorText true "Bad expression provided\n\n" (((msg.drop start.length).dropEnd 1).toString)
  else msg

def run (prep : Prepare) (ascii : String → String) (tty : Bool) (cfg : Config) :=
  let color := cfg.color == "always" || (cfg.color == "auto" && tty)
  let transform := match cfg.mode with
    | .regex => prep {cfg with color := "never"} ascii
    | .toAscii => .ok ascii
    | .fromFile => .ok id
  eitherM <| match transform with
  | .error e => .inl ((say 2 (regexError (color && !cfg.silent) e)).map (fun _ => (1 : UInt32)))
  | .ok f => .inr <| thenM (say 1 (dryNotice cfg color)) fun _ => process cfg color f

structure CliEnv where
  args : List String
  tty : Bool
  outColor : Bool
  errColor : Bool

def getEnv : FreeSys CoreCaps CliEnv := do
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let tty1 ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let tty2 ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty
  let vars ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let outT : Bool := match tty1 with | .ok t => t | _ => false
  let errT : Bool := match tty2 with | .ok t => t | _ => false
  let env : List (String × String) := match vars with
    | .ok vs => vs.map fun (k, v) => (str k, str v)
    | _ => []
  let argv := match args with | .ok as => as.map str | _ => []
  return ⟨argv, outT, Rnr.CliStyle.enabled outT env, Rnr.CliStyle.enabled errT env⟩

def launch (parse : List String → Action) (prep : Prepare) (ascii : String → String) :=
  thenM (PosixMachine.ofFree getEnv) fun ctx =>
    eitherM <| match parse ctx.args with
    | .run cfg => .inl (run prep ascii ctx.tty cfg)
    | .exitWith code out err => .inr <|
      (say 1 (Rnr.CliStyle.apply ctx.outColor out)).andThen
        ((say 2 (Rnr.CliStyle.apply ctx.errColor err)).map fun _ => code)

end Rnr.Driver
