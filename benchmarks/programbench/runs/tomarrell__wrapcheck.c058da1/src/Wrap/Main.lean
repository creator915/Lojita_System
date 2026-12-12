import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
import Wrap.Types
import Wrap.Config
import Wrap.Flags
import Wrap.Driver
import Wrap.Packages
import Wrap.Analyze
import Wrap.Check
import Wrap.Profile
import LojitaCtx.Io.Buf
namespace Wrap.Main
open LojitaCtx.Posix LojitaCtx.Oracle
open Wrap.Types Wrap.Driver Wrap.Packages Wrap.Profile Wrap.Check

abbrev ConfigState := List String × Option (Fd × LojitaCtx.Io.ReadProgress)

def loadConfig : PosixMachine CoreCaps ConfigState String :=
  let paths := ["json","toml","yaml","yml","properties","props","prop","hcl","tfvars","dotenv","env","ini"].map
    (".wrapcheck." ++ ·) ++ [".wrapcheck"]
  ⟨(paths,none),fun
    | ([],_) => pure (.inr "")
    | (p :: ps,r) => ((readText p).step r).bind fun
      | .inl u => pure (.inl (p::ps,u))
      | .inr none => pure (.inl (ps,none))
      | .inr (some s) => pure (.inr s)⟩

def startup : FreeSys CoreCaps (List String × String × Nat) := do
  let (args,_) ← arguments
  let .ok dir ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs | return (args,".",0)
  let .ok now ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock | return (args,str dir,0)
  return (args,str dir,now)

def padded (i : Nat) := (if i < 10 then "0" else "") ++ toString i

def dateStamp (now : Nat) : String := Id.run do
  let t := now / 1000000000
  let mut days := t / 86400
  let mut y := 1970
  let mut feb := 28
  for _ in [:min 10000 (days / 365 + 1)] do
    feb := if y%4 == 0 && (y%100 != 0 || y%400 == 0) then 29 else 28
    if days < 337+feb then break
    days := days - (337+feb)
    y := y+1
  let mut m := 1
  for len in [31,feb,31,30,31,30,31,31,30,31,30,31] do
    if days < len then break
    days := days-len
    m := m+1
  return toString y ++ "/" ++ padded m ++ "/" ++ padded (days+1) ++ " " ++
    padded (t/3600%24) ++ ":" ++ padded (t/60%60) ++ ":" ++ padded (t%60)

def prepare (args : List String) (content : String) (now : Nat) :
    Except Output (Options × Settings × List String) := do
  let cfg ← match Wrap.Config.parse content with
    | .ok cfg => pure cfg
    | .error e =>
      let err := if e.startsWith "failed to " then e else "failed to parse config: While parsing config: " ++ e
      throw {code := 1,stderr := dateStamp now ++ " " ++ err ++ "\n"}
  let opts ← Wrap.Flags.parse args
  let targets ← queries opts
  return (opts,cfg,targets)

def verbose (opts : Options) := opts.verbose || opts.debug.contains "v"
def timing (opts : Options) := opts.debug.contains "t" && !opts.fix

def stamp (now : Nat) : String :=
  let frac := (toString (1000000 + now / 1000 % 1000000)).drop 1
  ((dateStamp now).drop 11).toString ++ "." ++ frac.toString ++ " "

def debugLine (opts : Options) (now : Nat) (msg : String) :=
  if verbose opts then stamp now ++ msg ++ "\n" else ""

def duration (n : Nat) : String :=
  if n < 1000 then toString n ++ "ns" else
  let (base,unit) := if n < 1000000 then (1000,"µs") else if n < 1000000000 then (1000000,"ms") else (1000000000,"s")
  let d := n%base
  let frac := if d == 0 then "" else "." ++ (((toString (base+d)).drop 1).dropEndWhile (· == '0')).toString
  toString (n/base) ++ frac ++ unit

abbrev Times := List (Nat × String)

def timeReport (opts : Options) (now : Nat) (stats : Times) : String := Id.run do
  if !timing opts then return ""
  let mut result := ""
  if !opts.debug.contains "p" then
    let label := if verbose opts then stamp now else "wrapcheck: "
    result := label ++ "Warning: times are mostly GC/scheduler noise; use -debug=tp to disable parallelism\n"
  let sorted := stats.mergeSort (fun a b => a.1 >= b.1)
  for (d,id) in sorted do
    result := result ++ duration d ++ "\twrapcheck@" ++ pkgPath id ++ "\n"
  return result

def runTimed (cfg : Settings) (db : Database) :
    List Package → FreeSys CoreCaps (List Report × Times)
  | [] => pure ([],[])
  | p :: ps => do
    let start ← clock
    let report := checkPackage cfg db p
    let stop ← clock
    let (rest,times) ← runTimed cfg db ps
    return (report :: rest, (stop-start,p.id) :: times)

def process (opts : Options) (cfg : Settings) (cwd : String) (pkgs : List Package) (db : Database) :
    FreeSys CoreCaps Output := do
  let plan := assemble cfg cwd pkgs db
  let now ← clock
  let graph := debugLine opts now "building graph of analysis passes"
  let (reports,times) ← if timing opts then runTimed cfg db plan.work
    else pure (if opts.fix then [] else plan.work.map (checkPackage cfg db),[])
  let o := Wrap.Flags.render opts (plan.failures ++ reports) plan.errors
  let finished ← clock
  let extra := if opts.fix then debugLine opts finished "applied 0 fixes, updated 0 files"
    else timeReport opts finished (times ++ plan.failures.map (fun r => (0,r.id)))
  return {o with stderr := plan.errors ++ graph ++ (o.stderr.drop plan.errors.length).toString ++ extra}

def check (opts : Options) (cfg : Settings) (cwd : String) (cmd : Command) (now : Nat) :=
  match readListing opts cmd.code cmd.out with
  | .error o =>
    let body := if verbose opts then stamp now ++ (o.stderr.drop 11).toString else o.stderr
    PosixMachine.doneOr (.inl {o with stderr := body})
  | .ok pkgs => PosixMachine.doneOr <| .inr <|
    next (readSources pkgs) fun db => PosixMachine.ofFree (process opts cfg cwd pkgs db)

def listCommand (opts : Options) (targets : List String) :=
  next (runGo (goArgs opts targets)) fun cmd =>
    let files := opts.targets.filterMap fun t =>
      if t.startsWith "file=" then some (t.drop 5).toString else none
    if !files.isEmpty && cmd.code != 0 && cmd.out.startsWith "go: go.mod file not found" then
      PosixMachine.doneOr (.inr (runGo (goArgs opts files)))
    else PosixMachine.doneOr (.inl cmd)

def execute (opts : Options) (cfg : Settings) (targets : List String) (cwd : String) (now : Nat) :=
  next (PosixMachine.ofFree (beginProfiles opts)) fun
    | .error o => PosixMachine.doneOr (.inl o)
    | .ok hs => PosixMachine.doneOr <| .inr <|
      next (listCommand opts targets) fun cmd =>
        next (PosixMachine.ofFree clock) fun loaded =>
          next (check opts cfg cwd cmd loaded) fun o =>
            PosixMachine.ofFree (A := Output) do
              let stop ← clock
              finish hs cmd now loaded stop
              let pre := debugLine opts now ("load [" ++ String.intercalate " " opts.targets ++ "]")
              let label := if verbose opts then stamp stop else "wrapcheck: "
              let post := if opts.trace == "" then "" else
                label ++ "To view the trace, run:\n$ go tool trace view " ++ opts.trace ++ "\n"
              return {o with stderr := pre ++ o.stderr ++ post}

def dispatch (args : List String) (cwd content : String) (now : Nat) :=
  match prepare args content now with
  | .error o => PosixMachine.doneOr (.inl o)
  | .ok (opts,cfg,targets) => PosixMachine.doneOr (.inr (execute opts cfg targets cwd now))

def app :=
  next (PosixMachine.ofFree startup) fun (args,cwd,now) =>
    next loadConfig fun cfg =>
      next (dispatch args cwd cfg now) output

end Wrap.Main
