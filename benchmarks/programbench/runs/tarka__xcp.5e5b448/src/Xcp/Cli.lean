import Xcp.Types
import Xcp.Help
import Xcp.Values
namespace Xcp.Cli
open Xcp.Types Xcp.Help

structure State where
  opts : Options := {}
  paths : List String := []
  used : List String := []
  pending : Option Opt := none
  stop : Bool := false
  deriving Inhabited

def flag (o : Options) : String → Options
  | "verbose" => { o with verbose := o.verbose + 1 }
  | "recursive" => { o with recursive := true }
  | "dereference" => { o with dereference := true }
  | "no-clobber" => { o with noClobber := true }
  | "force" => { o with force := true }
  | "gitignore" => { o with gitignore := true }
  | "glob" => { o with glob := true }
  | "no-progress" => { o with noProgress := true }
  | "no-perms" => { o with noPerms := true }
  | "no-timestamps" => { o with noTimestamps := true }
  | "ownership" => { o with ownership := true }
  | "no-target-directory" => { o with noTarget := true }
  | "fsync" => { o with fsync := true }
  | _ => o

def missing (c : Bool) (x : Opt) :=
  cliError c ("a value is required for '" ++ yellow c (x.label false) ++ "' but none was supplied")

def setValue (c : Bool) (st : State) (x : Opt) (v : String) : Except Output State :=
  if x.key == "block-size" && v.trimAscii.isEmpty then
    .error { code := 101, stderr := "\nthread 'main' (7) panicked at /usr/local/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/unbytify-0.2.0/src/lib.rs:101:14:\nbyte index 1 is out of bounds of ``\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }
  else match Xcp.Values.setValue st.opts x.key v with
    | .ok o => .ok { st with opts := o, pending := none }
    | .error reason => .error <| cliError c ("invalid value '" ++ yellow c v ++ "' for '" ++
        bold c (x.label false) ++ "': " ++ reason)

def consume (c : Bool) (st : State) (x : Opt) (v : Option String) (long : Bool) :
    Except Output State := do
  if let some prev := st.pending then throw (missing c prev)
  let wants := x.tailText.startsWith " "
  if !wants then
    if let some arg := v then
      let how := if st.used.isEmpty then usage c [x.key] else
        sectionName c "Usage:" ++ " " ++ bold c "executable" ++ " <" ++
        String.intercalate "|" ((options.take 19).map (·.label c)) ++ "|PATHS>"
      throw <| cliError c ("unexpected value '" ++ yellow c arg ++ "' for '" ++
        bold c (x.label false) ++ "' found; no more were expected\n\n" ++ how)
  if x.key == "help" then throw { stdout := help c long }
  if x.key == "version" then throw { stdout := "xcp 0.24.3\n" }
  let seen := st.used.contains x.key
  if x.key != "verbose" && seen then
    throw <| cliError c ("the argument '" ++ yellow c (x.label false) ++
      "' cannot be used multiple times\n\n" ++ usage c)
  let st := if seen then st else { st with used := st.used ++ [x.key] }
  if wants then
    if let some arg := v then setValue c st x arg
    else return { st with pending := some x }
  else return { st with opts := flag st.opts x.key }

def shorts (color : Bool) (st : State) : List Char → Except Output State
  | [] => .ok st
  | c :: cs => do
    let some x := options.find? (·.short == String.singleton c)
      | throw (unexpected color ("-" ++ String.singleton c) [] false)
    if x.key == "workers" && !cs.isEmpty then
      let v := match cs with | '=' :: tail => tail | _ => cs
      consume color st x (some (String.ofList v)) false
    else
      let s ← consume color st x none false
      shorts color s cs

def step (c : Bool) (st : State) (arg : String) : Except Output State := do
  if st.stop || !arg.startsWith "-" || arg == "-" then
    if let some x := st.pending then setValue c st x arg
    else return { st with paths := arg :: st.paths }
  else if arg == "--" then
    if let some x := st.pending then throw (missing c x)
    return { st with stop := true }
  else if arg.startsWith "--" then
    let parts := (arg.drop 2).toString.splitOn "="
    let key := parts.headD ""
    let some x := options.find? (·.key == key)
      | throw (unexpected c ("--" ++ key) (if st.pending.isSome then st.used.dropLast else st.used) (!st.paths.isEmpty))
    let v := if parts.tail.isEmpty then none else some (String.intercalate "=" parts.tail)
    consume c st x v true
  else shorts c st arg.toList.tail

def parse (color : Bool) (args : List String) : Except Output Invocation := do
  let s ← args.foldlM (step color) {}
  if let some x := s.pending then throw (missing color x)
  return { opts := s.opts, paths := s.paths.reverse }

end Xcp.Cli
