import LJ.Types
namespace LJ.Options
open LJ.Types

def usageFor (program : String) : String :=
  "usage: " ++ program ++ " [options]... [script [args]...].\n" ++
  "Available options are:\n" ++
  "  -e chunk  Execute string 'chunk'.\n" ++
  "  -l name   Require library 'name'.\n" ++
  "  -b ...    Save or list bytecode.\n" ++
  "  -j cmd    Perform LuaJIT control command.\n" ++
  "  -O[opt]   Control LuaJIT optimizations.\n" ++
  "  -i        Enter interactive mode after executing 'script'.\n" ++
  "  -v        Show version information.\n" ++
  "  -E        Ignore environment variables.\n" ++
  "  --        Stop handling options.\n" ++
  "  -         Execute stdin and stop handling options.\n"

def usage : String := usageFor "/workspace/executable"
def versionName : String := "LuaJIT 2.1.1772570160"
def version : String :=
  versionName ++ " -- Copyright (C) 2005-2026 Mike Pall. https://luajit.org/\n"

structure Opts where
  ver : Bool := false
  interactive : Bool := false
  ignoreEnv : Bool := false
  actions : List (String × String) := []
  index : Nat := 0
  stdin : Bool := false
  deriving Inhabited, Repr

-- Accumulate actions backwards. The index is always the position of the
-- next unconsumed argument in the original argv, not in a filtered list.
private def collect (o : Opts) : List String → Option Opts
  | [] => some o
  | s :: rest =>
    let next := { o with index := o.index + 1 }
    if s == "--" then some next
    else if s == "-" then some { o with stdin := true }
    else if !s.startsWith "-" then some o
    else if s == "-v" then collect { next with ver := true } rest
    else if s == "-i" then collect { next with interactive := true, ver := true } rest
    else if s.startsWith "-E" then collect { next with ignoreEnv := true } rest
    else
      let k := (s.drop 1 |>.take 1).toString
      let argText := (s.drop 2).toString
      if k == "b" then
        -- The bytecode handler owns the remainder, even option-like strings.
        if !o.ver && !o.ignoreEnv && o.actions.all (·.1 == "O") then some { next with actions := [(k, argText)] }
        else none
      else if k == "O" || k == "e" || k == "l" || k == "j" then
        if k == "O" || !argText.isEmpty then
          collect { next with actions := (k, argText) :: o.actions } rest
        else
          match rest with
          | [] => none
          | x :: xs =>
            collect { next with index := next.index + 1, actions := (k, x) :: o.actions } xs
      else none

def parse (argv : List String) : Option Opts := do
  let o ← collect { index := if argv.isEmpty then 0 else 1 } argv.tail
  return { o with actions := o.actions.reverse }

def levelFlags (n : Nat) : List String :=
  let one := ["fold", "cse", "dce"]
  let two := one ++ ["fwd", "dse", "narrow", "loop"]
  match n with
  | 0 => []
  | 1 => one
  | 2 => one ++ ["narrow", "loop"]
  | _ => two ++ ["abc", "sink", "fuse"]

def cpuFlags : List String := ["SSE3", "SSE4.1", "BMI2"]

structure Jit where
  enabled : Bool := true
  flags : List String := levelFlags 3
  params : List (String × Nat) := []
  deriving Inhabited, Repr

-- Disabled engines still report detected CPU features and selected optimizations.
def status (j : Jit) : Vs :=
  .bool j.enabled :: (cpuFlags ++ (levelFlags 3).filter (j.flags.contains ·)).map V.str

private def paramNames : List String :=
  ["maxtrace", "maxrecord", "maxirconst", "maxside", "maxsnap",
   "hotloop", "hotexit", "tryside", "instunroll", "loopunroll",
   "callunroll", "recunroll", "sizemcode", "maxmcode"]

private def optimize (j : Jit) (s : String) : Except String Jit := do
  let err := "unknown or malformed optimization flag '" ++ s ++ "'"
  if s.isEmpty then return { j with flags := levelFlags 3 }
  if s.length == 1 then
    if let some n := s.toNat? then return { j with flags := levelFlags n }
  match s.splitOn "=" with
  | [k, val] =>
    unless paramNames.contains k do throw err
    let some v := (if val == "" then some 0 else val.toNat?) | throw err
    return { j with params := (k, v) :: j.params.filter fun p => p.1 != k }
  | [_] =>
    let disable := s.startsWith "-" || s.startsWith "no"
    let name := if s.startsWith "no-" then (s.drop 3).toString
      else if s.startsWith "no" then (s.drop 2).toString
      else if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString
      else s
    unless (levelFlags 3).contains name do throw err
    let others := j.flags.filter (· != name)
    return { j with flags := if disable then others else name :: others }
  | _ => throw err

def unknownCommand : String := "unknown luaJIT command or jit.* modules not installed"

def controlOpt (j : Jit) (cmd : String) : Except String Jit := do
  if cmd.isEmpty then return ← optimize j cmd
  let mut config := j
  for (opt,i) in (cmd.splitOn ",").zipIdx do
    if opt == "" then throw ("bad argument #" ++ toString (i+1) ++ " to '?' (string expected, got nil)")
    config ← optimize config opt
  return config

def control (j : Jit) (kind cmd : String) : Except String Jit := do
  if kind == "O" then return ← controlOpt j cmd
  -- No loadable jit.bcsave or other external jit.* modules in the standalone VM.
  unless kind == "j" do throw unknownCommand
  let name := (cmd.takeWhile (· != '=')).toString
  let first := ((cmd.drop (name.length + 1)).toString.splitOn ",").headD ""
  match name with
  | "opt" => controlOpt j (cmd.drop 4).toString
  | "status" => return j
  | "on" | "off" | "flush" =>
    if name == "flush" && first.toNat?.isSome then return j
    if !first.isEmpty then throw "bad argument #1 to '?' (function expected, got string)"
    if name == "flush" then return j
    return { j with enabled := name == "on" }
  | "security" =>
    if name == cmd then throw "bad argument #1 to '?' (string expected, got no value)"
    if first.isEmpty then throw "bad argument #1 to '?' (string expected, got nil)"
    if ["mcode","prng","strhash","strid"].contains first then return j
    throw ("bad argument #1 to '?' (invalid option '" ++ first ++ "')")
  | "profile" =>
    let got := if !cmd.contains ',' then "no value" else if cmd.endsWith "," then "nil" else "string"
    throw ("bad argument #2 to '?' (function expected, got " ++ got ++ ")")
  | "attach" =>
    let got := if cmd == name then "no value" else if first.isEmpty then "nil" else "string"
    throw ("bad argument #1 to '?' (function expected, got " ++ got ++ ")")
  | _ => throw unknownCommand

end LJ.Options
