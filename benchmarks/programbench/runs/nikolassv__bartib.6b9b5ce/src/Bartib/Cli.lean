import Bartib.Types
import Bartib.Help
namespace Bartib.Cli

open Bartib.Types

private structure Arg where
  key : String
  short : Option Char
  metaName : Option String
  longForm : Bool := true
  required : Bool := false

private def flag (k : String) (s : Option Char := none) : Arg := ⟨k, s, none, true, false⟩
private def param (k m : String) (s : Option Char := none) (longForm := true) : Arg :=
  ⟨k, s, some m, longForm, false⟩

private def Arg.label (a : Arg) : String :=
  let spelling := if a.longForm then "--" ++ a.key else "-" ++ toString (a.short.getD '?')
  spelling ++ (a.metaName.map (fun m => " <" ++ m ++ ">")).getD ""

private def commands := ["cancel", "change", "check", "continue", "current", "edit", "help",
  "last", "list", "projects", "report", "sanity", "search", "start", "status", "stop"]

private def description := param "description" "DESCRIPTION" 'd'
private def project := param "project" "PROJECT" 'p'
private def timeArg := param "time" "TIME" 't'
private def number := param "number" "NUMBER" 'n'

-- Keep the schema in display order; diagnostics list distinct switches, not occurrences.
private def dateArgs (isList : Bool) : List Arg :=
  [flag "current_week", param "date" "DATE" 'd', param "from" "FROM_DATE", flag "last_week"] ++
  (if isList then [flag "no_grouping", number] else []) ++
  [project, param "round" "round", param "to" "TO_DATE", flag "today", flag "yesterday"]

private def argsFor : String → List Arg
  | "" => [param "file" "FILE" 'f' false]
  | "change" | "continue" => [description, project, timeArg]
  | "edit" => [param "editor" "editor" 'e' false]
  | "last" => [number]
  | "list" => dateArgs true
  | "projects" => [flag "current" 'c', flag "no-quotes" 'n']
  | "report" => dateArgs false
  | "start" => [{description with required := true}, {project with required := true}, timeArg]
  | "status" => [project]
  | "stop" => [timeArg]
  | _ => []

private structure Scope where
  program : String
  name : String
  args : List Arg
  switches : List Arg

private def scope (program name : String) : Scope :=
  let args := argsFor name
  ⟨program, name, args, args ++ [flag "help" 'h'] ++ (if name == "" then [flag "version" 'V'] else [])⟩

private structure Config where
  program : String
  envFile : Option String
  editor : Option String

private def helpText (c : Config) (name : String) : String :=
  let doc := (Bartib.Help.message name).replace "executable" c.program
  if name == "" then doc.replace "[env: BARTIB_FILE=]" ("[env: BARTIB_FILE=" ++ c.envFile.getD "" ++ "]")
  else if name == "edit" then doc.replace "[env: EDITOR=]" ("[env: EDITOR=" ++ c.editor.getD "" ++ "]")
  else doc

private def footer := "\n\nFor more information try --help\n"

private def helpBad (c : Config) (bad : String) : Result :=
  failure ("error: The subcommand '" ++ bad ++ "' wasn't recognized\n\nUSAGE:\n\t" ++ c.program ++ " help <subcommands>..." ++ footer)

private def helpCommand (c : Config) : List String → Result
  | [] => success (helpText c "")
  | cmd :: tail =>
    if !commands.contains cmd then helpBad c cmd
    else match tail with
    | [] => success (helpText c cmd)
    | bad :: _ => helpBad c bad

private structure Parsed where
  -- Newest argument first. A value switch with no attached or subsequent value has none.
  occurrences : List (Arg × Option String) := []
  pos : List String := []
  waiting : Bool := false
  trailing : Bool := false

private def Parsed.push (s : Parsed) (a : Arg) (v : Option String) : Parsed :=
  let v := if a.metaName.isSome then v else some ""
  {s with occurrences := (a,v) :: s.occurrences, waiting := v.isNone}

private def Parsed.fill (s : Parsed) (v : String) : Parsed :=
  match s.occurrences with
  | (a,_) :: tail => {s with occurrences := (a,some v) :: tail, waiting := false}
  | [] => s

private def Parsed.has (s : Parsed) (key : String) : Bool :=
  s.occurrences.any (fun p => p.1.key == key)

private def usage (g : Scope) (s : Parsed) : String :=
  let base := g.program ++ (if g.name == "" then "" else " " ++ g.name)
  let used := g.switches.any (fun a => !a.required && s.has a.key)
  let words := if used then
    (((g.switches.filter (fun a => a.required || s.has a.key)).mergeSort (fun a b => a.key ≤ b.key)).map Arg.label)
  else
    (if g.args.any (fun a => a.metaName.isNone) then ["[FLAGS]"] else []) ++
    (if g.args.any (fun a => !a.required && a.metaName.isSome) then ["[OPTIONS]"] else []) ++
    ((g.args.filter Arg.required).map Arg.label) ++
    (match g.name with
    | "" => ["<SUBCOMMAND>"]
    | "search" => ["<SEARCH_TERM>"]
    | "continue" => ["[NUMBER]"]
    | _ => [])
  " ".intercalate (base :: words)

private def diagnostic (g : Scope) (s : Parsed) (msg : String) : Result :=
  failure ("error: " ++ msg ++ "\n\nUSAGE:\n    " ++ usage g s ++ footer)

-- Jaro-Winkler spelling suggestions. Keep scores as ratios so the threshold and
-- comparison between candidates do not depend on machine floating point.
private def matchesWithin (r : Nat) : List Char → Nat → List (Char × Nat) → List (Char × Nat)
  | [], _, _ => []
  | _ :: _, _, [] => []
  | x :: xs, i, ys@(_ :: _) =>
    match ys.find? (fun (y,j) => x == y && j ≤ i+r && i ≤ j+r) with
    | none => matchesWithin r xs (i+1) ys
    | some p => p :: matchesWithin r xs (i+1) (ys.erase p)

private def spellingScore (x y : String) : Nat × Nat :=
  let xs := x.toList
  let ys := y.toList
  let n := xs.length
  let k := ys.length
  let targets := ys.zipIdx
  let hits := matchesWithin ((max n k)/2-1) xs 0 targets
  let m := hits.length
  if m == 0 then (0,1) else
    let ordered := targets.filter hits.contains
    let swaps := (hits.zip ordered).countP (fun (a,b) => a.1 != b.1)
    let den := 6*n*k*m
    let num := 2*m*m*(k+n) + (2*m-swaps)*n*k
    let p := (((xs.take 4).zip ys).takeWhile (fun (a,b) => a == b)).length
    if 10*num > 7*den then (10*num + p*(den-num), 10*den) else (num,den)

private def suggest (bad : String) (names : List String) : Option String :=
  let best := names.foldl (fun (acc : Option String × Nat × Nat) name =>
    let (n,d) := spellingScore bad name
    if 5*n > 4*d && n*acc.2.2 ≥ d*acc.2.1 then (some name,n,d) else acc) (none,4,5)
  best.1

private def unexpectedMsg (arg : String) : String :=
  "Found argument '" ++ arg ++ "' which wasn't expected, or isn't valid in this context"

private def badWord (g : Scope) (s : Parsed) (word : String) : Result :=
  if g.name == "" then
    match suggest word commands with
    | some hint => diagnostic g s ("The subcommand '" ++ word ++ "' wasn't recognized\n\tDid you mean '" ++
        hint ++ "'?\n\nIf you believe you received this message in error, try re-running with '" ++ g.program ++ " -- " ++ word ++ "'")
    | none => diagnostic g s (unexpectedMsg word)
  else diagnostic g s (unexpectedMsg word)

private def badLong (g : Scope) (s : Parsed) (key : String) : Result :=
  let msg := unexpectedMsg ("--" ++ key)
  let longs := g.switches.filter Arg.longForm
  match suggest key (longs.map Arg.key) with
  | some hint =>
    let s' := (longs.find? (fun a => a.key == hint)).elim s (fun a => s.push a none)
    diagnostic g s' (msg ++ "\n\tDid you mean \x1b[32m--\x1b[0m\x1b[32m" ++ hint ++ "\x1b[0m?")
  | none => diagnostic g s msg

private def takeSwitch (c : Config) (g : Scope) (s : Parsed) (a : Arg) (value : Option String) :
    Except Result Parsed :=
  if a.key == "help" then .error (success (helpText c g.name))
  else if a.key == "version" then .error (success "bartib 1.1.0\n")
  else .ok (s.push a value)

private def takeLong (c : Config) (g : Scope) (s : Parsed) (word : String) : Except Result Parsed :=
  let parts := word.splitOn "="
  let key := parts.headD ""
  let value := if parts.tail.isEmpty then none else some ("=".intercalate parts.tail)
  match g.switches.find? (fun a => a.longForm && a.key == key) with
  | none => .error (badLong g s key)
  | some a => takeSwitch c g s a value

private def takeShorts (c : Config) (g : Scope) (s : Parsed) : List Char → Except Result Parsed
  | [] => .ok s
  | k :: ks => do
    let some a := g.switches.find? (fun a => a.short == some k)
      | throw (diagnostic g s (unexpectedMsg ("-" ++ toString k)))
    if a.metaName.isSome then
      let v := match ks with
        | [] => none
        | '=' :: vs => some (String.ofList vs)
        | vs => some (String.ofList vs)
      takeSwitch c g s a v
    else
      let s' ← takeSwitch c g s a none
      takeShorts c g s' ks

-- A from/to interval can use both endpoints, but cannot be combined with a
-- single-day or named-period selection.
private def conflict (a b : String) : Bool :=
  let filters := ["date", "from", "to", "today", "yesterday", "current_week", "last_week"]
  let rangeKey (k : String) := k == "from" || k == "to"
  a != b && filters.contains a && filters.contains b && !(rangeKey a && rangeKey b)

private def firstConflict (as : List Arg) : Option (Arg × Arg) := do
  for key in ["from", "to", "date", "today", "yesterday", "current_week", "last_week"] do
    if let some a := as.find? (·.key == key) then
      if let some b := as.find? (fun b => conflict key b.key) then return (a,b)
  none

private def validate (g : Scope) (s : Parsed) : Except Result Unit := do
  let occurs := s.occurrences.reverse
  let missing := g.args.filter (fun a => a.required && !s.has a.key)
  if !missing.isEmpty then
    throw (diagnostic g s ("The following required arguments were not provided:\n    " ++
      "\n    ".intercalate (missing.map Arg.label)))
  let valuesMissing := fun (a : Arg) =>
    a.metaName.isSome && !(occurs.any (fun (arg,v) => arg.key == a.key && v.isSome))
  if s.waiting then
    if let some (a, _) := s.occurrences.head? then
      if valuesMissing a then
        throw (diagnostic g s ("The argument '" ++ a.label ++ "' requires a value but none was supplied"))
  if let some (a,b) := firstConflict (occurs.map Prod.fst) then
    throw (diagnostic g s ("The argument '" ++ a.label ++ "' cannot be used with '" ++ b.label ++ "'"))
  for (a,_) in occurs do
    if valuesMissing a then
      throw (diagnostic g s ("The argument '" ++ a.label ++ "' requires a value but none was supplied"))
    if occurs.countP (fun p => p.1.key == a.key) > 1 then
      throw (diagnostic g s ("The argument '" ++ a.label ++ "' was provided more than once, but cannot be used multiple times"))

private def finish (c : Config) (g : Scope) (root s : Parsed) : Except Result Cmd := do
  if g.name == "" then throw (failure (helpText c ""))
  validate g s
  validate (scope c.program "") root
  let file := ((root.occurrences.head?.bind Prod.snd).orElse (fun _ => c.envFile))
  let opts := s.occurrences.reverse.map (fun (a,v) => (a.key, v.getD ""))
  let opts := if g.name == "edit" && !s.has "editor" then
      (c.editor.map (fun e => ("editor",e))).toList ++ opts
    else if g.name == "last" && !s.has "number" then [("number","10")]
    else opts
  return {name := g.name, file, opts, pos := s.pos}

private def scan (c : Config) (g : Scope) (root s : Parsed) : List String → Except Result Cmd
  | [] => finish c g root s
  | word :: rest => do
    if !s.trailing then
      if word == "--" then
        return ← scan c g root {s with trailing := true, waiting := false} rest
      if word.startsWith "--" then
        let s' ← takeLong c g s (word.drop 2).toString
        return ← scan c g root s' rest
      if word.startsWith "-" && word != "-" then
        let s' ← takeShorts c g s (word.drop 1).toString.toList
        return ← scan c g root s' rest
    if s.waiting then return ← scan c g root (s.fill word) rest
    if g.name == "" && !s.trailing && commands.contains word then
      if word == "help" then throw (helpCommand c rest)
      return ← scan c (scope c.program word) s {} rest
    if (g.name == "search" || g.name == "continue") && s.pos.isEmpty then
      return ← scan c g root {s with pos := [word]} rest
    throw (badWord g s word)

/-- Parse arguments following argv[0]. Early exits (including help/version) live
    on the Result side so dispatch only receives executable activity commands. -/
def parseNamed (program : String) (args : List String) (envFile editor : Option String) : Except Result Cmd :=
  scan ⟨program,envFile,editor⟩ (scope program "") {} {} args

def parse := parseNamed "executable"

end Bartib.Cli
