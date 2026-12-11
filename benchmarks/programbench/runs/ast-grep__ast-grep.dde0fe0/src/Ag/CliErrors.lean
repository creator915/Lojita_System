import Std
import Ag.Types
import Ag.CliSpec
import Ag.CliRegex
namespace Ag.CliErrors
open Ag.Types Ag.CliSpec

def footer := "\n\nFor more information, try '--help'.\n"

def failure (msg : String) (usage := "") (withFooter := true) : Reply :=
  { code := 2, err := "error: " ++ msg ++
    (if usage.isEmpty then "" else "\n\nUsage: " ++ usage) ++
    (if withFooter then footer else "\n") }

-- Jaro similarity. Only in-window character pairs count; the second pass
-- counts transpositions between the two ordered matched subsequences.
def jaro (s t : String) : Float := Id.run do
  if s == t then return 1.0
  let a := s.toList.toArray
  let b := t.toList.toArray
  let window := max a.size b.size / 2 - 1
  let mut matched := Array.replicate b.size false
  let mut left : Array Char := #[]
  for i in [:a.size] do
    let c := a[i]!
    for j in [i - window:min b.size (i + window + 1)] do
      if !matched[j]! && c == b[j]! then
        matched := matched.set! j true
        left := left.push c
        break
  if left.isEmpty then return 0.0
  let mut k := 0
  let mut diffs := 0
  for j in [:b.size] do
    if matched[j]! then
      if left[k]! != b[j]! then diffs := diffs + 1
      k := k + 1
  let m := k.toFloat
  return (m / a.size.toFloat + m / b.size.toFloat + (m - (diffs / 2).toFloat) / m) / 3.0

def similar (s : String) (names : List String) : List String :=
  let scores := (names.map fun n => (jaro s n, n)).filter (fun p => p.1 > 0.7)
  (scores.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd

def quoted (s : String) := "'" ++ s ++ "'"
def tip (s : String) := "\n\n  tip: " ++ s

-- The empty key denotes an explicitly supplied positional. Required switches
-- move to the front of the usage line; other switches keep input order.
def usage (cmd : String) (keys : List String) (force := false) : String :=
  if keys.isEmpty && !force then fullUsage cmd else
  let used := ((if isRun cmd then ["pattern"] else []) ++ keys).eraseDups
  let opts := (used.filter (· != "")).map (label cmd)
  let tail := if cmd.isEmpty then "<COMMAND>" else positionalLabel cmd (keys.contains "")
  String.intercalate " " <| [executable cmd] ++ opts ++ (if tail.isEmpty then [] else [tail])

def duplicate (cmd : String) (a : Arg) : Reply :=
  failure ("the argument " ++ quoted a.label ++ " cannot be used multiple times") (fullUsage cmd)

def possible (choices : List String) :=
  if choices.isEmpty then "" else "\n  [possible values: " ++ String.intercalate ", " choices ++ "]"

def needValue (name : String) (choices : List String) : Reply :=
  failure ("a value is required for " ++ quoted name ++ " but none was supplied" ++ possible choices)

def invalid (name value detail : String) : Reply :=
  failure ("invalid value " ++ quoted value ++ " for " ++ quoted name ++ ": " ++ detail)

def enumError (name v : String) (choices : List String) : Option Reply :=
  if choices.contains v then none else if v == "" then some (needValue name choices) else
  let hint := match (similar v choices).getLast? with
    | some x => tip ("a similar value exists: " ++ quoted x)
    | none => ""
  some <| failure ("invalid value " ++ quoted v ++ " for " ++ quoted name ++ possible choices ++ hint)

def numError (name v : String) (unsigned : Bool) : Option Reply := Id.run do
  if v.isEmpty then return some (invalid name v "cannot parse integer from empty string")
  let neg := !unsigned && v.startsWith "-"
  let digs := if neg || v.startsWith "+" then (v.drop 1).toString else v
  let badDigit := invalid name v "invalid digit found in string"
  if digs.isEmpty then return some badDigit
  let limit := if unsigned then 18446744073709551615 else if neg then 9223372036854775808 else 9223372036854775807
  let mut n : Nat := 0
  for c in digs.toList do
    if !c.isDigit then return some badDigit
    n := n * 10 + (c.toNat - '0'.toNat)
    if n > limit then
      return some (invalid name v (if neg then "number too small to fit in target type" else "number too large to fit in target type"))
  if !unsigned && ((neg && n != 0) || n > 65535) then
    return some (invalid name v ((if neg then "-" else "") ++ toString n ++ " is not in 0..=65535"))
  return none

def argError (a : Arg) (v : String) : Option Reply :=
  if !a.choices.isEmpty then enumError a.label v a.choices
  else if v.isEmpty && ["config", "rule", "test-dir", "snapshot-dir"].contains a.key then some (needValue a.label [])
  else if a.key == "filter" then (Ag.CliRegex.problem? v).map (invalid a.label v)
  else if a.key == "threads" then numError a.label v true
  else if ["before","after","context","max-results"].contains a.key then numError a.label v false
  else none

def conflict (cmd : String) (seen others : List String) (arg : String) : Reply :=
  let names := others.map (label cmd)
  let otherText := match names with
    | [x] => " " ++ quoted x
    | _ => ":\n  " ++ String.intercalate "\n  " names
  let required := (if seen.contains "debug-query" && !seen.contains "lang" then ["lang"] else []) ++
      (if seen.contains "include-metadata" && !seen.contains "json" then ["json"] else [])
  failure ("the argument " ++ quoted (label cmd arg) ++ " cannot be used with" ++ otherText)
    (usage cmd (required ++ seen.filter (!others.contains ·)) true)

def finishError (cmd : String) (seen : List String) : Option Reply := Id.run do
  for k in seen do
    let clashes := seen.filter (incompatible k)
    if !clashes.isEmpty then return some (conflict cmd seen clashes k)
  let deps := (if seen.contains "debug-query" then ["lang"] else []) ++
    (if seen.contains "include-metadata" && !(seen.any (incompatible "json")) then ["json"] else [])
  let fix := if isRun cmd && seen.contains "update-all" && !seen.contains "rewrite" then ["rewrite"] else []
  let required := (if isRun cmd then ["pattern"] else []) ++ deps ++ fix
  let missing := required.filter (!seen.contains ·)
  if missing.isEmpty then return none
  return some <| failure ("the following required arguments were not provided:\n  " ++
    String.intercalate "\n  " (missing.map (label cmd))) (usage cmd (deps ++ seen ++ fix) true)

def subSuggestion (cs : List String) : String :=
  match cs with
  | [] => ""
  | [c] => tip ("a similar subcommand exists: " ++ quoted c)
  | _ => tip ("some similar subcommands exist: " ++ String.intercalate ", " (cs.map quoted))

def unexpectedPos (cmd word : String) (literal : Bool) : Reply :=
  let subs := subcommands cmd
  if literal && subs.contains word then
    failure ("unexpected argument " ++ quoted word ++ " found" ++
      tip ("subcommand " ++ quoted word ++ " exists; to use it, remove the '--' before it")) (fullUsage cmd)
  else
    let cs := similar word subs
    if cmd.isEmpty || !cs.isEmpty then
      failure ("unrecognized subcommand " ++ quoted word ++ subSuggestion cs) (fullUsage cmd)
    else failure ("unexpected argument " ++ quoted word ++ " found") (fullUsage cmd)

def subArg? (cmd key : String) (tail : List String) : Option (String × String) := Id.run do
  for w in tail do
    if (subcommands cmd).contains w && w != "help" then
      let child := subcontext cmd w
      if let some k := (similar key ((argsFor child).map Arg.key)).getLast? then return some (w, k)
  return none

def unexpectedOpt (cmd key : String) (long : Bool) (seen tail : List String) : Reply := Id.run do
  let w := (if long then "--" else "-") ++ key
  let msg := "unexpected argument " ++ quoted w ++ " found"
  if long then
    if let some k := (similar key ((argsFor cmd).map Arg.key)).getLast? then
      return failure (msg ++ tip ("a similar argument exists: " ++ quoted ("--" ++ k))) (usage cmd (seen ++ [k]))
    if let some (c, k) := subArg? cmd key tail then
      return failure (msg ++ tip (quoted (c ++ " --" ++ k) ++ " exists")) (usage cmd seen)
  let hint := if position cmd != .absent then tip ("to pass " ++ quoted w ++ " as a value, use " ++ quoted ("-- " ++ w)) else ""
  return failure (msg ++ hint) (if long then usage cmd seen else fullUsage cmd)

-- Argument groups are normally flattened into options, except in the usage
-- attached to a flag accidentally given an equals-value.
def groups (cmd : String) : List (List String) :=
  if isRun cmd || cmd == "scan" then
    [[""] ++ inputArgs.map Arg.key, outputArgs.map Arg.key, contextArgs.map Arg.key] ++
      (if cmd == "scan" then [["filter"] ++ overrides] else [])
  else if cmd == "test" then [["test-dir","snapshot-dir","skip-snapshot-tests","update-all","interactive","filter","include-off","color"]]
  else if cmd == "new" then [["", "lang", "yes"]]
  else if cmd == "" then [["config"]]
  else []

def groupUsage (cmd : String) (seen : List String) (key : String) : String := Id.run do
  let gs := groups cmd
  let active := (seen.filterMap (fun k => gs.find? (fun g => g.contains k))).eraseDups
  let skip (k : String) := active.any (·.contains k)
  let argKeys := ((if isRun cmd then ["pattern"] else []) ++ seen ++ [key]).eraseDups
  let opts := (argKeys.filter (fun k => k != "" && !skip k)).map (label cmd)
  let posName := match position cmd with
    | .paths => "PATHS"
    | .name => "NAME"
    | .shell => "SHELL"
    | _ => ""
  let gtext := active.map fun g => "<" ++ String.intercalate "|" (g.map (fun k =>
    if k.isEmpty then posName else label cmd k)) ++ ">"
  let tail := if cmd == "" then "<COMMAND>" else if skip "" then "" else positionalLabel cmd (seen.contains "")
  return String.intercalate " " ([executable cmd] ++ opts ++ gtext ++ (if tail.isEmpty then [] else [tail]))

def extraValue (cmd : String) (seen : List String) (a : Arg) (v : String) : Reply :=
  failure ("unexpected value " ++ quoted v ++ " for " ++ quoted a.label ++ " found; no more were expected")
    (groupUsage cmd seen a.key)

end Ag.CliErrors
