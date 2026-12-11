import Delta.Types
import Delta.Manual
namespace Delta.Cli
open Delta.Types Delta.Manual

structure Args where
  opts : Options := []
  files : List String := []
  deriving Inhabited

def ansi (x s : String) := esc ++ x ++ "m" ++ s ++ reset
def yellow := ansi "33"
def green := ansi "32"
def bold := ansi "1"
def err (s : String) := esc ++ "1m" ++ ansi "31" "error:" ++ " " ++ s ++ "\n\nFor more information, try '" ++ bold "--help" ++ "'.\n"
def useMsg := "\n\n" ++ esc ++ "1m" ++ ansi "4" "Usage:" ++ " " ++ bold "executable" ++ " "
def posArgs := " [MINUS_FILE] [PLUS_FILE]"
def usage := useMsg ++ "[OPTIONS]" ++ posArgs
def tip := "\n\n  " ++ green "tip:" ++ " "

-- Jaro-Winkler similarity (fixed point), for clap-style suggestions.
def similarity (x y : String) : Nat := Id.run do
  if x.isEmpty || y.isEmpty then return 0
  let a := x.toList.toArray
  let b := y.toList.toArray
  let w := (max a.size b.size) / 2 - 1
  let mut used := Array.replicate b.size false
  let mut seq := #[]
  let mut pre := 0
  for i in [:a.size] do
    if pre == i && pre < 4 && b[i]? == a[i]? then pre := pre+1
    for j in [i-w:min b.size (i+w+1)] do
      if !used[j]! && a[i]! == b[j]! then
        used := used.set! j true
        seq := seq.push a[i]!
        break
  let m := seq.size
  if m == 0 then return 0
  let mut k := 0
  let mut diff := 0
  for j in [:b.size] do
    if used[j]! then
      if seq[k]! != b[j]! then diff := diff+1
      k := k+1
  let v := (m*10000/a.size + m*10000/b.size + (m-diff/2)*10000/m) / 3
  return if v > 7000 then v + pre*(10000-v)/10 else v

def suggest (s : String) (vs : List String) : String :=
  (vs.foldl (fun (best : Nat × String) x =>
    let n := similarity s x
    if n > best.1 then (n,x) else best) (8000,"")).2

def unexpected (s : String) (pos : Bool := false) :=
  let msg := "unexpected argument '" ++ yellow s ++ "' found"
  let list := specs.filter fun x => !["help","version"].contains x.name
  let sim := if !pos && s.startsWith "--" then suggest (drop s 2) (list.map (·.name)) else ""
  if pos then err (msg ++ usage)
  else if sim == "" then err (msg ++ tip ++ "to pass '" ++ yellow s ++ "' as a value, use '" ++ green ("-- " ++ s) ++ "'" ++ usage)
  else err (msg ++ tip ++ "a similar argument exists: '" ++ green ("--" ++ sim) ++ "'" ++ useMsg ++ "<" ++
    String.intercalate "|" (list.map Opt.title) ++ "|MINUS_FILE|PLUS_FILE>")

def possibles (o : Opt) := if o.values == [] then "" else
  "\n  [possible values: " ++ String.intercalate ", " (o.values.map green) ++ "]"

def valError (o : Opt) (x : String) : Option String := Id.run do
  let msg := "invalid value '" ++ yellow x ++ "' for '" ++ bold o.title ++ "'"
  if o.values != [] && !o.values.contains x then
    let v := suggest x o.values
    return some (err (msg ++ possibles o ++ (if v == "" then "" else tip ++ "a similar value exists: '" ++ green v ++ "'")))
  if ["tabs","diff-stat-align-width","max-line-length","max-syntax-highlighting-length","line-buffer-size"].contains o.name && x.toNat?.isNone then
    return some (err (msg ++ ": " ++ if x == "" then "cannot parse integer from empty string" else "invalid digit found in string"))
  if o.name == "max-line-distance" && ((x.replace "." "").toNat?.isNone || (x.splitOn ".").length > 2) then
    return some (err (msg ++ ": invalid float literal"))
  return none

def parse (args : List String) : Except String Args := do
  let mut result : Args := {}
  let mut ended := false
  let mut pending : Option Opt := none
  for arg in args do
    let isOpt := arg.length > 1 && arg.startsWith "-"
    if let some o := pending then
      if isOpt then
        if arg.startsWith "--" && !specs.any (fun e => e.name == ((drop arg 2).splitOn "=").headD "") then throw (unexpected ((arg.splitOn "=").headD arg))
        if !(arg.startsWith "--") && !specs.any (fun e => e.short == take arg 2) then throw (unexpected (take arg 2))
        throw (err ("a value is required for '" ++ yellow o.title ++ "' but none was supplied" ++ possibles o))
      if let some e := valError o arg then throw e
      result := {result with opts := (o.name,arg) :: result.opts}
      pending := none
    else if ended || !isOpt then
      if result.files.length >= 2 then throw (unexpected arg true)
      result := {result with files := result.files ++ [arg]}
    else if arg == "--" then ended := true
    else
      let long := arg.startsWith "--"
      let mut rest := drop arg (if long then 2 else 1)
      for _ in [:arg.length] do
        if rest.isEmpty then break
        let name := if long then (rest.splitOn "=").headD "" else "-" ++ take rest 1
        let some o := specs.find? (fun e => if long then e.name == name else e.short == name)
          | throw (unexpected (if long then "--" ++ name else name))
        rest := drop rest (if long then name.length else 1)
        if o.name == "help" || o.name == "version" then
          return {opts := [(o.name, if long then "long" else "short")]}
        if (lookup result.opts o.name).isSome then
          throw (err ("the argument '" ++ yellow o.title ++ "' cannot be used multiple times" ++ usage))
        if o.arg == "" then
          if rest.startsWith "=" then
            throw (err ("unexpected value '" ++ yellow (drop rest 1) ++ "' for '" ++ bold o.title ++
              "' found; no more were expected" ++ useMsg ++ bold o.title ++ posArgs))
          result := {result with opts := (o.name,"true") :: result.opts}
        else
          if rest.isEmpty then pending := some o
          else
            let x := if rest.startsWith "=" then drop rest 1 else rest
            if let some e := valError o x then throw e
            result := {result with opts := (o.name,x) :: result.opts}
          break
  if let some o := pending then
    throw (err ("a value is required for '" ++ yellow o.title ++ "' but none was supplied" ++ possibles o))
  return result

end Delta.Cli
