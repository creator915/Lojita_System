import Ag.Types
namespace Ag.Options
open Ag.Types

structure Opt where
  query : Option String := none
  file : Option String := none
  output : Option String := none
  formatStr : Option String := none
  aliasDir : Option String := none
  noAlias : Bool := false
  used : List String := []
  deriving Inhabited

structure Reply where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited

def helpLong : String := "Usage: executable [OPTIONS] [QUERY]\n\nArguments:\n  [QUERY]\n          The query\n\nOptions:\n  -f, --file <FILE>\n          Optionally reads from a file instead of Stdin\n\n  -m, --format <FORMAT>\n          DEPRECATED. Use -o format=... instead. Provide a Rust std::fmt string to format output\n\n  -o, --output <OUTPUT>\n          Set output format. Options: \n          - `json`,\n          - `logfmt`\n          - `format=<rust format string>` (eg. -o format='{src} => {dst}'\n          - `legacy` The original output format, auto aligning [k=v]\n\n  -a, --alias-dir <ALIAS_DIR>\n          Specifies an alternative directory to use for aliases. Defaults to `.agrind-aliases` in all parent directories.\n\n      --no-alias\n          Disables aliases\n\n  -h, --help\n          Print help (see a summary with '-h')\n\n  -V, --version\n          Print version\n\nFor more details + docs, see https://github.com/rcoh/angle-grinder\n"
def helpShort : String := "Usage: executable [OPTIONS] [QUERY]\n\nArguments:\n  [QUERY]  The query\n\nOptions:\n  -f, --file <FILE>            Optionally reads from a file instead of Stdin\n  -m, --format <FORMAT>        DEPRECATED. Use -o format=... instead. Provide a Rust std::fmt string to format output\n  -o, --output <OUTPUT>        Set output format. One of (json|legacy|format=<rust fmt str>|logfmt)\n  -a, --alias-dir <ALIAS_DIR>  Specifies an alternative directory to use for aliases. Defaults to `.agrind-aliases` in all parent directories.\n      --no-alias               Disables aliases\n  -h, --help                   Print help (see more with '--help')\n  -V, --version                Print version\n\nFor more details + docs, see https://github.com/rcoh/angle-grinder\n"
def trailer := "\n\nFor more information, try '--help'.\n"
def usage := "Usage: executable [OPTIONS] [QUERY]"

def failCLI (s : String) : Reply := {code := 2, err := "error: " ++ s ++ trailer}
def fatal (s : String) : Reply := {code := 1, err := "Error: " ++ s ++ "\n"}

def opts : List (String × String) :=
  [("-f","--file"),("-o","--output"),("-m","--format"),("-a","--alias-dir"),
   ("-V","--version"),("-h","--help")]

def signature (name : String) :=
  name ++ match name with
  | "--file" => " <FILE>"
  | "--output" => " <OUTPUT>"
  | "--format" => " <FORMAT>"
  | "--alias-dir" => " <ALIAS_DIR>"
  | _ => ""

def splitFlag (s : String) : String × Option String :=
  if s.startsWith "--" then
    let ps := s.splitOn "="
    (ps.head!, if ps.length > 1 then some (String.intercalate "=" ps.tail!) else none)
  else
    let x := (s.take 2).toString
    let r := (s.drop 2).toString
    ((opts.lookup x).getD x,
      if r.isEmpty then none else some (if r.startsWith "=" then (r.drop 1).toString else r))

def isFlag (s : String) := s.startsWith "-" && s != "-"
def known (n : String) := ["--help","--version","--no-alias","--file","--output","--format","--alias-dir","--"].contains n

def similarity (s t : String) : Float := Id.run do
  let xs := s.toList
  let ys := t.toList.toArray
  let win := max xs.length ys.size / 2 - 1
  let mut ix := 0
  let mut picked : List Nat := []
  let mut letters : List Char := []
  for c in xs do
    let low := ix-win
    let n := min (ix+win+1) ys.size - low
    let hit := (List.range n).find? fun d =>
      let k := low+d
      !picked.contains k && ys[k]? == some c
    if let some d := hit then
      picked := (low+d) :: picked
      letters := c :: letters
    ix := ix+1
  let m := letters.length
  if m == 0 then return 0
  let other := ((List.range ys.size).filter picked.contains).map fun k => ys[k]!
  let tr := (other.zip letters.reverse).countP fun (a,b) => a != b
  return (natFloat m/natFloat xs.length + natFloat m/natFloat ys.size +
      (natFloat m-natFloat tr/2)/natFloat m) / 3

def suggest (s : String) : Option String :=
  if !s.startsWith "--" then none else
  let cands := ["file","format","output","alias-dir","no-alias","help","version"]
  let (_,hint) := cands.foldl (fun (best,hint) c =>
    let v := similarity (s.drop 2).toString c
    if v > best then (v,some ("--" ++ c)) else (best,hint)) (0.7,(none : Option String))
  hint

def badFlag (n : String) (o : Opt) : Reply :=
  let sug := suggest n
  let tip := match sug with
  | some x => "a similar argument exists: '" ++ x ++ "'"
  | none => "to pass '" ++ n ++ "' as a value, use '-- " ++ n ++ "'"
  let used := o.used.map signature ++ (sug.toList.filter (fun x => !o.used.contains x)).map signature
  let u := if !n.startsWith "--" || (used.isEmpty && o.query.isNone) then usage else
    String.intercalate " " (["Usage: executable"] ++ used ++ [if o.query.isSome then "<QUERY>" else "[QUERY]"])
  failCLI ("unexpected argument '" ++ n ++ "' found\n\n  tip: " ++ tip ++ "\n\n" ++ u)

def duplicate (name : String) := failCLI ("the argument '" ++ signature name ++ "' cannot be used multiple times\n\n" ++ usage)
def missing (name : String) := failCLI ("a value is required for '" ++ signature name ++ "' but none was supplied")
def extraVal (name value : String) := failCLI ("unexpected value '" ++ value ++ "' for '" ++ name ++
  "' found; no more were expected\n\nUsage: executable " ++ name ++ " [QUERY]")

def setOpt (o : Opt) (name value : String) : Except Reply Opt :=
  match name with
  | "--file" => if o.file.isSome then .error (duplicate name) else .ok {o with file := value, used := o.used ++ [name]}
  | "--alias-dir" => if o.aliasDir.isSome then .error (duplicate name) else .ok {o with aliasDir := value, used := o.used ++ [name]}
  | "--format" => if o.formatStr.isSome then .error (duplicate name) else .ok {o with formatStr := value, used := o.used ++ [name]}
  | _ => if o.output.isSome then .error (duplicate name) else .ok {o with output := value, used := o.used ++ [name]}

def parseArgs (o : Opt) (pos : Bool) : List String → Except Reply Opt
  | [] => .ok o
  | x :: xs => do
    if pos || !isFlag x then
      if o.query.isSome then throw (failCLI ("unexpected argument '" ++ x ++ "' found\n\n" ++ usage))
      parseArgs {o with query := x} pos xs
    else if x == "--" then parseArgs o true xs
    else
      let (n,vo) := splitFlag x
      if !known n then throw (badFlag n o)
      if ["--help","--version","--no-alias"].contains n then
        if let some v := vo then
          if x.startsWith "--" then throw (extraVal n v)
        if n == "--help" then throw {out := if x.startsWith "--" then helpLong else helpShort}
        if n == "--version" then throw {out := "ag 0.19.6\n"}
        if o.noAlias then throw (duplicate n)
        parseArgs {o with noAlias := true, used := o.used ++ [n]} false xs
      else
        match vo with
        | some v => parseArgs (← setOpt o n v) false xs
        | none =>
          match xs with
          | [] => throw (missing n)
          | v :: vs =>
            if isFlag v then
              let next := (splitFlag v).1
              if known next then throw (missing n) else throw (badFlag next o)
            parseArgs (← setOpt o n v) false vs

def chooseOutput (o : Opt) : Except Reply (String × String) := do
  let some query := o.query | throw (fatal "MissingQuery")
  if o.formatStr.isSome && o.output.isSome then throw (fatal "CantSupplyBoth")
  if o.output == some "format=" || o.output == some "format" then throw (fatal "InvalidFormatString")
  return (query, (o.formatStr.map ("format=" ++ ·)).getD (o.output.getD "legacy"))

end Ag.Options
