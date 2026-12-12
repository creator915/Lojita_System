import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import Env.Types
namespace Env.Config
open LojitaCtx.Posix Env.Types

structure Context where
  env : Vars
  cwd : String
  self : String
  home : String
  config : String
  dataDir : String
  cache : String
  bash : String := "/usr/bin/bash"
  timeout : String := "5s"
  disableStdin : Bool := false
  dotenv : Bool := false
  strict : Bool := false
  hideDiff : Bool := false
  color : Bool := true
  format : String := "direnv: %s"
  logFilter : String := ""
  prefixes : List String := []
  exact : List String := []
  deriving Inhabited

def outBytes (fd : Fd) (bs : ByteArray) : Sys Unit := do
  let mut rest := bs
  for _ in [:bs.size + 1] do
    if rest.size == 0 then break
    match ← FreeSys.call (PolyOp.mutate (.stream fd rest none)).toSys hIo with
    | .ok n => rest := rest.extract n rest.size
    | .err .EINTR => continue
    | _ => break

def emit (fd : Fd) (s : String) : Sys Unit := outBytes fd s.toUTF8
def success (s := "") : Sys UInt32 := do
  emit 1 s
  return 0

def colorize (s : String) (bad enabled : Bool) : String :=
  if !enabled then s else if bad then "\x1b[31m" ++ s ++ "\x1b[0m" else "\x1b[0m" ++ s

def fail (s : String) : Sys UInt32 := do
  emit 2 (colorize ("direnv: error " ++ s) true true ++ "\n")
  return 1

def filterMatch (pat s : String) : Bool := Id.run do
  if pat == "" then return true
  for p in pat.splitOn "|" do
    let start := p.startsWith "^"
    let stop := p.endsWith "$"
    let body := ((p.drop (if start then 1 else 0)).dropEnd (if stop then 1 else 0)).toString
    let parts := body.splitOn ".*"
    if start && !s.startsWith (parts.headD "") then continue
    if stop && !s.endsWith (parts.getLast?.getD "") then continue
    if parts.all (s.contains ·) then return true
  return false

def fmtMsg (s : String) : String := Id.run do
  let mut pct := false
  let mut a := ""
  for x in s.toList do
    if pct then
      a := a ++ if x == '%' then "%" else "%!" ++ String.singleton x ++ "(MISSING)"
      pct := false
    else if x == '%' then pct := true
    else a := a.push x
  return if pct then a ++ "%!(NOVERB)" else a

def logMsg (c : Context) (msg : String) (bad := false) : Sys Unit := do
  if !bad && (c.format == "" || !filterMatch c.logFilter msg) then return ()
  let fmt := if bad then "direnv: %s" else c.format
  let s := if fmt.contains "%s" then fmt.replace "%s" msg
           else if fmt.contains "%v" then fmt.replace "%v" msg
           else fmt ++ "\n%!(EXTRA string=" ++ msg ++ ")"
  emit 2 (fmtMsg (colorize s bad c.color ++ "\n"))

def nonempty (s d : String) : String := if s.isEmpty then d else s
def envOr (env : Vars) (k d : String) := nonempty (getv env k) d
def defaultCtx (env : Vars) (cwd self : String) : Context :=
  let home := getv env "HOME"
  let xdg := fun k (s : String) => envOr env ("XDG_" ++ k ++ "_HOME") (home ++ "/" ++ s) ++ "/direnv"
  {env, cwd, self, home, config := envOr env "DIRENV_CONFIG" (xdg "CONFIG" ".config"),
   dataDir := xdg "DATA" ".local/share", cache := xdg "CACHE" ".cache",
   bash := envOr env "DIRENV_BASH" "/usr/bin/bash"}

def trim (s : String) := s.trimAscii.toString
def unquote (s : String) : String :=
  if s.startsWith "\"" || s.startsWith "'" then ((s.drop 1).dropEnd 1).toString else s

def pad (n w : Nat) :=
  let s := toString n
  String.ofList (List.replicate (w - s.length) '0') ++ s

def durText (n : Nat) : String :=
  let unitFrac := fun (x base w : Nat) (u : String) =>
    let f := String.ofList (((pad (x % base) w).toList.reverse.dropWhile (· == '0')).reverse)
    toString (x / base) ++ (if f == "" then "" else "." ++ f) ++ u
  if n == 0 then "0s"
  else if n < 1000 then toString n ++ "ns"
  else if n < 1000000 then unitFrac n 1000 3 "µs"
  else if n < 1000000000 then unitFrac n 1000000 6 "ms"
  else
    let secs := n / 1000000000
    (if secs ≥ 3600 then toString (secs / 3600) ++ "h" else "") ++
    (if secs ≥ 60 then toString (secs / 60 % 60) ++ "m" else "") ++
    unitFrac (n % 60000000000) 1000000000 9 "s"

def duration (s : String) : Except String String := do
  let neg := s.startsWith "-"
  let err := fun (a : String) => "time: " ++ a ++ " duration " ++ quote s
  let mut xs := (s.drop (if neg || s.startsWith "+" then 1 else 0)).toString.toList
  if xs == ['0'] then return "0s"
  if xs.isEmpty then throw (err "invalid")
  let mut n := 0
  for _ in [:s.length] do
    if xs.isEmpty then break
    let a := xs.takeWhile Char.isDigit
    xs := xs.drop a.length
    let mut f := []
    if xs.head? == some '.' then
      f := (xs.drop 1).takeWhile Char.isDigit
      xs := xs.drop (1+f.length)
    if a.isEmpty && f.isEmpty then throw (err "invalid")
    let us := xs.takeWhile fun x => !x.isDigit && x != '.'
    xs := xs.drop us.length
    let u := String.ofList us
    let mul ← match u with
      | "h" => pure 3600000000000
      | "m" => pure 60000000000
      | "s" => pure 1000000000
      | "ms" => pure 1000000
      | "us" | "µs" | "μs" => pure 1000
      | "ns" => pure 1
      | "" => throw (err "missing unit in")
      | _ => throw (err ("unknown unit " ++ quote u ++ " in"))
    n := n + ((String.ofList (a ++ f)).toNat?.getD 0) * mul / (10^f.length)
  return (if neg && n != 0 then "-" else "") ++ durText n

def expandHome (home s : String) : String :=
  if s.startsWith "~/" then absPath home (s.drop 2).toString else s

def strList (s : String) : List String :=
  (((s.drop 1).dropEnd 1).toString.splitOn ",").filterMap fun x =>
    if trim x == "" then none else some (unquote (trim x))

def exactPath (home p : String) : String :=
  if p.endsWith "/.envrc" || p.endsWith "/.env" then expandHome home p
  else
    let x := if p.startsWith "/" then absPath p ".envrc"
             else ((absPath (absPath "/" p) ".envrc").drop 1).toString
    expandHome home x

def stripComment (s : String) : String := Id.run do
  let mut q := none
  let mut a := ""
  for x in s.toList do
    if q.isNone && x == '#' then break
    if q == some x then q := none
    else if q.isNone && (x == '"' || x == '\'') then q := some x
    a := a.push x
  return trim a

def parseConfig (c : Context) (file content : String) : Except String Context := do
  let mut c := c
  let mut group := ""
  let mut num := 0
  let mut accum := ""
  let lines := content.splitOn "\n"
  let mut seen : List String := []
  for line in lines do
    num := num+1
    let l := accum ++ stripComment line
    if l == "" then continue
    let lead := "LoadConfig() failed to parse " ++ file ++ ": toml: line "
    let err := lead ++ toString num
    let hasNl := num < lines.length
    if l.startsWith "[" then
      if !l.endsWith "]" && hasNl then
        throw (lead ++ toString (num+1) ++ ": expected '.' or ']' to end table name, but got '\\n' instead")
      if !l.endsWith "]" then throw (err ++ ": expected '.' or ']' to end table name, but got '\\x00' instead")
      group := trim ((l.drop 1).dropEnd 1).toString ++ "."
      continue
    if !l.contains '=' then
      let charsLeft := (l.toList.dropWhile (fun c => c.isAlphanum || c == '_' || c == '-')).dropWhile Char.isWhitespace
      if hasNl || !charsLeft.isEmpty then
        throw (err ++ ": expected '.' or '=', but got '" ++ ((charsLeft.head?.map String.singleton).getD "\\n") ++ "' instead")
      throw (err ++ ": unexpected EOF; expected key separator '='")
    let (k,x) := split1 l "="
    let k := group ++ trim k
    let x := trim x
    if x.startsWith "[" && !x.endsWith "]" then
      if num == lines.length then
        throw (lead ++ toString (num-1) ++ " (last key \"" ++ k ++ "\"): unexpected EOF; expected value")
      accum := l
      continue
    accum := ""
    let v := unquote x
    let err := err ++ " (last key \"" ++ k ++ "\"): "
    if seen.contains k then throw (err ++ "Key '" ++ k ++ "' has already been defined.")
    seen := k :: seen
    if x == "" then throw (err ++ "expected value but found '\\n' instead")
    if (x.startsWith "\"" && !x.endsWith "\"") || (x.startsWith "'" && !x.endsWith "'") then
      throw (err ++ "strings cannot contain newlines")
    let isStr := x.startsWith "\"" || x.startsWith "'"
    let ty := if isStr then "string" else if x.startsWith "[" then "[]any"
              else if x == "true" || x == "false" then "bool" else "int64"
    if ty == "int64" && (x.toList.head?.any Char.isAlpha) && !["inf","nan"].contains x then
      throw (err ++ "expected value but found " ++ quote x ++ " instead")
    let k := if k.contains '.' then k else "global." ++ k
    let boolKeys := ["global.disable_stdin","global.strict_env","global.load_dotenv","global.hide_env_diff"]
    if boolKeys.contains k && x != "true" && x != "false" then
      throw (err ++ "incompatible types: TOML value has type " ++ ty ++ "; destination has type boolean")
    if ["whitelist.prefix","whitelist.exact"].contains k && !x.startsWith "[" then
      throw (err ++ "incompatible types: TOML value has type " ++ ty ++ "; destination has type slice")
    if ["global.bash_path","global.log_format","global.log_filter"].contains k && !isStr then
      throw (err ++ "incompatible types: TOML value has type " ++ ty ++ "; destination has type string")
    match k with
    | "global.bash_path" => c := { c with bash := nonempty v c.bash }
    | "global.warn_timeout" =>
      match duration v with
      | .ok t => c := { c with timeout := t }
      | .error e => throw (err ++ e)
    | "global.disable_stdin" => c := { c with disableStdin := v == "true" }
    | "global.load_dotenv" => c := { c with dotenv := v == "true" }
    | "global.strict_env" => c := { c with strict := v == "true" }
    | "global.hide_env_diff" => c := { c with hideDiff := v == "true" }
    | "global.log_format" => c := { c with format := if v == "-" then "" else nonempty v c.format }
    | "global.log_filter" =>
      if v.contains '[' && !v.contains ']' then
        throw ("error in log filter: error parsing regexp: missing closing ]: `[" ++ (split1 v "[").2 ++ "`")
      if v.contains '(' && !v.contains ')' then
        throw ("error in log filter: error parsing regexp: missing closing ): `" ++ v ++ "`")
      c := { c with logFilter := v }
    | "whitelist.prefix" => c := { c with prefixes := (strList x).map (expandHome c.home) }
    | "whitelist.exact" =>
      let paths := (strList x).map (exactPath c.home)
      c := { c with exact := paths.eraseDups.mergeSort }
    | _ => pure ()
  return c

def loadConfig (base : Context) : Sys (Except String Context) := do
  let mut c := base
  for name in ["direnv.toml","config.toml"] do
    let p := c.config ++ "/" ++ name
    let .ok content ← readText p | continue
    match parseConfig c p content with
    | .error e => return .error e
    | .ok cfg =>
      let color := getv c.env "TERM" == "dumb"
      c := { cfg with color, format := getv c.env "DIRENV_LOG_FORMAT" cfg.format }
    break
  let t := getv c.env "DIRENV_WARN_TIMEOUT"
  if t != "" then
    match duration t with
    | .ok timeout => c := { c with timeout }
    | .error e => logMsg c ("invalid DIRENV_WARN_TIMEOUT: " ++ e) true
  return .ok c

def validNumber (s : String) := s != "" && s.toList.all Char.isDigit && (s == "0" || !s.startsWith "0")
def validSuffix (s : String) (pre : Bool) :=
  (s.splitOn ".").all fun p => p != "" && p.toList.all (fun x => x.isAlphanum || x == '-') &&
    (!pre || !p.toList.all Char.isDigit || validNumber p)

def versionError (s : String) : Option String :=
  let v := if s.startsWith "v" then s else "v" ++ s
  let rest := (v.drop 1).toString
  let (part1, build) := split1 rest "+"
  let (base, pre) := split1 part1 "-"
  let ns := base.splitOn "."
  let n := fun (i : Nat) => ((ns[i]?).getD "0").toNat?.getD 0
  if ns.length > 3 || !ns.all validNumber ||
    (rest.contains '+' && (ns.length < 3 || !validSuffix build false)) ||
    (part1.contains '-' && (ns.length < 3 || !validSuffix pre true)) then
    some (v ++ " is not a valid semver version")
  else if n 0 > 2 || (n 0 == 2 && (n 1 > 37 || (n 1 == 37 && n 2 > 1))) then
    some ("current version v2.37.1 is older than the desired version " ++ v)
  else none

end Env.Config
