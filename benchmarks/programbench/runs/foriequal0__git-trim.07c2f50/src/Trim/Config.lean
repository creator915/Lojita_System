import Trim.Types
import Trim.Flow
namespace Trim.Config
open Trim.Types Trim.Flow

abbrev Config := List (String × String)

-- Parse "config --show-scope --null --list"; both the scope and key/value
-- entry are NUL terminated. A bare key means true. Ignore command scope,
-- as the native repository config only reads the backing files.
def entries : List String → Config
  | scope :: raw :: xs =>
    if scope == "command" then entries xs
    else
      let key := (raw.takeWhile (· != '\n')).toString
      let value := if key == raw then "true" else (raw.drop (key.length + 1)).toString
      (key, value) :: entries xs
  | _ => []

def read : Script Config :=
  letI := scriptMonad
  do
    let r ← git ["config", "--null", "--show-scope", "--list"]
    return entries (r.out.splitOn "\x00")

def values (cfg : Config) (key : String) : List String :=
  cfg.filterMap fun (k, v) => if k == key then some v else none

def lookup (cfg : Config) (key : String) := (values cfg key).getLast?

def listSetting (cfg : Config) (key : String) (cli : List String) (fallback : List String := []) :=
  if !cli.isEmpty then cli else
  let vs := values cfg ("trim." ++ key)
  if vs.isEmpty then fallback else
    (vs.flatMap (·.splitOn ",")).filter (!·.isEmpty)

def integer (s : String) : Option Int :=
  let v := s.toLower
  let (n, scale) := match v.toList.getLast? with
    | some 'k' => ((v.dropEnd 1).toString, 1024)
    | some 'm' => ((v.dropEnd 1).toString, 1048576)
    | some 'g' => ((v.dropEnd 1).toString, 1073741824)
    | _ => (v, 1)
  let neg := n.startsWith "-"
  let raw := if n.startsWith "+" || neg then (n.drop 1).toString else n
  let radix := if raw.startsWith "0x" then 16 else if raw.startsWith "0" then 8 else 10
  let digits := if radix == 16 then (raw.drop 2).toString else raw
  do
    if digits.isEmpty then none
    let mut magnitude := 0
    for d in digits.toList do
      let v := if d.isDigit then d.toNat - 48 else if d >= 'a' && d <= 'f' then d.toNat - 87 else 16
      if v >= radix then none
      magnitude := magnitude * radix + v
      if magnitude > 9223372036854775808 then none
    let scaled := magnitude * scale
    if scaled > (if neg then 9223372036854775808 else 9223372036854775807) then none
    return if neg then -(Int.ofNat scaled) else Int.ofNat scaled

def readBool (cfg : Config) (key : String) (fallback : Bool) : Except Result Bool := do
  let some v := lookup cfg key | return fallback
  match v.toLower with
  | "true" | "on" | "yes" => return true
  | "false" | "off" | "no" | "" => return false
  | _ =>
    if let some n := integer v then return n != 0
    throw (failure ("failed to parse '" ++ v ++ "' as a boolean value; class=Config (7)"))

def boolSetting (cfg : Config) (key : String) (yes no : Bool) : Except Result Bool := do
  if yes && no then
    throw { code := 255, err := "Error: Flag '" ++ key ++ "' and 'no-" ++ key ++ "' cannot be used simultaneously\n" }
  if yes || no then return yes
  readBool cfg ("trim." ++ key) true

def intervalSetting (cfg : Config) (cli : Option Nat) : Except Result Nat := do
  if let some seconds := cli then return seconds
  let some v := lookup cfg "trim.updateinterval" | return 5
  let some n := integer v
    | throw (failure ("failed to parse '" ++ v ++ "' as an integer; class=Config (7)"))
  if n < 0 then
    throw { code := 101, err := "panicked at src/config.rs:318:9:\n`git config trim.updateInterval` cannot be negative value\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }
  return n.toNat

def resolve (cfg : Config) (cli : Trim.Types.Options) : Except Result Trim.Types.Options := do
  let update ← boolSetting cfg "update" cli.update cli.noUpdate
  let interval ← intervalSetting cfg cli.interval
  let confirm ← boolSetting cfg "confirm" cli.confirm cli.noConfirm
  let detach ← boolSetting cfg "detach" cli.detach cli.noDetach
  let bases := listSetting cfg "bases" cli.bases
  let patterns := listSetting cfg "protected" cli.protectedPatterns
  let ranges := listSetting cfg "delete" cli.ranges ["merged:origin"]
  for range in ranges do
    if let some why := checkRange range then
      let detail := if why.endsWith "Scope is empty" then "\n\nCaused by:\n    Scope is empty" else ""
      throw (failure (why ++ detail))
  return { cli with
    update, noUpdate := !update, confirm, noConfirm := !confirm, detach,
    noDetach := !detach, interval := some interval, bases, protectedPatterns := patterns,
    ranges := ranges.map normalizeRange }

end Trim.Config
