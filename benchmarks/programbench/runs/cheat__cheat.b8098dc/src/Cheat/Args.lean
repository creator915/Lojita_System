import Cheat.Types
namespace Cheat.Args
open Cheat.Types

structure Parsed where
  opts : Opts := {}
  set : List String := []
  deriving Repr, Inhabited

def aliases : List (String × String) :=
  [("a","all"),("b","brief"),("c","colorize"),("d","directories"),("e","edit"),("h","help"),("l","list"),("p","path"),("r","regex"),("s","search"),("t","tag"),("T","tags"),("u","update"),("v","version")]
def isStringFlag (k : String) := ["completion","edit","path","rm","search","tag"].contains k
def isBoolFlag (k : String) := ["all","brief","colorize","conf","directories","help","init","list","regex","tags","update","version"].contains k
def boolVal : String → Option Bool
  | "1" | "t" | "T" | "true" | "TRUE" | "True" => some true
  | "0" | "f" | "F" | "false" | "FALSE" | "False" => some false
  | _ => none
def withBool (o : Opts) (v : Bool) : String → Opts
  | "all" => {o with all := v}
  | "brief" => {o with brief := v}
  | "colorize" => {o with colorize := v}
  | "conf" => {o with conf := v}
  | "directories" => {o with dirs := v}
  | "help" => {o with help := v}
  | "init" => {o with initFlag := v}
  | "list" => {o with list := v}
  | "regex" => {o with regex := v}
  | "tags" => {o with tags := v}
  | "update" => {o with update := v}
  | "version" => {o with version := v}
  | _ => o
def withString (o : Opts) (v : String) : String → Opts
  | "completion" => {o with completion := v}
  | "edit" => {o with edit := v}
  | "path" => {o with path := v}
  | "rm" => {o with rm := v}
  | "search" => {o with search := v}
  | "tag" => {o with tag := v}
  | _ => o
private def hexDigits (n digits : Nat) : String :=
  String.ofList ((List.range digits).reverse.map (fun k => "0123456789abcdef".toList[(n / 16^k) % 16]?.getD '0'))
private def escapeChar (delim c : Char) : String :=
  if c == delim || c == '\\' then String.ofList ['\\',c] else
  let k := c.toNat
  match k with
  | 7 => "\\a" | 8 => "\\b" | 9 => "\\t" | 10 => "\\n" | 11 => "\\v" | 12 => "\\f" | 13 => "\\r"
  | _ =>
    if k < 32 || k == 127 then "\\x" ++ hexDigits k 2
    else if (128 ≤ k && k ≤ 160) || k == 173 || (8192 ≤ k && k ≤ 8207) || (8232 ≤ k && k ≤ 8239) || k == 65279 then "\\u" ++ hexDigits k 4
    else String.singleton c
private def goQuote (s : String) : String := "\"" ++ String.join (s.toList.map (escapeChar '"')) ++ "\""
def flagLabel (k : String) : String :=
  match aliases.find? (fun a => a.2 == k) with
  | none => "--" ++ k
  | some a => "-" ++ a.1 ++ ", --" ++ k
def remember (p : Parsed) (o : Opts) (k : String) : Parsed := { opts := o, set := k :: p.set }
def setBool (p : Parsed) (k value : String) : Except String Parsed := do
  let some v := boolVal value | throw ("invalid argument " ++ goQuote value ++ " for \"" ++ flagLabel k ++ "\" flag: strconv.ParseBool: parsing " ++ goQuote value ++ ": invalid syntax")
  return remember p (withBool p.opts v k) k
def setString (p : Parsed) (k v : String) := remember p (withString p.opts v k) k

inductive Result where
  | ready (p : Parsed)
  | need (k hint : String) (p : Parsed)
def shorts (p : Parsed) : List Char → Except String Result
  | [] => .ok (.ready p)
  | c :: more => do
    let key := String.singleton c
    let rest := String.ofList more
    let some al := aliases.find? (fun a => a.1 == key) | throw ("unknown shorthand flag: '" ++ escapeChar '\'' (if c.toNat ≥ 128 then Char.ofNat 195 else c) ++ "' in -" ++ key ++ rest)
    let k := al.2
    let v := (rest.drop 1).toString
    if rest.startsWith "=" && v != "" then
      if isStringFlag k then return .ready (setString p k v)
      return .ready (← setBool p k v)
    if isStringFlag k then
      if rest == "" then return .need k ("'" ++ key ++ "' in -" ++ key) p
      return .ready (setString p k rest)
    shorts (remember p (withBool p.opts true k) k) more

def long (p : Parsed) (arg : String) : Except String Result := do
  let body := (arg.drop 2).toString
  if body.isEmpty || body.startsWith "-" || body.startsWith "=" then throw ("bad flag syntax: " ++ arg)
  let parts := body.splitOn "="
  let k := parts.headD ""
  let vs := parts.drop 1
  let value := "=".intercalate vs
  if isBoolFlag k then return .ready (← setBool p k (if vs.isEmpty then "true" else value))
  if !isStringFlag k then throw ("unknown flag: --" ++ k)
  if vs.isEmpty then return .need k ("--" ++ k) p
  return .ready (setString p k value)

def parseAux (p : Parsed) : List String → Except String Parsed
  | [] => pure p
  | arg :: rest => do
    if arg == "--" then return {p with opts := {p.opts with args := p.opts.args ++ rest}}
    if arg == "-" || !arg.startsWith "-" then
      parseAux {p with opts := {p.opts with args := p.opts.args ++ [arg]}} rest
    else
      let result ← if arg.startsWith "--" then long p arg else shorts p (arg.toList.drop 1)
      match result with
      | .ready next => parseAux next rest
      | .need k hint q =>
        match rest with
        | [] => throw ("flag needs an argument: " ++ hint)
        | v::xs => parseAux (setString q k v) xs
def parse (args : List String) := parseAux {} args

end Cheat.Args
