import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import Env.Types
import Env.Config
import Env.Proc
import Env.Rc
namespace Env.Words
open LojitaCtx.Posix Env.Types
open Env.Config

-- A line-oriented lexer. Preserve quoting until evaluation, so later assignments
-- observe the bindings from the previous statement.
def statements (src : String) : List (Nat × String) := Id.run do
  let mut acc := []
  let mut line := 1
  let mut start := 1
  let mut q := none
  let mut comment := false
  let mut escaped := false
  let mut depth := 0
  let mut cur := ""
  for c in (src ++ "\n").toList do
    if comment && c != '\n' then continue
    comment := false
    if escaped then
      escaped := false
      if c != '\n' then cur := (cur.push '\\').push c
    else if c == '\\' && q != some '\'' then escaped := true
    else if q == some c then
      q := none
      cur := cur.push c
    else if q.isSome then cur := cur.push c
    else if c == '\'' || c == '"' then
      q := some c
      cur := cur.push c
    else if c == '#' && (cur.isEmpty || cur.endsWith " " || cur.endsWith "\t") then comment := true
    else if (c == ';' || c == '\n') && depth == 0 then
      let l := trim cur
      if l != "" then acc := (start,l) :: acc
      cur := ""
      start := if c == '\n' then line+1 else line
    else
      if c == '(' then depth := depth+1
      if c == ')' then depth := depth-1
      cur := cur.push c
    if c == '\n' then line := line+1
  if trim cur != "" then acc := (start,trim cur) :: acc
  return acc.reverse

def isName (c : Char) := c.isAlphanum || c == '_'

def param (env : Vars) (key : String) (strict : Bool) : Except String String := do
  if key.startsWith "#" then return toString (getv env (key.drop 1).toString).length
  let k := String.ofList (key.toList.takeWhile isName)
  let x := lookup env k
  let v := x.getD ""
  let mods := (key.drop k.length).toString
  let colon := mods.startsWith ":"
  let missing := x.isNone || (colon && v == "")
  let op := if colon then (mods.drop 1).toString else mods
  let arg := (op.drop 1).toString
  let word := if arg.startsWith "$" then getv env (arg.drop 1).toString else unquote arg
  if op.startsWith "-" || op.startsWith "=" then return if missing then word else v
  if op.startsWith "+" then return if missing then "" else word
  if op.startsWith "?" && missing then throw (k ++ ": " ++ word)
  if strict && x.isNone && k != "" then throw (k ++ ": unbound variable")
  if op.startsWith "##*/" then return (v.splitOn "/").getLast?.getD ""
  if op == "%/*" then return parent v
  if op == "^^" then return v.toUpper
  if op == ",," then return v.toLower
  return v

def substCommand (env : Vars) (cwd s : String) : Sys String := do
  let args := (Proc.splitWords s).map fun a =>
    if a.startsWith "$" then getv env (a.drop 1).toString else a
  let cmd :: xs := args | return ""
  let p := xs.headD ""
  match cmd with
  | "pwd" => return cwd
  | "basename" => return (p.splitOn "/").getLast?.getD ""
  | "dirname" => return parent (absPath cwd p)
  | "echo" => return String.intercalate " " xs
  | "printf" => return p.replace "%s" (xs[1]?.getD "")
  | "expand_path" | "realpath" => return absPath (absPath cwd (xs[1]?.getD "")) p
  | "user_rel_path" => return shorten (getv env "HOME") p
  | "find_up" => return (← Rc.discover cwd [p]).getD ""
  | "cat" =>
    let .ok t ← readText (absPath cwd p) | return ""
    return String.ofList ((t.toList.reverse.dropWhile (· == '\n')).reverse)
  | "direnv_layout_dir" => return absPath cwd ".direnv"
  | "which" => return (← Proc.resolve env cwd p).getD ""
  | _ => return ""

def expand (env : Vars) (cwd line : String) (strict : Bool) : Sys (Except String (List String)) := do
  let mut q := none
  let mut xs := line.toList
  let mut cur := ""
  let mut active := false
  let mut acc := []
  for _ in [:line.length] do
    let c :: rest := xs | break
    xs := rest
    if q == some c then
      q := none
    else if q.isNone && (c == '\'' || c == '"') then
      q := some c
      active := true
    else if c.isWhitespace && q.isNone then
      if active then acc := cur :: acc
      cur := ""
      active := false
    else if q == some '\'' then cur := cur.push c
    else if c == '\\' then
      let a :: more := rest | break
      if q.isSome && !"\"\\$".contains a then cur := cur.push '\\'
      cur := cur.push a
      active := true
      xs := more
    else if c == '$' then
      let d :: more := rest | do
        cur := cur.push '$'
        active := true
        break
      if d == '(' then
        let body := more.takeWhile (· != ')')
        xs := more.drop (body.length+1)
        cur := cur ++ (← substCommand env cwd (String.ofList body))
      else if d == '{' || isName d || d == '?' then
        let key := if d == '{' then more.takeWhile (· != '}') else if d == '?' then [d] else rest.takeWhile isName
        xs := rest.drop (key.length + (if d == '{' then 2 else 0))
        match param env (String.ofList key) strict with
        | .ok v => cur := cur ++ v
        | .error e => return .error e
      else cur := cur.push '$'
      active := active || cur != ""
    else if q.isNone && c == '~' && (!active || cur.endsWith "=") then
      cur := cur ++ getv env "HOME"
      active := true
    else
      cur := cur.push c
      active := true
  if let some c := q then
    return .error ("unexpected EOF while looking for matching " ++ String.singleton (Char.ofNat 96) ++ String.singleton c ++ "'")
  if active then acc := cur :: acc
  return .ok acc.reverse

end Env.Words
