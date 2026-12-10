import Dutree.Types
import LojitaCtx.Posix.Types
namespace Dutree.Colors
open Dutree.Types

abbrev Palette := List (String × String)

-- Accept escaped delimiters in suffix names. Entries later in LS_COLORS
-- take precedence over earlier entries.
private def entries : List Char → String → String → Bool → Palette → Palette
  | [], k, v, hasEq, acc => if hasEq then (k, v) :: acc else acc
  | '\\' :: c :: cs, k, v, hasEq, acc =>
    if hasEq then entries cs k (v.push c) true acc else entries cs (k.push c) v false acc
  | ':' :: cs, k, v, hasEq, acc =>
    entries cs "" "" false (if hasEq then (k,v) :: acc else acc)
  | '=' :: cs, k, v, false, acc => entries cs k v true acc
  | c :: cs, k, v, hasEq, acc =>
    if hasEq then entries cs k (v.push c) true acc else entries cs (k.push c) v false acc

def parse (s : String) : Palette := entries s.toList "" "" false []

private def defaults : String :=
  "di=01;34:ln=01;36:pi=33:so=01;35:bd=01;33:cd=01;33:ex=01;32:su=37;41:sg=30;43:tw=30;42:ow=34;42:st=37;44"

def palette (tty : Bool) (env : List (String × String)) : Palette :=
  let var := fun key => (env.find? (fun kv => kv.1 == key)).map Prod.snd
  let forced := (var "CLICOLOR_FORCE").any fun s => !s.isEmpty && s != "0"
  if (!tty && !forced) || (var "NO_COLOR").isSome || (!forced && var "CLICOLOR" == some "0") then []
  else parse ((var "LS_COLORS").getD defaults)

private def lookup (p : Palette) (s : String) : Option String :=
  (p.find? (fun kv => kv.1 == s)).map Prod.snd

private def modeBit (a : FileAttr) (n : Nat) : Bool := a.mode &&& n != 0

private def forFile (p : Palette) (name : String) (a : FileAttr) : Option String := Id.run do
  match a.kind with
  | .directory =>
    let sticky := modeBit a 0o1000
    let writable := modeBit a 0o002
    if sticky && writable then
      if let some code := lookup p "tw" then return some code
    if writable then
      if let some code := lookup p "ow" then return some code
    if sticky then
      if let some code := lookup p "st" then return some code
    return lookup p "di"
  | .regular =>
    if modeBit a 0o4000 then
      if let some code := lookup p "su" then return some code
    if modeBit a 0o2000 then
      if let some code := lookup p "sg" then return some code
    if modeBit a 0o111 then
      if let some code := lookup p "ex" then return some code
    if a.links > 1 then
      if let some code := lookup p "mh" then return some code
    let low := name.toLower
    if let some (_, code) := p.find? (fun kv =>
      kv.1.startsWith "*" && low.endsWith ((kv.1.drop 1).toString.toLower)) then return some code
    return lookup p "fi"
  | .symlink => return lookup p "ln"
  | .fifo => return lookup p "pi"
  | .socket => return lookup p "so"
  | .block => return lookup p "bd"
  | .tty => return lookup p "cd"

private def select (p : Palette) (name : String) (m : Mark) : Option String :=
  if m.file.kind == .symlink then
    match m.target, lookup p "ln" with
    | some dst, some "target" => forFile p name dst
    | none, code => (lookup p "or").orElse (fun _ => code)
    | _, code => code
  else forFile p name m.file

/-- Only numeric SGR attributes are interpolated; attribute selection does not
    change the number of printable cells reserved for a fitted file name. -/
def paint (p : Palette) (name : String) (m : Option Mark) (s : String) : String := Id.run do
  if p.isEmpty then return s
  let some info := m | return s
  let some code := (select p name info).orElse (fun _ => lookup p "no") | return s
  if code.isEmpty || code == "0" || code == "00" ||
      !code.toList.all (fun c => c.isDigit || c == ';') then return s
  return "\x1b[" ++ code ++ "m" ++ s ++ "\x1b[0m"

end Dutree.Colors
