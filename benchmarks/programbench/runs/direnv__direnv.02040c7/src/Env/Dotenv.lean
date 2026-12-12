import Std.Data.HashMap.Basic
namespace Env.Dotenv

private abbrev Vars := List (String × String)

-- Only assignments from this file are returned. The key list records first
-- appearance; subsequent assignments replace the value, not the position.
private structure Bindings where
  values : Std.HashMap String String := {}
  keysRev : List String := []

private def Bindings.put (b : Bindings) (key value : String) : Bindings :=
  let keysRev := if b.values.contains key then b.keysRev else key :: b.keysRev
  { values := b.values.insert key value, keysRev }

private def lookup (env : Vars) (b : Bindings) (ref : String) : String :=
  let parts := ref.splitOn ":-"
  let key := parts.headD ""
  match b.values[key]? with
  | some v => v
  | none =>
    let v := (env.lookup key).getD ""
    if v == "" then String.intercalate ":-" (parts.drop 1) else v

private def word (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def keyChar (c : Char) : Bool :=
  word c || c == '.'

-- Go-style variable expansion: single-character special parameters, or
-- everything up to the first '}' for a braced name. Values aren't rescanned.
private def expand (get : String → String) (quoted : Bool) (input : List Char) : String := Id.run do
  let mut out := ""
  let mut rest := input
  for _ in input do
    let c :: cs := rest | break
    rest := cs
    match c, cs with
    | '\\', next :: more =>
        if quoted && next != '$' then
          out := out.push (match next with | 'n' => '\n' | 'r' => '\r' | _ => next)
          rest := more
        else out := out.push c
    | '$', '{' :: more =>
        let (key, after) := more.span (· != '}')
        if after.isEmpty then rest := more
        else
          out := out ++ get (String.ofList key)
          rest := after.drop 1
    | '$', x :: tail =>
        if x.isDigit || "*#$@!?-".contains x then
          rest := tail
          out := out ++ get (String.singleton x)
        else if word x then
          let (key, after) := cs.span word
          out := out ++ get (String.ofList key)
          rest := after
        else out := out.push c
    | _, _ => out := out.push c
  return out

private def blank (c : Char) : Bool :=
  c.isWhitespace || c == '\x0c'

private def endOrComment : List Char → Bool
  | [] | '#' :: _ => true
  | _ => false

-- Recognize [export] KEY = ... and KEY: ... (colon requires whitespace).
private def assignment (s : List Char) : Option (String × List Char) := do
  let (head, rest) := s.span keyChar
  let next := rest.dropWhile blank
  let (key, after) :=
    if head == "export".toList && next.head?.any keyChar then next.span keyChar
    else (head, rest)
  guard (!key.isEmpty)
  let sep :: tail := after.dropWhile blank | none
  if sep == '=' || (sep == ':' && tail.head?.any blank) then
    return (String.ofList key, tail.dropWhile blank)
  else
    none

private structure Pending where
  key : String
  delim : Char
  rev : List Char := []

-- Keep escapes for expansion, skipping over escaped closing quotes here.
-- Nothing after an opening quote is trimmed, even on continuation lines.
private def scan (q : Char) (rev : List Char) : List Char → List Char × Option (List Char)
  | [] => ('\n' :: rev, none)
  | '\\' :: c :: cs => scan q (c :: '\\' :: rev) cs
  | c :: cs => if c == q then (rev, some cs) else scan q (c :: rev) cs

private structure State where
  bindings : Bindings := {}
  pending : Option Pending := none

private def invalid (line : String) : String :=
  "invalid line: " ++ line

private def quotedLine (env : Vars) (b : Bindings) (p : Pending)
    (cs : List Char) (line : String) : Except String State := do
  let (rev, trailing) := scan p.delim p.rev cs
  match trailing with
  | none => return { bindings := b, pending := some { p with rev := rev } }
  | some tail =>
      unless endOrComment (tail.dropWhile blank) do throw (invalid line)
      let v := if p.delim == '\'' then String.ofList rev.reverse
               else expand (lookup env b) true rev.reverse
      return { bindings := b.put p.key v }

private def parseLine (env : Vars) (st : State) (line : String) : Except String State := do
  let b := st.bindings
  if let some p := st.pending then
    return ← quotedLine env b p line.toList line
  let start := line.toList.dropWhile blank
  if endOrComment start then return st
  let some (key, value) := assignment start | throw (invalid line)
  if let q :: cs := value then
    if q == '"' || q == '\'' then
      return ← quotedLine env b { key, delim := q } cs line
  let (bare, tail) := value.span (fun c => !blank c && c != '#')
  unless endOrComment (tail.dropWhile blank) do throw (invalid line)
  let v := expand (lookup env b) false bare
  return { bindings := b.put key v }

-- Only the input file contributes output keys; env supplies initial values
-- for expansion. Expand each assignment before replacing its previous value.
def parse (env : List (String × String)) (content : String) :
    Except String (List (String × String)) := do
  let text := content.replace "\r\n" "\n"
  let state ← (text.splitOn "\n").foldlM (parseLine env) {}
  if state.pending.isSome then throw "unclosed quoted value in .env file"
  let b := state.bindings
  return b.keysRev.foldl (fun acc key => (key, b.values.getD key "") :: acc) []

end Env.Dotenv
