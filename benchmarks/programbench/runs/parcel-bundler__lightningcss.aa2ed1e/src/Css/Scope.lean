import Css.Types
import Css.Syntax
import Css.Hash
import Css.Model
namespace Css.Scope
open Css.Types Css.Syntax Css.Model

structure Part where
  kind : String
  name : String
  fromPath : String := ""
  deriving Inhabited, BEq

structure Exported where
  key : String
  name : String
  referenced : Bool := false
  composed : List Part := []
  deriving Inhabited

abbrev Exports := List Exported

structure Names where
  pattern : String
  root : Bool
  dashed : Bool
  deriving Inhabited

def names (ctx : Context) (file : String) : Names :=
  let pat := ctx.opts.pattern
  let origin := ((ctx.sources.find? (·.path == file)).map Source.origin).getD file
  let digest := if ctx.opts.bundle && ctx.opts.filename != file then Css.Hash.hashLiteral origin else Css.Hash.hash file
  let pat := pat.replace "[hash]" (digest (pat.startsWith "[hash]"))
  let pat := if pat.contains "[content-hash]" then
      let content := ((ctx.sources.find? (·.path == file)).map Source.content).getD ""
      pat.replace "[content-hash]" (Css.Hash.hashLiteral content (pat.startsWith "[content-hash]"))
    else pat
  ⟨pat.replace "[name]" ((bareName file).replace "." "-"), ctx.opts.filename == file, ctx.opts.dashed⟩

def qualify (n : Names) (key : String) :=
  if key.startsWith "--" then "--" ++ n.pattern.replace "[local]" (key.drop 2).toString
  else n.pattern.replace "[local]" key

def rename (n : Names) (key : String) (referenced : Bool := false) : StateM Exports String := do
  let full := qualify n key
  if n.root then
    let ex ← get
    if !ex.any (·.key == key) then set ({key, name := full, referenced} :: ex)
    else if referenced then set (ex.map fun e => if e.key == key then {e with referenced := true} else e)
  return full

def chunks (s : String) : List String := Id.run do
  let mut acc := []
  let mut name := ""
  let mut esc := false
  for c in s.toList do
    if ident c || esc || c == '\\' then
      name := name.push c
      esc := !esc && c == '\\'
    else
      if name != "" then acc := name :: acc
      name := ""
      acc := String.singleton c :: acc
  if name != "" then acc := name :: acc
  return acc.reverse

def selector (n : Names) (s : String) : StateM Exports String := do
  let mut out := ""
  let mut skip := 0
  let mut stack : List (Bool × Bool) := []
  let mut enabled := true
  let mut square := 0
  let mut prev := ""
  let mut quoted := false
  let mut words := chunks s
  for w in words do
    words := words.drop 1
    if skip > 0 then
      skip := skip-1
      continue
    if w == "\"" || w == "'" then quoted := !quoted
    if quoted then
      out := out ++ w
      prev := ""
      continue
    if w == "[" then square := square+1
    if w == "]" then square := square-1
    if w == ":" && square == 0 && ["global","local"].contains (words.headD "") &&
       words[1]? == some "(" then
      stack := (true,enabled) :: stack
      enabled := words.head? == some "local"
      skip := 2
      prev := ""
      continue
    if w == "(" then stack := (false, enabled) :: stack
    if w == ")" then
      if let (special, was) :: rest := stack then
        stack := rest
        enabled := was
        if special then
          prev := ""
          continue
    if enabled && square == 0 && (prev == "." || prev == "#") && ident (w.toList.headD ' ') then
      out := out ++ (← rename n w)
    else out := out ++ w
    prev := w
  return out

def compose (ctx : Context) (file : String) (n : Names) (sels : List String) (value : String) : StateM Exports Unit := do
  let ps := (value.splitOn " from ")
  let path := unquote (trim (ps[1]?.getD ""))
  let mut extra := []
  for s in ((ps.headD "").splitOn " ").filter (!·.isEmpty) do
    let p : Part := if path == "" then {kind := "local", name := qualify n s}
      else if path == "global" then {kind := "global", name := s}
      else if ctx.opts.bundle then {kind := "local", name := qualify (names ctx (resolve file path)) s}
      else {kind := "dependency", name := s, fromPath := path}
    extra := extra ++ [p]
  if n.root then
    modify fun xs => xs.map fun e =>
      if sels.contains ("." ++ e.key) then {e with composed := (e.composed ++ extra).eraseDups}
      else e

def atHeader (n : Names) (s : String) : StateM Exports String := do
  let tag := atName s
  if tag.endsWith "keyframes" || tag == "@counter-style" || tag == "@container" ||
      (tag == "@property" && n.dashed) then
    let tail := afterName s
    let key := nameOf tail
    if !key.isEmpty && key != "not" && key != "style" then
      return tag ++ " " ++ (← rename n key) ++ (tail.drop key.length).toString
  return s

def animationOther (x : String) :=
  ["reverse","alternate","alternate-reverse","forwards","backwards","both","infinite","running","paused",
   "linear","ease","ease-in","ease-out","ease-in-out","step-start","step-end"].contains x

def decl (n : Names) (prop value : String) : StateM Exports (String × String) := do
  let p ← if n.dashed && prop.startsWith "--" then rename n prop else pure prop
  let anim := prop.endsWith "animation" || prop.endsWith "animation-name"
  let ls := prop == "list-style" || prop == "list-style-type"
  let con := prop == "container" || prop == "container-name"
  let grid := prop.startsWith "grid"
  if !(n.dashed || anim || ls || con || grid) then return (p, value)
  let mut depth := 0
  let mut slots := false
  let mut result := ""
  let mut rest := chunks value
  let mut prev := ""
  for w in rest do
    rest := rest.drop 1
    if w == "(" then depth := depth+1
    if w == ")" then depth := depth-1
    if w == "[" || w == "]" then slots := w == "["
    if w == "\"" then slots := !slots
    let isWord := ident (w.toList.headD ' ') && !(w.toList.headD ' ').isDigit && rest.head? != some "("
    let common := ["none","normal","initial","revert","auto","inherit","unset","important"].contains w
    let isRef := (anim && (prop.endsWith "-name" || !animationOther w)) ||
      (ls && !["disc","circle","square","decimal","inside","outside","lower-roman","upper-roman","lower-alpha","upper-alpha"].contains w)
    let doScope := isRef || (con && !["size","inline-size","style"].contains w) ||
      (grid && (slots || (!prop.contains "template" && !prop.contains "auto" && w != "span" && w != "dense")))
    if w.startsWith "--" && n.dashed && depth > 0 then
      result := result ++ (← rename n w true)
    else if depth == 0 && isWord && !common && doScope && prev != "." then
      result := result ++ (← rename n w isRef)
    else result := result ++ w
    prev := w
  return (p, result)

def partJson (file : Bool) (p : Part) :=
  let kind := "\"type\":" ++ json p.kind
  let path := if p.fromPath.isEmpty then "" else ",\"specifier\":" ++ json p.fromPath
  let body := "\"name\":" ++ json p.name ++ path
  "{" ++ (if file then kind ++ "," ++ body else body ++ "," ++ kind) ++ "}"

def entry (file : Bool) (e : Exported) :=
  let name := "\"name\":" ++ json e.name
  let body := "\"composes\":[" ++ String.intercalate "," (e.composed.map (partJson file)) ++
      "],\"isReferenced\":" ++ toString e.referenced
  json e.key ++ ":{" ++ (if file then name ++ "," ++ body else body ++ "," ++ name) ++ "}"

def exportsJson (xs : Exports) (file : Bool) :=
  let xs := xs.mergeSort (fun a b => a.key <= b.key)
  "{" ++ String.intercalate "," (xs.map (entry file)) ++ "}"

end Css.Scope
