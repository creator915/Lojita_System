import Spin.Types
import Spin.TomlBase
import Spin.Toml
namespace Spin.ThemeSchema

open Spin.Types Spin.TomlBase

def colors : List String :=
  ["default", "black", "red", "green", "yellow", "blue", "magenta", "cyan", "white",
    "bright_black", "bright_red", "bright_green", "bright_yellow", "bright_blue",
    "bright_magenta", "bright_cyan", "bright_white"]

def colorCode (p : Loc) (name : String) (bg : Bool) : Result String := do
  let i := colors.idxOf name
  if i == colors.length then
    return ← bad p ("unknown variant `" ++ name ++ "`, expected one of " ++
      String.intercalate ", " (colors.map (fun c => "`" ++ c ++ "`")))
  let n := if i == 0 then 39 else if i ≤ 8 then 29+i else 81+i
  return toString (if bg then n+10 else n)

def color (v : V) (bg : Bool) : Result String := do
  match v with
  | .str p name => colorCode p name bg
  | .tab p _ kv =>
    match kv with
    | [(k, x)] =>
      let value ← colorCode k.toLoc k.name bg
      match x with
      | .tab _ _ [] | .arr _ _ [] => pure value
      | .tab .. => bad x.loc "expected empty table"
      | .arr .. => bad x.loc "expected empty array"
      | _ => bad x.loc ("expected table, found " ++ x.typeName)
    | [] => bad p "wanted exactly 1 element, found 0 elements"
    | _ => bad p "wanted exactly 1 element, more than 1 element"
  | _ => bad v.loc "wanted string or table"

def objFields (name : String) (fs : List String) (v : V) : Result (List (String × V)) :=
  match v with
  | .tab _ _ fields => pure ((entries fields).map fun (k,x) => (k.name,x))
  | .arr _ _ vs => pure (fs.zip vs.reverse)
  | .date _ => pure []
  | x => x.expected ("struct " ++ name)

def objLength (name : String) (n : Nat) (v : V) : Result Unit :=
  match v with
  | .arr p _ vs =>
    if vs.length < n then bad p ("invalid length " ++ toString vs.length ++ ", expected struct " ++ name ++
      " with " ++ toString n ++ (if n == 1 then " element" else " elements")) else pure ()
  | _ => pure ()

def sgr (v : V) : Result String := do
  let fs ← objFields "Style" ["fg","bg","bold","faint","italic","underline"] v
  let mut comp : List (String × String) := []
  for (k,x) in fs do
    if k == "fg" || k == "bg" then
      comp := (k, ← color x (k == "bg")) :: comp
    else if let some attr := [("bold","1"),("faint","2"),("italic","3"),("underline","4")].lookup k then
      let .bool _ b := x | return ← x.expected "a boolean"
      if b then comp := (k, attr) :: comp
  pure (String.intercalate ";" (["bold","faint","italic","underline","bg","fg"].filterMap (fun k => comp.lookup k)))

def categories : List (String × (String × List String)) := [
  ("numbers", ("NumberToml", ["number"])),
  ("urls", ("UrlToml", ["http","https","host","path","query_params_key","query_params_value","symbols"])),
  ("pointers", ("PointerToml", ["number","letter","separator","separator_token","x"])),
  ("dates", ("DateToml", ["date","time","zone","separator"])),
  ("paths", ("PathToml", ["segment","separator"])),
  ("quotes", ("QuotesToml", ["quotes_token","style"])),
  ("key_value_pairs", ("KeyValueToml", ["key","separator"])),
  ("uuids", ("UuidToml", ["number","letter","dash"])),
  ("ip_addresses", ("IpToml", ["number","letter","separator"])),
  ("processes", ("UnixProcessToml", ["name","id","bracket"])),
  ("json", ("JsonToml", ["key","quote_token","curly_bracket","square_bracket","comma","colon"]))]

def parseToken (v : V) : Result String :=
  match v with
  | .str p s => if s.length == 1 then pure s else
      bad p ("invalid value: string " ++ strQuoted s ++ ", expected a character")
  | _ => v.expected "a character"

def parseCategory (k name : String) (fs : List String) (v : V) : Result (List (String × String)) := do
  let kv ← objFields name fs v
  let mut styles := []
  for (key,x) in kv do
    if fs.contains key then
      let value ← if ["quotes_token","separator_token"].contains key then parseToken x else sgr x
      styles := ((k ++ "." ++ key), value) :: styles
  objLength name fs.length v
  pure styles.reverse

def stringVal : V → Result String
  | .str _ s => pure s
  | x => x.expected "a string"

def seqVal : V → Result (List V)
  | .arr _ _ vs => pure vs.reverse
  | x => x.expected "a sequence"

def required {α : Type} (v : V) (k : String) : Option α → Result α
  | some a => pure a
  | none => bad v.loc ("missing field `" ++ k ++ "`")

def dynEntry (isRegex : Bool) (v : V) : Result (List (String × String)) := do
  let name := if isRegex then "RegexToml" else "KeywordToml"
  let key := if isRegex then "regex" else "words"
  let fields ← objFields name [key,"style"] v
  let mut words : Option (List String) := none
  let mut style : Option String := none
  for (k,x) in fields do
    if k == "words" && !isRegex then words := some (← (← seqVal x).mapM stringVal)
    if k == "regex" && isRegex then words := some [← stringVal x]
    if k == "style" then style := some (← sgr x)
  objLength name 2 v
  let ws ← required v key words
  let code ← required v "style" style
  return ws.map (fun w => ((if isRegex then "regex:" else "ansi:") ++ code,w))

def validate (o : Options) (fields : List (Key × V)) : Result Options := do
  let mut styles := o.styles
  let mut regexes := []
  let mut keywords := []
  for (k,v) in entries fields do
    if let some (name,fs) := categories.lookup k.name then
      styles := (← parseCategory k.name name fs v) ++ styles
    else if k.name == "regexes" then
      regexes := (← (← seqVal v).mapM (dynEntry true)).flatten
    else if k.name == "keywords" then
      keywords := (← (← seqVal v).mapM (dynEntry false)).flatten
  return { o with styles := styles, highlights := regexes ++ keywords ++ o.highlights }

def load (o : Options) (toml : String) : Except String Options := do
  let s := toml.toList.toArray
  let raw ← (Spin.Toml.parse s).mapError (renderErr s)
  (validate o raw).mapError (renderErr s)

end Spin.ThemeSchema

