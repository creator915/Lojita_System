import Cheat.Types
import Cheat.ConfigFlow
import Cheat.ConfigYaml
namespace Cheat.ConfigDecode
open Cheat.Types Cheat.ConfigFlow

abbrev Field := Nat × String × YVal
abbrev DecodeM := StateM (List String)

def nullVal : YVal → Bool
  | .atom _ s false => ["", "~", "null", "Null", "NULL"].contains s
  | _ => false

def scalarTag (s : String) (q : Bool) : String := Id.run do
  if q then return "str"
  if ["true","True","TRUE","false","False","FALSE"].contains s then return "bool"
  if [".nan",".inf","+.inf","-.inf"].contains s.toLower then return "float"
  let v := (s.replace "_" "").toLower.toList
  let ds := if v.head? == some '+' || v.head? == some '-' then v.drop 1 else v
  let t := String.ofList ds
  if ds.length >= 10 && ds[4]? == some '-' && ds[7]? == some '-' &&
     (ds.take 4).all Char.isDigit && (ds.drop 5 |>.take 2).all Char.isDigit &&
     (ds.drop 8 |>.take 2).all Char.isDigit then return "timestamp"
  let baseN := if t.startsWith "0x" then 16 else if t.startsWith "0o" then 8
               else if t.startsWith "0b" then 2 else 0
  if baseN != 0 && ds.length > 2 && (ds.drop 2).all (fun c => (hexDigit c).any (· < baseN)) then
    return "int"
  if !ds.isEmpty && ds.all Char.isDigit then
    return if ds.length > 1 && ds.head? == some '0' && ds.any (· > '7') then "float" else "int"
  let ep := t.splitOn "e"
  let man := (ep.head?.getD "").toList
  if ep.length <= 2 && man.any Char.isDigit && man.all (fun c => c.isDigit || c == '.') &&
     (man.filter (· == '.')).length <= 1 &&
     (ep.length == 1 || ((ep[1]?.getD "").toInt?).isSome) then return "float"
  return "str"

def showKind : YVal → String
  | .atom _ s q =>
    let reprV := if s.utf8ByteSize > 10 then String.ofList (s.toList.take 7) ++ "..." else s
    "!!" ++ scalarTag s q ++ " " ++ String.singleton (Char.ofNat 96) ++ reprV ++ String.singleton (Char.ofNat 96)
  | .arr .. => "!!seq"
  | .obj .. => "!!map"
  | .anchor .. | .alias .. => "alias"

def addError (n : Nat) (msg : String) : DecodeM Unit :=
  modify (("  line " ++ toString n ++ ": " ++ msg) :: ·)

def badType (y : YVal) (ty : String) : DecodeM Unit :=
  addError y.line ("cannot unmarshal " ++ showKind y ++ " into " ++ ty)

def stringVal (y : YVal) : DecodeM String := do
  match y with
  | .atom _ s _ => return s
  | _ => badType y "string"; return ""

def boolVal (y : YVal) : DecodeM Bool := do
  if let .atom _ s quoted := y then
    if (!quoted && ["true","True","TRUE"].contains s) ||
       ["y","Y","yes","Yes","YES","on","On","ON"].contains s then return true
    if (!quoted && ["false","False","FALSE"].contains s) ||
       ["n","N","no","No","NO","off","Off","OFF"].contains s then return false
  badType y "bool"
  return false

def duplicates : List Field → DecodeM Bool
  | [] => pure false
  | (n,k,_) :: rest => do
    let later := rest.filter fun p => p.2.1 == k
    for field in later do
      addError field.1 ("mapping key " ++ reprStr k ++ " already defined at line " ++ toString n)
    let more ← duplicates rest
    return !later.isEmpty || more

def mergeSources (v : YVal) : List (List Field) :=
  match v with
  | .obj _ fields => [fields]
  | .arr _ vals => vals.filterMap fun | .obj _ fs => some fs | _ => none
  | _ => []

def fieldsWithMerge (fs : List Field) : DecodeM (List Field) := do
  if ← duplicates fs then return []
  let mut out := fs.filter (fun f => f.2.1 != "<<")
  if let some (_,_,v) := fs.find? (fun f => f.2.1 == "<<") then
    for group in mergeSources v do
      for field in group do
        if out.all (fun p => p.2.1 != field.2.1) then out := out ++ [field]
  return out

def tags (v : YVal) : DecodeM (List String) := do
  match v with
  | .arr _ vs => (vs.filter (!nullVal ·)).mapM stringVal
  | _ => badType v "[]string"; return []

def pathSpec (y : YVal) : DecodeM PathSpec := do
  let .obj _ raw := y | badType y "cheatpath.Path"; return {}
  let mut p : PathSpec := {}
  for (_, key, v) in (← fieldsWithMerge raw) do
    if nullVal v then continue
    match key with
    | "name" => p := {p with name := ← stringVal v}
    | "path" => p := {p with path := ← stringVal v}
    | "tags" => p := {p with tags := ← tags v}
    | "readonly" => p := {p with readonly := ← boolVal v}
    | _ => pure ()
  return p

def cheatpaths (v : YVal) : DecodeM (List PathSpec) := do
  match v with
  | .arr _ vs => (vs.filter (!nullVal ·)).mapM pathSpec
  | _ => badType v "[]cheatpath.Path"; return []

def config (y : YVal) (file : String) : DecodeM Config := do
  let mut c : Config := {file}
  if nullVal y then return c
  let .obj _ raw := y | badType y "config.Config"; return c
  for (_, key, v) in (← fieldsWithMerge raw) do
    if nullVal v then continue
    match key with
    | "editor" => c := {c with editor := ← stringVal v}
    | "pager" => c := {c with pager := ← stringVal v}
    | "style" => c := {c with style := ← stringVal v}
    | "formatter" => c := {c with formatter := ← stringVal v}
    | "colorize" => c := {c with colorize := ← boolVal v}
    | "cheatpaths" => c := {c with paths := ← cheatpaths v}
    | "path" => c := {c with file := ← stringVal v}
    | _ => pure ()
  return c

def decode (input file : String) : Except String Config := do
  let y ← Cheat.ConfigYaml.parse input
  let (c, errors) := (config y file).run []
  if errors.isEmpty then return c
  throw ("yaml: unmarshal errors:\n" ++ "\n".intercalate errors.reverse)

end Cheat.ConfigDecode
