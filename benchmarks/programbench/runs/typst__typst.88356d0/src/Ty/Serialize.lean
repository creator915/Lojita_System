import Ty.Types
import Ty.Numeric
namespace Ty.Serialize
open Ty.Types
open Ty.Numeric

def quote (s : String) : String :=
  (s.foldl (fun a c =>
    match c with
    | '"' => a ++ "\\\""
    | '\\' => a ++ "\\\\"
    | '\n' => a ++ "\\n"
    | '\r' => a ++ "\\r"
    | '\t' => a ++ "\\t"
    | _ =>
      if c.toNat == 8 then a ++ "\\b"
      else if c.toNat == 12 then a ++ "\\f"
      else if c.toNat < 32 then
        let hex := "0123456789abcdef".toList
        a ++ "\\u00" ++ String.ofList [hex[c.toNat/16]!, hex[c.toNat%16]!]
      else a.push c) "\"").push '"'

def repeatStr (n : Nat) (s : String) := String.join (List.replicate n s)

def human : String → String
  | "int" => "integer"
  | "str" => "string"
  | "bool" => "boolean"
  | k => k

def kindName (x : Val) := human x.kind

def jsonAt : Nat → Bool → String → Val → String
  | 0, _, _, _ => "null"
  | n+1, pretty, pad, v =>
    let more := if pretty then pad ++ "  " else ""
    let block := fun (l r : String) (xs : List String) =>
      if xs.isEmpty then l ++ r
      else if pretty then l ++ "\n" ++ more ++ String.intercalate (",\n" ++ more) xs ++ "\n" ++ pad ++ r
      else l ++ String.intercalate "," xs ++ r
    match v with
    | .nil => "null"
    | .int i => toString i
    | .bool b => toString b
    | .float f => floatStr f
    | .arr xs => block "[" "]" (xs.map (jsonAt n pretty more))
    | .dict fs | .obj "content" _ fs =>
      block "{" "}" (fs.map fun (k,x) => quote k ++ (if pretty then ": " else ":") ++ jsonAt n pretty more x)
    | .fn .. => "\"(..) => ..\""
    | _ => quote v.string

def json (pretty : Bool) := jsonAt 180 pretty ""

def yamlStr (s : String) : String := Id.run do
  if s.contains '\n' then
    return (if s.endsWith "\n" then "|" else "|-") ++ "\n  " ++ (s.dropEnd (if s.endsWith "\n" then 1 else 0)).toString.replace "\n" "\n  "
  if s.toList.any (·.toNat < 32) then return quote s
  if s.isEmpty || s != s.trimAscii.toString || ["true","false","null","~",".nan",".inf","-.inf","-","?",":"].contains s.toLower ||
    s.endsWith ":" || s.startsWith "- " || s.contains ": " || s.contains " #" ||
    "!&*#|>'\"%@'{}[],\x60".toList.contains (s.toList.headD ' ') ||
    (s.toList.all fun c => c.isDigit || ".-+Ee".toList.contains c) && s.toList.any Char.isDigit && (s.splitOn ".").length ≤ 2 ||
    s.startsWith "0x" || s.startsWith "0o" then return "'" ++ s.replace "'" "''" ++ "'"
  return s

def indent (s : String) := s.replace "\n" "\n  "

def yamlAt : Nat → Val → String
  | 0, _ => "null"
  | n+1, v => match v with
    | .arr [] => "[]"
    | .arr xs => String.intercalate "\n" (xs.map fun x => "- " ++ indent (yamlAt n x))
    | .dict [] => "{}"
    | .dict fs | .obj "content" _ fs =>
      String.intercalate "\n" (fs.map fun (k,x) =>
        let y := yamlAt n x
        yamlStr k ++ ":" ++ (match x with
          | .arr (_::_) => "\n" ++ y
          | .dict (_::_) | .obj "content" _ _ => "\n  " ++ indent y
          | _ => " " ++ y))
    | .obj .. | .str _ => yamlStr v.string
    | .fn .. => "(..) => .."
    | _ => json false v

def yaml (v : Val) := yamlAt 180 v ++ "\n"

def serialize (c : Config) (v : Val) :=
  (if c.get "format" == "yaml" then yaml v else json (c.has "pretty") v) ++ "\n"

def showAt : Nat → Val → String
  | 0, _ => ".."
  | n+1, v =>
    let showFields := fun (fs : Fields) => String.intercalate ", " (fs.map fun (k,x) =>
      (if k.toList.all (fun c => c.isAlphanum || c == '-' || c == '_') then k else quote k) ++ ": " ++ showAt n x)
    match v with
    | .nil => "none"
    | .arr xs => "(" ++ String.intercalate ", " (xs.map (showAt n)) ++ (if xs.length == 1 then ",)" else ")")
    | .dict fs => if fs.isEmpty then "(:)" else "(" ++ showFields fs ++ ")"
    | .fn .. => "(..) => .."
    | .obj "content" name fs =>
      match name with
      | "text" => "[" ++ (v.get "text").string ++ "]"
      | "space" => "[ ]"
      | "sequence" => "sequence(" ++ String.intercalate ", " ((v.get "children").list.map (showAt n)) ++ ")"
      | "styled" => "styled(child: " ++ showAt n (v.get "child") ++ ", ..)"
      | _ => name ++ "(" ++ showFields fs.tail ++ ")"
    | .obj "symbol" sym _ => "symbol(" ++ quote sym ++ ")"
    | .obj _ s _ => s
    | _ => json false v

def showVal := showAt 120

def same (a b : Val) : Bool :=
  if a.kind != b.kind then false else showVal a == showVal b

def insert (fs : Fields) (k : String) (x : Val) : Fields :=
  if (fs.lookup k).isSome then fs.map fun (a,v) => (a, if k == a then x else v) else fs ++ [(k,x)]

def merge (fs gs : Fields) := gs.foldl (fun a (k,x) => insert a k x) fs

end Ty.Serialize
