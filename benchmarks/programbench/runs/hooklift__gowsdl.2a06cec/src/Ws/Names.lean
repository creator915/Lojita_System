import Ws.Core
namespace Ws.Names
open Ws.Core

def keywords := ["break", "case", "chan", "const", "continue", "default", "defer",
  "else", "fallthrough", "for", "func", "go", "goto", "if", "import", "interface",
  "map", "package", "range", "return", "select", "struct", "switch", "type", "var"]

def protect (s : String) := if keywords.contains s then s ++ "_" else s

def goPrimitives := ["string", "int", "int8", "int16", "int32", "int64", "uint16",
  "uint32", "float32", "float64", "byte", "bool"]

def alpha (c : Char) : Bool := c.isAlpha || c == '_' ||
  (c.toNat ≥ 192 && c.toNat < 8192) || (c.toNat ≥ 12352 && c.toNat < 55204)

def sanitize (s : String) : String := s.toList.foldl (fun acc c =>
    match c with
    | '-' | '.' => acc.push '_'
    | '@' => acc ++ "At"
    | '+' => acc ++ "Plus"
    | _ => if alpha c || c.isDigit then acc.push c else acc) ""

def firstUpper (c : Char) : Char :=
  let n := c.toNat
  if (224 ≤ n && n ≤ 254 && n != 247) || (945 ≤ n && n ≤ 971) ||
     (1072 ≤ n && n ≤ 1103) then Char.ofNat (n-32) else c.toUpper

def cap (s : String) (pub : Bool := true) : String :=
  if !pub || goPrimitives.contains s then s else
  match s.toList with
  | [] => "EmptyString"
  | c :: rest => String.ofList (firstUpper c :: rest)

def ident (s : String) (pub : Bool := true) := cap (sanitize (protect s)) pub

-- Built-in XML schema types are mapped without regard to the schema prefix.
def primitive (s : String) : Option String :=
  match s.toLower with
  | "string" | "token" => some "string"
  | "boolean" => some "bool"
  | "int" | "integer" => some "int32"
  | "nonnegativeinteger" | "unsignedint" => some "uint32"
  | "unsignedshort" => some "uint16"
  | "unsignedlong" => some "uint64"
  | "unsignedbyte" => some "byte"
  | "byte" => some "int8"
  | "long" => some "int64"
  | "short" => some "int16"
  | "float" => some "float32"
  | "decimal" | "double" => some "float64"
  | "date" => some "soap.XSDDate"
  | "datetime" => some "soap.XSDDateTime"
  | "time" => some "soap.XSDTime"
  | "hexbinary" | "base64binary" => some "[]byte"
  | "anyuri" => some "AnyURI"
  | "anytype" => some "AnyType"
  | "ncname" => some "NCName"
  | _ => none

def goType (typ : String) (field := false) (nillable := false) : String :=
  let t := unqual typ
  match primitive t with
  | some n => (if field && nillable then "*" else "") ++ n
  | none => (if field then "*" else "") ++ cap (sanitize t)

def doc (n : Node) (indent := "") : String :=
  let s := (n.kid "annotation" |>.kid "documentation").value.trimAscii.toString
  if s.isEmpty then "" else
    String.intercalate "\n" <| (s.splitOn "\n").map fun line =>
      let str := line.trimAscii.toString
      indent ++ "//" ++ if str.isEmpty then "" else " " ++ str

def effectivePkg (o : Options) := if o.pkg.trimAscii.isEmpty then "myservice" else o.pkg.trimAscii.toString

end Ws.Names
