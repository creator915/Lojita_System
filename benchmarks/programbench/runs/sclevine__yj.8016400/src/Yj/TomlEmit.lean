import Yj.Types
import Yj.BytesText
import Yj.TomlText
namespace Yj.TomlEmit

open Yj.Types Yj.TomlText

def missing : Val → Bool | .null | .absent => true | _ => false

def isObject : Val → Bool | .obj _ => true | _ => false

def tableArray (vs : List Val) : Bool :=
  vs.any isObject && vs.all (fun x => missing x || isObject x)

def nested : Val → Bool
  | .obj _ => true
  | .arr vs => tableArray vs
  | _ => false

-- An empty struct tag makes the encoder use the generated exported field name.
def fieldNameAux : Nat → Nat → List Char → String
  | 0, _, r => String.ofList r
  | f+1, n, r =>
    let r := Char.ofNat (65 + n % 26) :: r
    if n < 26 then String.ofList r else fieldNameAux f (n/26) r

def taggedFields (fs : List (String × Val)) : List (Nat × String × Val × Bool) :=
  fs.zipIdx.filterMap fun ((k, v), i) =>
    let tag := k.splitOn ","
    let name := tag.headD ""
    let attrs := tag.drop 1
    let empty := match v with
      | .bool b => !b
      | .str s => s.isEmpty
      | .arr xs => xs.all missing
      | _ => false
    let zero := match v with
      | .int s => s == "0"
      | .float s => !special s && (decimalParts s).2.1 == "0"
      | _ => false
    let skipField := missing v || (empty && attrs.contains "omitempty") || (zero && attrs.contains "omitzero")
    if k == "-" then none else some (i, if name.isEmpty then fieldNameAux (i+1) i [] else name, v, skipField)

def prepareFields (fs : List (String × Val)) : List (String × Val) :=
  (taggedFields fs).filterMap fun (_,k,v,skipField) => if skipField then none else some (k,v)

def inlineVal : Nat → Val → String
  | 0, _ => ""
  | n+1, v => match v with
    | .absent | .null => ""
    | .bool b => if b then "true" else "false"
    | .int s => s
    | .float s => renderFloat s 't'
    | .binary bs => quote (Yj.BytesText.lossy bs)
    | .str s => quote s
    | .time s => s
    | .arr xs =>
      "[" ++ String.intercalate ", " (xs.filterMap fun x =>
        if missing x then none else some (inlineVal n x)) ++ "]"
    | .obj fs =>
      let (sub,direct) := (taggedFields fs).partition (fun (_,_,x,_) => nested x)
      let group := fun (fields : List (Nat × String × Val × Bool)) =>
        let last := fields.length - 1
        String.join (fields.filterMap fun (i,k,x,skipField) =>
          if skipField then none else some (keyName k ++ " = " ++ inlineVal n x ++ (if i == last then "" else ", ")))
      "{" ++ group direct ++ group sub ++ "}"

def indent (opts : Opts) (d : Nat) : String := if opts.i then spaces (2*d) else ""

-- Accumulate complete lines in reverse order. Blank separators belong to
-- top-level sections and to elements of arrays of tables, not to key/values.
def header (opts : Opts) (array : Bool) (path : List String) (acc : List String) : List String :=
  let top := path.length == 1
  let acc := if (top || array) && !acc.isEmpty then "" :: acc else acc
  let name := pathName path
  (indent opts (path.length - 1) ++
    (if array then "[[" ++ name ++ "]]" else "[" ++ name ++ "]")) :: acc

def tableBody (opts : Opts) : Nat → List String → List (String × Val) → List String → List String
  | 0, _, _, acc => acc
  | n+1, path, fields, acc =>
    let fs := prepareFields fields
    let pre := indent opts path.length
    let acc := fs.foldl (fun ls (k, v) =>
      if nested v then ls else (pre ++ keyName k ++ " = " ++ inlineVal (n+1) v) :: ls) acc
    fs.foldl (fun ls (k, v) =>
      let p := path ++ [k]
      match v with
      | .obj child => tableBody opts n p child (header opts false p ls)
      | .arr vs =>
        if tableArray vs then vs.foldl (fun out x =>
          match x with
          | .obj child => tableBody opts n p child (header opts true p out)
          | _ => out) ls
        else ls
      | _ => ls) acc

mutual
  def valDepth : Val → Nat
    | .arr xs => 1 + arrayDepth xs
    | .obj fs => 1 + fieldsDepth fs
    | _ => 1

  def arrayDepth : List Val → Nat
    | [] => 0
    | v :: vs => max (valDepth v) (arrayDepth vs)

  def fieldsDepth : List (String × Val) → Nat
    | [] => 0
    | (_, v) :: fs => max (valDepth v) (fieldsDepth fs)
end

def encode (opts : Opts) (v : Val) : Except String String :=
  match v with
  | .absent | .null => .error "panic: reflect: call of reflect.Value.Type on zero Value"
  | .obj fs =>
    let ls := tableBody opts (valDepth v + 1) [] fs []
    .ok (if ls.isEmpty then "" else String.intercalate "\n" ls.reverse ++ "\n")
  | .arr xs => if tableArray xs then .error "Error writing TOML: toml: top-level values must be Go maps or structs"
               else .ok (inlineVal (valDepth v + 1) v)
  | _ => .ok (inlineVal (valDepth v + 1) v)

end Yj.TomlEmit
