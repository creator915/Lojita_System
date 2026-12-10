import Tmd.Types
import Tmd.Syntax
import Tmd.Numbers
namespace Tmd.Query
open Tmd.Types Tmd.Syntax

abbrev Runner := QDoc → V → String → Except String (List V)
abbrev Builtin := QDoc → V → String → List V → Except String (List V)
abbrev Dec := Int × Nat

def decimal (s : String) : Dec := Id.run do
  let neg := s.startsWith "-"
  let s := if neg then (s.drop 1).toString else s
  let parts := s.toLower.splitOn "e"
  let power := ((parts[1]?.getD "0").toInt?).getD 0
  let ms := (parts.head?.getD "").splitOn "."
  let whole := ms.head?.getD ""
  let frac := ms[1]?.getD ""
  let digits := if ms.length <= 2 then ((whole ++ frac).toNat?).getD 0 else 0
  let ex := max (-512 : Int) (min 512 (power - Int.ofNat frac.length))
  let num := Int.ofNat (digits * 10 ^ ex.toNat)
  return (if neg then -num else num, 10 ^ (-ex).toNat)

def numLiteral (p : String × String) : V :=
  let (plain,json) := p
  V.atom (.num json) plain plain plain plain 0 0

def numArg (v : V) : String :=
  let s := v.toJson.asStr
  if s == "null" then v.plain else s

def asNumber? (v : V) : Option Dec := match v with
  | .atom (.num s) .. => some (decimal s)
  | _ => none

def truth : V → Bool
  | .atom .null .. => false
  | .atom (.bool b) .. => b
  | .atom (.str s) .. => !s.isEmpty
  | .atom (.num s) .. => (decimal s).1 != 0
  | .array xs => !xs.isEmpty
  | .object xs => !xs.isEmpty
  | _ => true

def binary (op : String) (a b : V) : Except String V := do
  let lhs := asNumber? a
  let rhs := asNumber? b
  if op == "//" then return if truth a then a else b
  if op == "and" then return .bool (truth a && truth b)
  if op == "or" then return .bool (truth a || truth b)
  if op == "==" || op == "!=" then
    let eq := a.text == b.text
    return .bool (if op == "==" then eq else !eq)
  if [">","<",">=","<="].contains op then
    let order := match lhs,rhs with
      | some (p,q),some (r,s) => some (compare (p*Int.ofNat s) (r*Int.ofNat q))
      | _,_ => if a.kind == "string" && b.kind == "string" then some (compare a.text b.text) else none
    return .bool <| order.any fun c => match op with
      | ">" => c.isGT | "<" => c.isLT | ">=" => !c.isLT | _ => !c.isGT
  if lhs.isSome && rhs.isSome && ["+","-","/","*","%"].contains op then
    return numLiteral (← Numbers.arithmetic op (numArg a) (numArg b))
  if op == "negate" then
    if rhs.isSome then return numLiteral (← Numbers.arithmetic "*" "-1" (numArg b)) else return V.null
  if op == "+" then
    if let (.array xs,.array ys) := (a,b) then return .array (xs++ys)
    return .str (a.text ++ b.text)
  if op == "*" then
    let (s,k) := if a.kind == "string" then (a,rhs) else (b,lhs)
    if s.kind == "string" then
      if let some (p,q) := k then return .str (String.join (List.replicate (p.toNat/q) s.text))
  return V.null

def singletonOrArray (vs : List V) : V := match vs with | [v] => v | xs => .array xs

def argRepr (v : V) : String :=
  if v.kind == "number" then v.plain else if v.kind == "string" then esc v.text else v.toJson.render

def eval (sel : Runner) (fn : Builtin) (doc : QDoc) : Nat → Expr → V → Except String (List V)
  | 0, _, _ => .error "error: Expression nested too deeply\n\n"
  | n+1, e, v => do
    let sub := eval sel fn doc n
    match e with
    | .ident => return [v]
    | .sel q => sel doc v q
    | .number s => return [numLiteral (Numbers.format s)]
    | .literal a => return [a]
    | .neg e => return [.bool (!(truth ((← sub e v).head?.getD V.null)))]
    | .cond c y no => if truth ((← sub c v).head?.getD V.null) then sub y v else sub no v
    | .arr none => return [.array []]
    | .arr (some e) => return [.array (← sub e v)]
    | .obj fields =>
      let mut xs := []
      for (k,e) in fields do
        let a := singletonOrArray (← sub e v)
        if (xs : List (String × V)).any (·.1 == k) then xs := xs.map (fun p => if p.1 == k then (k,a) else p)
        else xs := xs ++ [(k,a)]
      return [.object xs]
    | .bin "|" l r =>
      let vs ← sub l v
      return (← vs.mapM (fun a => sub r a)).flatten
    | .bin "," l r => return (← sub l v) ++ (← sub r v)
    | .bin "." _ r =>
      if let .sel s := r then
        let k := (s.drop 1).toString
        if ["h","heading","h1","h2","h3","h4","h5","h6","code","link","table","img","list"].contains k then
          throw ("error: Property '"++k++"' not found on "++v.kind++"\n\n")
      sub r v
    | .bin "traverse" _ _ => return []
    | .bin op l r =>
      let a := (← sub l v).head?.getD V.null
      let b := (← sub r v).head?.getD V.null
      return [← binary op a b]
    | .fn name _ args =>
      if !args.isEmpty then
        if let .error err := fn doc v name [] then
          if err.startsWith "error: Unknown function" then throw err
      let values ← args.mapM (fun e => sub e v)
      fn doc v name (values.map fun vs => vs.head?.getD V.null)

def lineList (xs : List String) : String :=
  if xs.isEmpty then "" else String.intercalate "\n" xs ++ "\n"

def treeVal (n : Nat) (v : V) (indent : String) (last : Bool) : String := match n with
  | 0 => ""
  | n+1 =>
    let sub := indent ++ (if last then "   " else "│  ")
    let edge := indent ++ (if last then "└──" else "├──")
    match v with
    | .array xs => edge ++ "[\n" ++ String.join (xs.zipIdx.map fun (x,i) => treeVal n x sub (i+1 == xs.length)) ++ sub ++ "]\n"
    | .object xs => edge ++ "{\n" ++ String.join (xs.zipIdx.map fun ((k,x),i) =>
      sub ++ k ++ ": " ++ (if x.kind == "array" || x.kind == "object" then
        "\n" ++ treeVal n x (sub ++ "  ") (i+1 == xs.length) else x.text ++ "\n")) ++ sub ++ "}\n"
    | _ => edge ++ (if v.kind == "heading" then v.plain else v.text) ++ "\n"

def stdoutFor (fmt : String) (vs : List V) : String :=
  if vs.isEmpty then "" else
  match fmt with
  | "json" => (singletonOrArray vs).toJson.render ++ "\n"
  | "jsonpretty" | "json-pretty" => (singletonOrArray vs).toJson.render true ++ "\n"
  | "jsonl" | "ndjson" | "jsonlines" => lineList (vs.map (fun v => v.toJson.render))
  | "md" | "markdown" => String.intercalate "\n\n" (vs.map V.md) ++ "\n"
  | "tree" => String.join (vs.zipIdx.map fun (v,i) => treeVal 512 v "" (i+1 == vs.length)) ++ "\n"
  | _ => lineList (vs.map V.plain)

def run (sel : Runner) (fn : Builtin) (doc : QDoc) (src fmt : String) : Out := Id.run do
  if !(["plain","text","json","jsonpretty","json-pretty","jsonl","ndjson","jsonlines","md","markdown","tree"].contains fmt.toLower) then
    return {stderr := "Error: Unknown output format: "++fmt++"\n",code := 1}
  match (Syntax.parse src).bind (fun e => eval sel fn doc (src.length+5) e doc.root) with
  | .error err => return {stderr := err,code := 1}
  | .ok vs => return {stdout := stdoutFor fmt.toLower vs}

end Tmd.Query



