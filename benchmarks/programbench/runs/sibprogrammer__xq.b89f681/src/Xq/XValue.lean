import Xq.Types
import Xq.Codec
import Xq.XNav
import Xq.XNum
import Xq.XCase
import Xq.CssPattern
import Xq.XRegex
import Std.Data.HashSet.Basic
namespace Xq.XValue

open Xq.Types Xq.XNav Xq.XNum

inductive Val where
  | nodes (ls : List Loc) | num (x : Float) | whole (i : Int) | str (s : String) | raw (bs : List UInt8) | flag (b : Bool)
  deriving Inhabited

structure Focus where
  here : Loc := loc 0
  pos : Nat := 1
  size : Nat := 1
  deriving Inhabited

def nodeError := "expression must evaluate to a node-set"

def asNodes : Val → Except String (List Loc)
  | .nodes ls => .ok ls
  | _ => .error nodeError

def enumerated : Val → List Loc
  | .nodes ls => ls
  | _ => []

def asStr (a : Index) : Val → String
  | .str s => s
  | .raw bs => Xq.Codec.utf8 bs
  | .nodes ls => ls.head?.map (value a) |>.getD ""
  | .num x => showNum x
  | .whole i => toString i
  | .flag b => toString b

def checkStr (a : Index) (x : Val) : Except String String :=
  match x with
  | .whole _ => .error "unexpected type: int"
  | _ => .ok (asStr a x)

def stringVal (bs : List UInt8) : Val :=
  match String.fromUTF8? bs.toByteArray with
  | some s => .str s
  | none => .raw bs

def trimBytes (bs : List UInt8) : List UInt8 :=
  let visible := (Xq.Codec.utf8 bs).toList
  let leading := (String.ofList (visible.takeWhile white)).utf8ByteSize
  let trailing := (String.ofList (visible.reverse.takeWhile white)).utf8ByteSize
  (bs.drop leading).take (bs.length - leading - trailing)

def asNum (a : Index) : Val → Float
  | .num x => x
  | .whole _ => nan
  | .flag _ => nan
  | v => readNum (asStr a v)

def asBool : Val → Bool
  | .nodes ls => !ls.isEmpty
  | .str s => !s.isEmpty
  | .raw bs => !bs.isEmpty
  | .whole _ => false
  | .num x => x != 0
  | .flag b => b

def isWhole : Val → Bool | .whole _ => true | _ => false
def isFlag : Val → Bool | .flag _ => true | _ => false
def isNum : Val → Bool | .num _ => true | _ => false

def unique (ls : List Loc) : List Loc := Id.run do
  let mut seen : Std.HashSet Loc := ∅
  let mut out := []
  for l in ls do
    if !seen.contains l then
      seen := seen.insert l
      out := l :: out
  return out.reverse

def docOrder (ls : List Loc) := ls.mergeSort (fun x y => compare x y != .gt)

def spaces := Xq.XNav.white

def trim (s : String) :=
  String.ofList (((s.toList.dropWhile spaces).reverse.dropWhile spaces).reverse)

def fields (s : String) : List String :=
  ((s.map fun c => if spaces c then ' ' else c).splitOn " ").filter (!·.isEmpty)

def scalarCmp (a : Index) (op : String) (x y : Val) : Bool := Id.run do
  if op == "=" || op == "!=" then
    let eq := if isFlag x || isFlag y then asBool x == asBool y
      else if isNum x || isNum y then asNum a x == asNum a y
      else asStr a x == asStr a y
    return if op == "=" then eq else !eq
  let n := asNum a x
  let m := asNum a y
  return match op with
    | "<" => n < m | ">" => n > m | "<=" => n ≤ m | _ => n ≥ m

def atoms (a : Index) : Val → List Val
  | .nodes ls => ls.map fun l => .str (value a l)
  | v => [v]

-- Existential pair comparisons, including != (which is NOT a negated set equality).
def cmp (a : Index) (op : String) (x y : Val) : Bool :=
  if (op == "=" || op == "!=") && (isFlag x || isFlag y) then scalarCmp a op x y else
  let ys := atoms a y
  (atoms a x).any fun v => ys.any (scalarCmp a op v)

def binary (a : Index) (op : String) (x y : Val) : Except String Val := do
  match op with
  | "|" => return .nodes (unique ((← asNodes x) ++ (← asNodes y)))
  | "=" | "!=" | "<" | "<=" | ">" | ">=" =>
    if isWhole x || isWhole y then throw "xpath unknown value type: int"
    return .flag (cmp a op x y)
  | "and" => return .flag (asBool x && asBool y)
  | "or" => return .flag (asBool x || asBool y)
  | "+" => return .num (asNum a x + asNum a y)
  | "-" => return .num (asNum a x - asNum a y)
  | "*" => return .num (asNum a x * asNum a y)
  | "div" => return .num (asNum a x / asNum a y)
  | "mod" => return .num (remainder (asNum a x) (asNum a y))
  | _ => throw nodeError

def fnBounds : String → Option (Nat × Option Nat)
  | "position" | "last" | "false" | "true" => some (0, some 0)
  | "local-name" | "name" | "namespace-uri" | "number" | "normalize-space"
  | "string" => some (0, some 1)
  | "not" | "boolean" | "ceiling" | "floor" | "sum" | "count"
  | "lower-case" | "reverse" => some (1, some 1)
  | "string-length" => some (1, none)
  | "round" => some (1, some 2)
  | "starts-with" | "ends-with" | "contains" | "substring-after" | "substring-before"
  | "string-join" | "matches" => some (2, some 2)
  | "substring" => some (2, some 3)
  | "translate" | "replace" => some (3, some 3)
  | "concat" => some (2, none)
  | _ => none

def checkFn (fn : String) (argc : Nat) : Except String Unit := do
  let some (lo, hi) := fnBounds fn | throw ("not yet support this function " ++ fn ++ "()")
  if argc < lo || hi.any (· < argc) then
    throw (match fn with
      | "matches" => "xpath: matches function must have two parameters"
      | "replace" => "xpath: replace function must have three parameters"
      | "count" => "xpath: count(node-sets) function must with have parameters node-sets"
      | "string-length" => "xpath: string-length function must have at least one parameter"
      | _ => "invalid argument count for " ++ fn ++ "()")

def beforeAfter (after : Bool) (s sep : String) :=
  if sep.isEmpty then "" else
  match s.splitOn sep with
  | h :: t@(_ :: _) => if after then String.intercalate sep t else h
  | _ => ""

def translated (c : Char) : List Char → List Char → Option Char
  | [], _ => some c
  | h :: t, rs => if c == h then rs.head? else translated c t (rs.drop 1)

def textArg (a : Index) : Val → Option String
  | .str s => some s
  | .raw bs => some (Xq.Codec.utf8 bs)
  | .nodes ls => ls.head?.map (value a)
  | _ => none

def textBytes (a : Index) : Val → List UInt8
  | .raw bs => bs
  | x => ((textArg a x).getD "").toUTF8.data.toList

def slice (bs : List UInt8) (first : Float) (len : Option Float) : Val :=
  let start := rnd first
  let endAt := len.map fun n => start + rnd n
  stringVal <| bs.zipIdx.filterMap fun (b, i) =>
    let p := natFloat (i+1)
    if p ≥ start && endAt.all (fun k => p < k) then some b else none

def sumVal (a : Index) : Val → Except String Float
  | .num n => .ok n
  | .str s =>
    let n := readNum s
    if n.isNaN && s.toLower != "nan" then .error "sum() function argument type must be a node-set or number" else .ok n
  | .nodes ls => .ok <| ls.foldl (fun acc l =>
      let s := value a l
      let x := readNum s
      if x.isNaN && s.toLower != "nan" then acc else acc + x) 0
  | _ => .ok 0

def stringTest (a : Index) (fn : String) (x y : Val) : Except String Val := do
  if let .nodes [] := x then return .flag false
  let msg := fn ++ "() function argument type must be string"
  let some s := textArg a x | throw msg
  match y with
  | .str _ | .raw _ => pure ()
  | _ => throw msg
  let pat := asStr a y
  return .flag (if fn == "starts-with" then s.startsWith pat else if fn == "ends-with" then s.endsWith pat else s.contains pat)

def matchPattern (p : String) : Except String (String → Bool) :=
  match Xq.CssPattern.compile p with
  | some f => .ok f
  | none => .error ("matches() got error. " ++ Xq.XRegex.diagnose p)

def testPattern (a : Index) (f : String → Bool) (input : Val) : Val :=
  match textArg a input with | some s => .flag (f s) | none => .str ""

def replacement (p : String) : Except String (String → String → String) :=
  match Xq.XRegex.compile p with
  | .ok re => .ok (Xq.XRegex.replaceAll re)
  | .error msg => .error ("replace() function second argument is not a valid regexp pattern, err: " ++ msg)

def applyReplacement (a : Index) (f : String → String → String) (input subst : Val) : Except String Val := do
  return .str (f (← checkStr a input) (← checkStr a subst))

-- concat consumes string arguments or the string value of a selected node;
-- a numeric/boolean return from a nested function contributes no characters.
def call (a : Index) (c : Focus) (fn : String) (args : List Val) : Except String Val := do
  let x := args.headD (.nodes [c.here])
  let y := args[1]?.getD (.str "")
  let z := args[2]?.getD (.str "")
  match fn with
  | "last" => return .num (natFloat c.size)
  | "position" => return .num (natFloat c.pos)
  | "count" => return .num (natFloat (enumerated x).length)
  | "reverse" => return .nodes (← asNodes x).reverse
  | "name" | "local-name" | "namespace-uri" =>
    let some l := (enumerated x).head? | return .str ""
    if fn == "namespace-uri" then return .str (namespaceURI a l)
    return .str (if fn == "name" then qname a l else localName (qname a l))
  | "boolean" =>
    if isWhole x then throw "unexpected type: int"
    return .flag (asBool x)
  | "not" => return .flag (match x with | .nodes ls => ls.isEmpty | .flag b => !b | _ => false)
  | "true" | "false" => return .flag (fn == "true")
  | "number" => return .num (asNum a x)
  | "sum" => return .num (← sumVal a x)
  | "ceiling" => return .num (asNum a x).ceil
  | "floor" => return .num (asNum a x).floor
  | "round" => return .whole (roundInt (asNum a x))
  | "string" => if let .raw _ := x then return x else return .str (← checkStr a x)
  | "string-length" => return .num (natFloat (textBytes a x).length)
  | "concat" => return stringVal (args.flatMap (textBytes a))
  | "string-join" =>
    let items := match x with | .nodes ls => ls.map (value a) | _ => [(textArg a x).getD ""]
    return .str (String.intercalate ((textArg a y).getD "") items)
  | "contains" | "starts-with" | "ends-with" => stringTest a fn x y
  | "substring-before" | "substring-after" =>
    return .str (beforeAfter (fn == "substring-after") ((textArg a x).getD "") ((textArg a y).getD ""))
  | "substring" =>
    let .num n := y | throw "substring() function first argument type must be number"
    let len : Option Float ← match (args[2]? : Option Val) with
      | some (Val.num v) => pure (some v)
      | none => pure none
      | _ => throw "substring() function second argument type must be number"
    return slice (textBytes a x) n len
  | "translate" =>
    let ls := (← checkStr a y).toList
    let rs := (← checkStr a z).toList
    return .str (.ofList ((← checkStr a x).toList.filterMap (fun ch => translated ch ls rs)))
  | "normalize-space" => return .str (String.intercalate " " (fields ((textArg a x).getD "")))
  | "lower-case" => return .str (Xq.XCase.lower (← checkStr a x))
  | "matches" =>
    let some p := textArg a y | return .str ""
    return testPattern a (← matchPattern p) x
  | "replace" =>
    let some p := textArg a y | return .str ""
    applyReplacement a (← replacement p) x z
  | _ => throw nodeError

end Xq.XValue
