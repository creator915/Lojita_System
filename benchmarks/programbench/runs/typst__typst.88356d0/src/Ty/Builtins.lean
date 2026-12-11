import Ty.Types
import Ty.Lex
import Ty.Serialize
import Ty.Collections
import Ty.Numeric
import Ty.Strings
import Ty.Formats
import Ty.Extras
namespace Ty.Builtins
open Ty.Types
open Ty.Lex
open Ty.Serialize
open Ty.Collections

def contextErr := "can only be used when context is known\n = hint: try wrapping this in a \x60context\x60 expression\n = hint: the \x60context\x60 expression should wrap everything that depends on this function"

def unknown (s : String) :=
  "unknown variable: " ++ s ++
  (if s.contains '-' then "\n = hint: if you meant to use subtraction, try adding spaces around the minus sign: \x60" ++ s.replace "-" " - " ++ "\x60" else "")

def types := "int float decimal bool str array dictionary bytes label type function length angle ratio relative fraction duration datetime version content symbol color gradient pattern tiling stroke alignment direction regex counter state selector arguments module location styles".splitOn " "
def elements := "metadata heading figure table text strong emph underline overline strike highlight smallcaps sub super raw link ref cite footnote par linebreak parbreak pagebreak colbreak h v space smartquote quote list enum terms grid stack columns place align box block pad repeat hide move scale rotate skew context rect circle polygon square ellipse path curve line image outline bibliography math.equation equation document page lorem".splitOn " "
def functions := "range repr panic assert upper lower rgb cmyk luma zip read json yaml csv toml xml cbor eval query locate here measure style layout numbering blind lorem plugin datetime.today symbol emoji".splitOn " "
def modules := ["calc","sys","math","sym","emoji","std","html","pdf"]

def symbolPairs : Pairs :=
  let greek := "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi omicron pi rho sigma tau upsilon phi chi psi omega".splitOn " "
  greek.zip ("αβγδεζηθικλμνξοπρστυφχψω".toList.map String.singleton) ++
  (greek.map String.capitalize).zip ("ΑΒΓΔΕΖΗΘΙΚΛΜΝΞΟΠΡΣΤΥΦΧΨΩ".toList.map String.singleton) ++
  [("infinity","∞"),("arrow","→"),("arrow.r","→"),("arrow.l","←"),("arrow.r.double","⇒"),
   ("arrow.r.long","⟶"),("times","×"),("div","÷"),("plus.minus","±"),("sum","∑"),("integral","∫"),("product","∏"),
   ("eq","="),("eq.not","≠"),("lt.eq","≤"),("gt.eq","≥"),("dot.op","⋅"),("dot","·"),("degree","°"),
   ("checkmark","✓"),("heart","♥"),("star","⋆"),("co","©"),("face","😀"),("rocket","🚀"),("fire","🔥"),("heart.red","❤")]

def func (s : String) : Val := .obj "function" ((s.splitOn ".").getLast?.getD s) [("name",.str s)]
def fnName (x : Val) := (x.get "name" (.str x.string)).string

def inputs (c : Config) : Val := .dict ((c.all "input").foldl (fun fs s =>
  let kv := s.splitOn "="
  insert fs (kv.headD "").trimAscii.toString (.str (String.intercalate "=" kv.tail).trimAscii.toString)) [])

def variableVal (ctx : Context) (s : String) : Result := do
  if s == "none" then return .nil
  if s == "auto" then return .obj "auto" "auto" []
  if s == "true" || s == "false" then return .bool (s == "true")
  if s == "sys.inputs" then return inputs ctx.cfg
  if s == "sys.version" then return ← Extras.version [.int 0,.int 14,.int 2]
  if s == "sys" || modules.contains s then return .obj "module" ("<module " ++ s ++ ">") [("name",.str s)]
  if types.contains s then return .obj "type" s []
  if functions.contains s || elements.contains s then return func s
  if ["left","right","center","top","bottom","horizon","start","end"].contains s then return .obj "alignment" s []
  if ["ltr","rtl","ttb","btt"].contains s then return .obj "direction" s []
  if s != "calc.nan" then
    if let some v := Numeric.constant s then
      if ["white","black","gray","silver"].contains ((s.dropPrefix "color.").toString) then
        return Numeric.color (Numeric.rgbOf v) "luma"
      return v
  let names := s.splitOn "."
  let base := names.headD ""
  let member := String.intercalate "." names.tail
  if names.length > 1 then
    if ["math","sym","emoji"].contains base then
      if let some z := symbolPairs.lookup member then return .obj "symbol" z [("name",.str s)]
    if base == "calc" && ("abs pow exp sqrt root sin cos tan asin acos atan atan2 sinh cosh tanh log ln min max even odd rem div-euclid rem-euclid quo floor ceil round trunc fract fact binom perm gcd lcm clamp".splitOn " ").contains member then return func s
    if types.contains base || functions.contains base || elements.contains base || ["html","pdf","math"].contains base then return func s
    throw ("module \x60" ++ base ++ "\x60 does not contain \x60" ++ member ++ "\x60")
  throw (unknown s)

def fieldVal (ctx : Context) (v : Val) (s : String) : Result := do
  if v.kind == "module" || v.kind == "function" || v.kind == "symbol" then
    return ← variableVal ctx (fnName v ++ "." ++ s)
  if v.kind == "type" then return ← variableVal ctx (v.string ++ "." ++ s)
  if let some x := v.fields.lookup s then return x
  if v.kind == "dictionary" then throw (absent s)
  if v.kind == "content" then throw (v.string ++ " does not have field " ++ quote s)
  throw ("type " ++ kindName v ++ " does not contain field \x60" ++ s ++ "\x60")

def baseDigits (i : Int) (base : Nat) : String := Id.run do
  let mut n := i.natAbs
  let mut cs := []
  for _ in [:128] do
    cs := ("0123456789abcdefghijklmnopqrstuvwxyz".toList[n%base]?.getD '0') :: cs
    n := n / base
    if n == 0 then break
  return (if i < 0 then "-" else "") ++ String.ofList cs

def toStr (x : Val) (base : Nat) : Result := do
  match x with
  | .int i =>
    if base < 2 || base > 36 then throw "base must be between 2 and 36"
    return .str (baseDigits i base)
  | .float f =>
    let s := Numeric.floatStr f
    return .str (if s.endsWith ".0" then (s.dropEnd 2).toString else s)
  | .obj "version" _ _ | .obj "decimal" _ _ => return x.get "display"
  | .obj "label" s _ => return .str (Lex.inner s)
  | .obj "type" s _ => return .str (human (if s.startsWith "type(" then Lex.inner (s.drop 4).toString else s))
  | .str _ => return x
  | _ => throw ("expected integer, float, decimal, version, bytes, label, type, or string, found " ++ kindName x)

def matchesSel (v sel : Val) : Bool :=
  let name := (sel.get "_name" (.str sel.string)).string
  if sel.kind == "label" then (v.get "label").string == name
  else v.string == name && (sel.get "_where").fields.all (fun (k,x) => same (v.get k) x)

def query (ctx : Context) (sel : Val) : Result := do
  let name := (sel.get "_name" (.str sel.string)).string
  if ["text","page","document","block","box","line","rect","circle","ellipse","square"].contains name then throw (name ++ " is not locatable")
  if ["str","regex"].contains sel.kind then throw "text is not locatable"
  if !["function","selector","label","location"].contains sel.kind then
    throw ("expected label, function, location, or selector, found " ++ kindName sel)
  return .arr (ctx.doc.filter (matchesSel · sel))

def location (ctx : Context) (v : Val) :=
  let prior := ctx.doc.takeWhile (fun el => !(v.string == el.string && same v el))
  let page := (prior.filter (·.string == "pagebreak")).length+1
  Val.obj "location" "location(..)" [("page",.int page), ("target",v)]

def counterAt (ctx : Context) (v : Val) (stop : Option Val) : Val := Id.run do
  let key := (v.get "key").string
  let mut numbers := [if key == "page" then 1 else 0]
  for el in ctx.doc do
    if key == "page" && el.string == "pagebreak" then numbers := [numbers.headD 1 + 1]
    if key == "heading" && el.string == key && (el.get "numbering").kind != "none" then
      let level := min 32 (asInt (el.get "level")).toNat
      let prior := (numbers ++ List.replicate level 0).take (level-1)
      numbers := prior ++ [(numbers[level-1]?.getD 0)+1]
    if key == "figure" && el.string == key then numbers := [numbers.headD 0 + 1]
    if let some last := stop then
      if same el last then break
  return .arr (numbers.map Val.int)

def method (ctx : Context) (v : Val) (name : String) (args : List Val) (named : Fields) (call : Apply) : Result := do
  let a := atArg args
  if name == "where" && v.kind == "function" then
    return .obj "selector" (v.string ++ ".where" ++ showVal (.dict named)) [("_name", .str v.string),("_where",.dict named)]
  if name == "with" && v.kind == "function" then
    return .obj "function" v.string (v.fields ++ [("named",.dict named),("args",.arr args)])
  match v with
  | .str s => return ← Strings.method s name args named call
  | .dict fs => return ← dictMethod fs name args named call
  | .arr xs => return ← arrayMethod xs name args named call
  | .obj "bytes" _ _ =>
    let r ← arrayMethod (v.get "data").list name args named call
    if name == "slice" then return Formats.bytes (← Formats.asBytes r)
    return r
  | .obj "content" el fs =>
    match name with
    | "fields" => return .dict fs.tail
    | "func" => return v.get "func"
    | "has" => return .bool (fs.lookup a.string).isSome
    | "at" =>
      if let some r := fs.lookup a.string <|> named.lookup "default" then return r
      throw (el ++ " does not have field " ++ quote a.string ++ noDef)
    | "location" => return location ctx v
    | _ => throw ("element " ++ el ++ " has no method \x60" ++ name ++ "\x60")
  | .obj "location" _ _ =>
    if name == "page" then return v.get "page"
    if name == "page-numbering" then return .nil
    return .dict [("page", v.get "page"),("x", .obj "length" "70.87pt" []), ("y", .obj "length" "70.87pt" [])]
  | .obj "counter" _ _ | .obj "state" _ _ =>
    if name == "get" || name == "display" then throw contextErr
    if v.kind == "state" then return v.get "init"
    if name == "at" then
      let stop := if a.kind == "location" then some (a.get "target") else ctx.doc.find? (matchesSel · a)
      return counterAt ctx v stop
    return counterAt ctx v none
  | _ =>
    if v.kind == "color" && name == "components" && (v.get "space").string == "rgb" then
      let c := Numeric.rgbOf v
      return .arr (([c.r,c.g,c.b] ++ (if truth (opt named "alpha" (.bool true)) then [c.a] else [])).map Numeric.ratio)
    if let some r := Numeric.method v name args named then return ← r
    if let some r := Extras.method v name args named then return ← r
    throw (noMethod v name)

def isStatic (v : Val) (methodName : String) : Bool :=
  ["module","type","function"].contains v.kind && !["where","with"].contains methodName

def builtin (ctx : Context) (name : String) (args : List Val) (named : Fields) (call : Apply) : Result := do
  let a := atArg args
  let b := atArg args 1
  if ["read","csv","json","toml","yaml","xml","cbor"].contains name && a.kind == "str" && ctx.cfg.cmd == "eval" then
    throw "cannot access file system from here"
  if name == "math.sqrt" && a.kind != "content" then throw ("expected content, found " ++ kindName a)
  if name == "calc.sqrt" && !Numeric.scalar a then throw ("expected integer or float, found " ++ kindName a)
  if name == "calc.sqrt" && a.num < 0 then throw "cannot take square root of negative number"
  if let some r := Numeric.builtin name args named then return ← r
  if let some r := Extras.builtin ctx name args named then return ← r
  if let some r := Formats.builtin ctx name args named json yaml then return ← r
  if let some r := Strings.builtin name args named then return ← r
  match name with
  | "range" => rangeVals args named
  | "type" => return .obj "type" (if ["none","auto"].contains a.kind then "type(" ++ a.kind ++ ")" else a.kind) []
  | "repr" => return .str (showVal a)
  | "str" => toStr a (asInt (opt named "base" (.int 10))).toNat
  | "int" =>
    match a with
    | .str s =>
      let base := (asInt (opt named "base" (.int 10))).toNat
      let some n := Numeric.radix ((s.dropPrefix "+").dropPrefix "-").toString base | throw "string contains invalid digits"
      return .int (if s.startsWith "-" then -(n:Int) else n)
    | .bool t => return .int (if t then 1 else 0)
    | .int _ | .float _ => return .int (asInt a)
    | _ => throw ("expected integer, boolean, float, decimal, or string, found " ++ kindName a)
  | "float" =>
    if let .str s := a then
      let some f := Numeric.literal s | throw ("invalid float: " ++ s)
      return .float f.num
    if a.kind == "ratio" then return .float (Numeric.qty a).z
    if let .bool t := a then return .float (if t then 1 else 0)
    if !Numeric.scalar a then throw ("expected float, boolean, integer, decimal, ratio, or string, found " ++ kindName a)
    return .float a.num
  | "label" => return .obj "label" ("<" ++ a.string ++ ">") []
  | "selector" => return .obj "selector" ("selector(" ++ showVal a ++ ")") [("_name",.str a.string)]
  | "query" => query ctx a
  | "locate" =>
    let r ← query ctx a
    let [v] := r.list | throw ("label \x60" ++ a.string ++ "\x60 does not exist in the document")
    return location ctx v
  | "counter" => return .obj "counter" ("counter(" ++ showVal a ++ ")") [("key",a)]
  | "state" => return .obj "state" ("state(" ++ showVal a ++ ", " ++ showVal b ++ ")") [("key",a),("init",b)]
  | "here" | "measure" | "style" => throw contextErr
  | "panic" => throw (if args.isEmpty then "panicked" else "panicked with: " ++ String.intercalate ", " (args.map showVal))
  | "assert" | "assert.eq" | "assert.ne" =>
    let pass := if name == "assert" then truth a else same a b == (name == "assert.eq")
    if pass then return .nil
    if let some m := named.lookup "message" then throw ("assertion failed: " ++ m.string)
    if name == "assert" then throw "assertion failed"
    throw ("equality assertion failed: value " ++ showVal a ++ " was not equal to " ++ showVal b)
  | "array" =>
    if a.kind == "bytes" then return a.get "data"
    if a.kind == "dictionary" then return .arr (entries a.fields)
    return .arr a.list
  | "dictionary" => asDict a.list
  | "array.zip" | "zip" => arrayMethod a.list "zip" args.tail named call
  | "text" =>
    let child := args.getLast?.getD .nil
    let body := if child.kind == "content" then child else txt child.string
    if named.isEmpty && args.length == 1 then return body
    return content "styled" [("child",body),("styles",.obj "styles" "styles(..)" [])]
  | "metadata" => return content "metadata" [("value",a)]
  | "link" => return content "link" ([("dest",a)] ++ (if args.length > 1 then [("body",b)] else []))
  | "raw" => return content "raw" (("text",a)::named)
  | _ =>
    if elements.contains name then
      return content name (named ++ (if args.isEmpty then [] else [("body",args.getLast?.getD .nil)]))
    if name.startsWith "array." then return ← arrayMethod a.list (name.drop 6).toString args.tail named call
    throw (unknown name)

end Ty.Builtins
