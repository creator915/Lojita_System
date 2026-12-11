import Q.Core
import Q.Numbers
namespace Q.Value
open Q.Core
def showNum := Q.Numbers.showNum
def parseNum := Q.Numbers.parseNum
def truncInt := Q.Numbers.truncInt
def nan : Float := 0/0
def inf : Float := 1/0

def quote (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    let part := match c with
      | '"' => "\\\"" | '\\' => "\\\\" | '\n' => "\\n" | '\r' => "\\r"
      | '\t' => "\\t" | '\x08' => "\\b" | '\x0c' => "\\f"
      | _ => if c.toNat < 32 then "\\u00" ++ (if c.toNat < 16 then "0" else "") ++ Q.Numbers.radix c.toNat 16
             else String.singleton c
    out := out ++ part
  return out.push '"'

def truth : Val → Bool
  | .undef | .null => false
  | .bool b => b
  | .num x => x != 0 && !x.isNaN
  | .str s => s != ""
  | .big i => i != 0
  | _ => true

def equal : Val → Val → Bool
  | .num x, .num y => x == y
  | .bool x, .bool y => x == y
  | .str x, .str y | .sym x, .sym y | .native x, .native y => x == y
  | .undef, .undef | .null, .null => true
  | .big x, .big y => x == y
  | .ref x, .ref y => x == y
  | _,_ => false

def kindOf : Val → M String
  | .num _ => pure "Number" | .big _ => pure "BigInt" | .str _ => pure "String"
  | .native _ => pure "Function" | .bool _ => pure "Boolean" | .sym _ => pure "Symbol"
  | .null => pure "Null" | .undef => pure "Undefined"
  | .ref i => do return (← obj (.ref i)).kind

def callable (v : Val) : M Bool := do return (← kindOf v) == "Function"

def typeOf (v : Val) : M String := do
  match v with
  | .ref _ | .null => return if ← callable v then "function" else "object"
  | _ => return (← kindOf v).toLower

def rawStr : Val → String | .str s => s | _ => ""
def fname (v : Val) : M String := do
  if let .native s := v then return (s.splitOn ".").getLast?.getD ""
  return rawStr (property (← obj v) "name")
def hole (v : Val) := equal v (.native "#hole")
def symDesc (s : String) := (s.splitOn "\x01").headD ""
def toJS : Nat → Val → M String
  | 0, _ => pure ""
  | n+1, v => do
    match v with
    | .undef => return "undefined"
    | .null => return "null"
    | .bool b => return toString b
    | .num f => return showNum f
    | .big i => return toString i
    | .str s => return s
    | .sym s => return "Symbol(" ++ symDesc s ++ ")"
    | .native _ => return "function " ++ (← fname v) ++ "() {\n    [native code]\n}"
    | .ref _ =>
      let o ← obj v
      let k := o.kind
      if k == "Array" then
        let mut xs := #[]
        for a in o.elems do
          let s ← if a.nil || hole a then pure "" else toJS n a
          xs := xs.push s
        return String.intercalate "," xs.toList
      if k == "RegExp" then return "/" ++ rawStr (property o "source") ++ "/" ++ rawStr (property o "flags")
      if k == "Function" then return rawStr (property o "@source")
      if k == "Error" then
        let msg := rawStr (property o "message")
        return rawStr (property o "name") ++ (if msg == "" then "" else ": " ++ msg)
      if ["String","Number","Boolean","BigInt","Symbol"].contains k then return ← toJS n o.data
      if k == "Date" then return rawStr (property o "@date")
      return "[object " ++ (if k == "global" then "Object" else k) ++ "]"

def str := toJS 16
def num (v : Val) : M Float := do
  match v with
  | .undef => return nan
  | .null => return 0
  | .bool b => return if b then 1 else 0
  | .num f => return f
  | .big i => return Float.ofInt i
  | .sym _ => typeErr "cannot convert symbol to number"
  | _ =>
    if v.isRef then
      if let .num f := (← obj v).data then return f
    return parseNum (← str v)

def int (v : Val) : M Int := do return truncInt (← num v)
def nat (v : Val) : M Nat := do return (← int v).toNat
def idx (k : String) : Option Nat := do
  let n ← k.toNat?
  guard (toString n == k && n < 4294967295)
  return n

def items (v : Val) : M (List Val) := do
  if let .str s := v then return s.toList.map (Val.str ∘ String.singleton)
  let o ← obj v
  if o.kind == "Map" then
    let mut a := #[]
    for i in [:o.elems.size/2] do
      a := a.push (← arrayV [o.elems[2*i]?.getD .undef,o.elems[2*i+1]?.getD .undef])
    return a.toList
  if o.kind == "Object" && !(property o "length").isU then
    let len ← nat (property o "length")
    return (List.range (min 100000 len)).map fun i => property o (toString i)
  return o.elems.toList.map fun x => if hole x then .undef else x

def utfLen (s : String) := s.toList.foldl (fun n c => n + if c.toNat > 65535 then 2 else 1) 0
def keys (v : Val) : M (List String) := do
  if let .str s := v then return (List.range (utfLen s)).map toString
  let o ← obj v
  let props := (o.props.map Prod.fst).filter fun k => !k.startsWith "@" && !o.hidden.contains k
  if o.kind == "Array" then
    let mut a := #[]
    for i in [:o.elems.size] do
      unless hole (o.elems[i]?.getD .undef) do a := a.push (toString i)
    return a.toList ++ props
  if o.kind == "Module" then return props.mergeSort (fun a b => decide (a ≤ b))
  if o.kind.endsWith "Array" then return (List.range (← nat (arg o.extra 1))).map toString ++ props
  let (ns,ks) := props.partition fun k => (idx k).isSome
  return ns.mergeSort (fun a b => decide (a.toNat?.getD 0 ≤ b.toNat?.getD 0)) ++ ks

def field (v : Val) (k : String) : M Val := do
  if let .str s := v then
    if k == "length" then return natV (utfLen s)
    if let some i := idx k then return (s.toList[i]?.map (Val.str ∘ String.singleton)).getD .undef
  let mut a := v
  for _ in [:40] do
    if !a.isRef then break
    let o ← obj a
    if k == "__proto__" && !o.proto.isU then return o.proto
    if o.kind == "Array" then
      if k == "length" then return natV o.elems.size
      if let some i := idx k then
        let x := o.elems[i]?.getD .undef
        return if hole x then .undef else x
    if k == "size" && o.kind == "Set" then return natV o.elems.size
    if k == "size" && o.kind == "Map" then return natV (o.elems.size/2)
    if let some x := o.props.lookup k then return x
    a := o.proto
  return .undef

def setField (v : Val) (k : String) (x : Val) : M Unit := do
  if !v.isRef then return
  if k == "__proto__" then changeObj v fun o => {o with proto := x}; return
  if (← obj v).kind == "Array" then
    if k == "length" then
      let n ← nat x
      if n > 2000000 then rangeErr "invalid array length"
      changeObj v fun o => {o with elems := o.elems.extract 0 n ++ Array.replicate (n-o.elems.size) (.native "#hole")}
      return
    if let some i := idx k then
      if i < 2000000 then
        changeObj v fun o =>
          let es := o.elems ++ Array.replicate (i+1-o.elems.size) (.native "#hole")
          {o with elems := es.setIfInBounds i x}
        return
  put v k x

def stackStr (frames : List Frame) (strip := false) : String := String.join <| frames.map fun f =>
  let pos := f.file ++ ":" ++ toString f.loc.line ++ ":" ++ toString f.loc.col
  let name := if f.name == "" then "<anonymous>" else f.name
  "    at " ++ name ++ (if strip then "" else " (" ++ pos ++ ")") ++ "\n"

def keyText (k : String) : String :=
  if !k.isEmpty && k.toList.all (fun c => c.isAlphanum || c == '$' || c == '_') then k else quote k

def render : Nat → List Nat → Bool → Val → M String
  | 0,_,_,_ => pure "..."
  | n+1,path,q,v => do
    match v with
    | .num x => if x == 0 && x.toBits != 0 then return "-0" else return showNum x
    | .big i => return toString i ++ "n"
    | .str s => return if q then quote s else s
    | _ => pure ()
    if ← callable v then
      let name ← fname v
      return "[Function " ++ (if name == "" then "(anonymous)" else name) ++ "]"
    if !v.isRef then return ← str v
    let o ← obj v
    let kind := o.kind
    if path.contains v.id then return "[circular " ++ toString (path.idxOf v.id) ++ "]"
    if kind == "Error" then
      let st := rawStr (property o "stack")
      return (← str v) ++ (if st.isEmpty then "" else "\n" ++ (st.dropEnd 1).toString)
    if kind == "RegExp" then return ← str v
    if kind == "Date" then return rawStr (property o "@iso")
    if path.length >= 2 then return "[" ++ kind ++ "]"
    let sub := render n (path ++ [v.id]) true
    let mut parts := #[]
    let mut pre := ""
    let arr := kind == "Array" || kind.endsWith "Array"
    if kind == "Map" || kind == "Set" || arr then
      let m := if kind == "Map" then o.elems.size/2 else o.elems.size
      if kind != "Array" then pre := kind ++ "(" ++ toString m ++ ") "
      let sparse := o.elems.any hole
      for i in [:min 100 m] do
        if kind == "Map" then
          parts := parts.push ((← sub (o.elems[2*i]?.getD .undef)) ++ " => " ++ (← sub (o.elems[2*i+1]?.getD .undef)))
        else
          let x := o.elems[i]?.getD .undef
          if !hole x then parts := parts.push ((if sparse then toString i ++ ": " else "") ++ (← sub x))
      if m > 100 then parts := parts.push "..."
    else
      if kind != "Object" && kind != "global" then pre := kind ++ " "
      for k in ← keys v do
        let val ← if !(property o ("@get:" ++ k)).isU then pure "[Getter]" else sub (property o k)
        parts := parts.push (keyText k ++ ": " ++ val)
    return pre ++ (if arr then "[ " else "{ ") ++ String.intercalate ", " parts.toList ++ if arr then " ]" else " }"

def inspect (v : Val) (quoted := false) := render 5 [] quoted v

end Q.Value
