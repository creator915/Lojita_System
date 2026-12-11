import Q.Core
import Q.Value
import Q.Typed
namespace Q.Objects
open Q.Core Q.Value

def statics (kind : String) : List String :=
  match kind with
  | "Object" => ["create","getPrototypeOf","setPrototypeOf","defineProperty","defineProperties",
    "getOwnPropertyNames","getOwnPropertySymbols","keys","values","entries","fromEntries",
    "isExtensible","preventExtensions","freeze","isFrozen","seal","isSealed","assign",
    "getOwnPropertyDescriptor","getOwnPropertyDescriptors","is","hasOwn","groupBy"]
  | "Reflect" => ["apply","construct","defineProperty","deleteProperty","get",
    "getOwnPropertyDescriptor","getPrototypeOf","has","isExtensible","ownKeys",
    "preventExtensions","set","setPrototypeOf"]
  | _ => []

def methods : List String := ["toString","toLocaleString","valueOf","hasOwnProperty",
  "isPrototypeOf","propertyIsEnumerable","__defineGetter__","__defineSetter__",
  "__lookupGetter__","__lookupSetter__"]

private def key : Val → M String
  | .sym s => pure ("@sym:" ++ s)
  | v => str v

private def symbol (k : String) := k.startsWith "@sym:"
private def nameV (k : String) : Val :=
  if symbol k then .sym (k.drop 5).toString else .str k

private def same (v w : Val) : Bool :=
  match v,w with
  | .num a,.num b => (a.isNaN && b.isNaN) || (a == b && (a != 0 || 1/a == 1/b))
  | _,_ => equal v w

private def objectLike : Val → Bool
  | .native _ | .ref _ => true
  | _ => false

private def tag (v : Val) : M String := do
  match v with
  | .undef => return "Undefined"
  | .null => return "Null"
  | .num _ => return "Number"
  | .str _ => return "String"
  | .bool _ => return "Boolean"
  | .big _ => return "BigInt"
  | .sym _ => return "Symbol"
  | .native n =>
    if n.endsWith ".prototype" then return (n.dropEnd 10).toString
    return if ← callable v then "Function" else "Object"
  | .ref _ =>
    let k := (← obj v).kind
    return k

private def box (v : Val) : M Val := do
  if objectLike v then return v
  if v.nil then return ← typeErr "cannot convert to object"
  alloc {kind := ← tag v, data := v}

private def proto (v : Val) : M Val := do
  if equal v (.native "Object.prototype") then return .null
  if let .native n := v then
    if n.endsWith ".prototype" then return .native "Object.prototype"
  if equal v (.ref 1) then return .native "Object.prototype"
  let p := (← obj v).proto
  if !p.isU then return p
  return .native ((← tag v) ++ ".prototype")

private def chain (v : Val) : M (List Val) := do
  let mut cur := v
  let mut vs := []
  for _ in [0:(← get).heap.size + 4] do
    if cur.nil then break
    vs := cur :: vs
    cur ← proto cur
  return vs.reverse

private def marked (o : Obj) (k : String) := equal (property o k) (.bool true)
private def present (o : Obj) (k : String) := (o.props.lookup k).isSome
private def accessor (o : Obj) (k : String) := present o ("@get:"++k) || present o ("@set:"++k)
private def writable (o : Obj) (k : String) :=
  !marked o "@frozen" && !o.consts.contains k && !accessor o k
private def config (o : Obj) (k : String) :=
  !(marked o "@sealed" || marked o "@frozen" || marked o ("@locked:"++k) ||
    (o.kind == "Array" && k == "length"))

private def own (v : Val) (k : String) : M Bool := do
  if k.startsWith "@" && !symbol k then return false
  let o ← obj v
  if present o k then return true
  if Q.Typed.types.contains o.kind then
    if let some i := idx k then return i < (← nat (arg o.extra 1))
  if o.kind == "Array" then
    if k == "length" then return true
    if let some i := idx k then return o.elems[i]?.any fun x => !hole x
  if let .str s := (if o.kind == "String" then o.data else v) then
    return k == "length" || (idx k).any (· < s.length)
  if let .native n := v then
    if n == "Object.prototype" then return methods.contains k || ["constructor","__proto__"].contains k
    return (statics n).contains k || !(← field v k).isU
  return false

private def enumerable (v : Val) (k : String) : M Bool := do
  let o ← obj v
  if let .native _ := v then return false
  return !(o.hidden.contains k || (k == "length" && ["String","Array"].contains (← tag v))) &&
    (← own v k)

private def allKeys (v : Val) : M (List String) := do
  let o ← obj v
  if Q.Typed.types.contains o.kind then return (List.range (← nat (arg o.extra 1))).map toString
  let mut ks := (← keys v).filter (!·.startsWith "@")
  if ["Array","String"].contains (← tag v) then ks := ks ++ ["length"]
  if let .native n := v then
    ks := ks ++ (if n == "Object.prototype" then ["constructor"] ++ methods ++ ["__proto__"]
      else statics n)
  let ps := o.props.map Prod.fst
  let names := ps.filter (!·.startsWith "@")
  if (o.kind == "Object" || o.kind == "global") && v.isRef then ks := names ++ ks else ks := ks ++ names
  return (ks.eraseDups.mergeSort fun a b =>
    (idx a).getD 4294967295 <= (idx b).getD 4294967295) ++ ps.filter symbol

private def owner (v : Val) (k : String) : M Val := do
  for u in ← chain v do
    if ← own u k then return u
  return .undef

private def readProp (call : Call) (v : Val) (k : String) (recv : Val) : M Val := do
  if Q.Typed.types.contains (← kindOf v) then return ← Q.Typed.getProp v k
  let u ← owner v k
  let o ← obj u
  if accessor o k then
    let f := property o ("@get:"++k)
    if f.isU then return .undef
    return ← call f recv [] false
  if k == "__proto__" && equal u (.native "Object.prototype") then return ← proto recv
  field v k

private def setProto (v p : Val) : M Bool := do
  if !p.nil && !objectLike p || p.isU then return ← typeErr "invalid prototype"
  if !v.isRef then return true
  if equal (← proto v) p then return true
  if marked (← obj v) "@fixed" || (← chain p).any (equal v) then return false
  changeObj v fun o => {o with proto := p}
  return true

private def writeProp (call : Call) (v : Val) (k : String) (x recv : Val) : M Bool := do
  let u ← owner v k
  let o ← obj u
  if accessor o k then
    let f := property o ("@set:"++k)
    if f.isU then return false
    let _ ← call f recv [x] false
    return true
  if k == "__proto__" && equal u (.native "Object.prototype") then
    if objectLike x || equal x .null then return ← setProto recv x
    return true
  if !recv.isRef || !writable o k then return false
  let r ← obj recv
  if !writable r k || (!(← own recv k) && marked r "@fixed") then return false
  setField recv k x
  return true

private def removeMeta (o : Obj) (k : String) : Obj :=
  {o with
    hidden := o.hidden.erase k
    consts := o.consts.erase k
    props := o.props.filter fun p => !["@get:"++k,"@set:"++k,"@locked:"++k].contains p.1}

private def deleteProp (v : Val) (k : String) : M Bool := do
  if !(← own v k) then return true
  if !v.isRef || !config (← obj v) k then return false
  changeObj v fun o =>
    let r := removeMeta o k
    {r with
      props := r.props.filter (·.1 != k)
      elems :=
      if r.kind == "Array" then r.elems.modify ((idx k).getD r.elems.size) (fun _ => .native "#hole")
      else r.elems}
  return true

private def descriptor (v : Val) (k : String) : M Val := do
  if !(← own v k) then return .undef
  let o ← obj v
  let x ← field v k
  let ps := if accessor o k then [("get",property o ("@get:"++k)),("set",property o ("@set:"++k))]
    else [("value",x),("writable",.bool (writable o k))]
  objectV (ps ++ [("enumerable",.bool (← enumerable v k)),("configurable",.bool (config o k))])

private def define (call : Call) (v : Val) (k : String) (d : Val) : M Bool := do
  if !objectLike d then return ← typeErr "not an object"
  let mut ps := []
  for a in ["enumerable","configurable","value","writable","get","set"] do
    if !(← owner d a).isU then
      let x ← readProp call d a d
      if (a == "get" || a == "set") && !x.isU && !(← callable x) then
        return ← typeErr "not a function"
      ps := (a,x) :: ps
  let has := fun a => (List.lookup a ps).isSome
  let data := has "value" || has "writable"
  let acc := has "get" || has "set"
  if data && acc then return ← typeErr "invalid property descriptor"
  let o ← obj v
  let existsK ← own v k
  if !v.isRef || (!existsK && marked o "@fixed") then return false
  let old := accessor o k
  let useAcc := acc || (old && !data)
  let flag := fun a b => ((List.lookup a ps).map truth).getD b
  let enumOld ← enumerable v k
  let en := flag "enumerable" enumOld
  let cf := flag "configurable" (existsK && config o k)
  let wr := flag "writable" (existsK && writable o k)
  let prior ← if existsK && !old then field v k else pure Val.undef
  let x := (ps.lookup "value").getD prior
  if existsK && !config o k then
    if cf || en != enumOld || useAcc != old then return false
    if !old && !writable o k && (wr || !same prior x) then return false
    for a in ["get","set"] do
      if (ps.lookup a).any (!same · (property o ("@"++a++":"++k))) then return false
  changeObj v fun r => removeMeta r k
  let val := if useAcc then Val.undef else x
  if o.kind == "Array" && (k == "length" || (idx k).isSome) then setField v k val
  else put v k val
  if useAcc then
    for a in ["get","set"] do
      let t := "@"++a++":"++k
      put v t ((ps.lookup a).getD (property o t))
  if !cf then put v ("@locked:"++k) (.bool true)
  changeObj v fun r => {r with
    hidden := if en then r.hidden else k :: r.hidden
    consts := if wr || useAcc then r.consts else k :: r.consts}
  return true

private def checked (ok : Bool) (v : Val) : M Val :=
  if ok then pure v else typeErr "property is not configurable"

private def many (call : Call) (v ds : Val) : M Val := do
  if ds.nil then return ← typeErr "cannot convert to object"
  for k in ← allKeys ds do
    if ← enumerable ds k then
      let _ ← checked (← define call v k (← readProp call ds k ds)) v
  return v

private def collect (call : Call) (n : String) (v : Val) : M Val := do
  if n == "Object.keys" then return ← arrayV ((← keys v).map Val.str)
  let ks ← allKeys v
  if n == "Object.getOwnPropertyDescriptors" then
    return ← objectV (← ks.mapM fun k => do return (k, ← descriptor v k))
  let mut vs := #[]
  for k in ks do
    if n == "Reflect.ownKeys" ||
       (n == "Object.getOwnPropertyNames" && !symbol k) ||
       (n == "Object.getOwnPropertySymbols" && symbol k) then
      vs := vs.push (nameV k)
    else if (n == "Object.entries" || n == "Object.values") && !symbol k && (← enumerable v k) then
      let x ← readProp call v k v
      let y ← if n == "Object.entries" then arrayV [.str k,x] else pure x
      vs := vs.push y
  arrayV vs.toList

private def integrity (n : String) (v : Val) : M Val := do
  if n.endsWith ".isExtensible" then return .bool (objectLike v && !marked (← obj v) "@fixed")
  if n == "Object.isFrozen" || n == "Object.isSealed" then
    if !objectLike v then return .bool true
    let o ← obj v
    if !marked o "@fixed" then return .bool false
    return .bool ((← allKeys v).all fun k =>
      !config o k && (n == "Object.isSealed" || !writable o k))
  if v.isRef then
    put v "@fixed" (.bool true)
    if n != "Object.preventExtensions" && n != "Reflect.preventExtensions" then
      put v "@sealed" (.bool true)
    if n == "Object.freeze" then put v "@frozen" (.bool true)
  return if n == "Reflect.preventExtensions" then .bool true else v

private def prototypeMethod (call : Call) (n : String) (v a b : Val) : M Val := do
  if n == "Object.toString" then
    let mut t ← tag v
    if !v.nil then
      for k in ["@sym:Symbol.toStringTag","@sym:toStringTag"] do
        if let .str s ← readProp call v k v then
          t := s
          break
    return .str ("[object " ++ t ++ "]")
  if n == "Object.isPrototypeOf" && !objectLike a then return .bool false
  if v.nil then return ← typeErr "cannot convert to object"
  match n with
  | "Object.valueOf" => box v
  | "Object.hasOwnProperty" => return .bool (← own v (← key a))
  | "Object.propertyIsEnumerable" => return .bool (← enumerable v (← key a))
  | "Object.isPrototypeOf" => return .bool ((← chain (← proto a)).any (equal v))
  | "Object.toLocaleString" => call (← readProp call v "toString" v) v [] false
  | "Object.__defineGetter__" | "Object.__defineSetter__" =>
    if !(← callable b) then return ← typeErr "not a function"
    let d ← objectV [(if n.endsWith "Getter__" then "get" else "set", b),
      ("enumerable",.bool true),("configurable",.bool true)]
    checked (← define call v (← key a) d) .undef
  | _ =>
    let k ← key a
    let u ← owner v k
    return property (← obj u) ((if n.endsWith "Getter__" then "@get:" else "@set:") ++ k)

def run (call : Call) (name : String) (recv : Val) (args : List Val) : M Val := do
  let a := arg args
  let b := arg args 1
  let c := arg args 2
  let reflect := name.startsWith "Reflect."
  if reflect && !objectLike a then return ← typeErr "not an object"
  if methods.any (fun m => name == "Object." ++ m) then
    return ← prototypeMethod call name recv a b
  match name with
  | "Object.is" => return .bool (same a b)
  | "Object.create" =>
    if a.isU || (!objectLike a && !a.nil) then return ← typeErr "invalid prototype"
    let v ← alloc {proto := a}
    if b.isU then return v
    many call v b
  | "Object.freeze" | "Object.seal" | "Object.isFrozen" | "Object.isSealed"
  | "Object.preventExtensions" | "Object.isExtensible"
  | "Reflect.preventExtensions" | "Reflect.isExtensible" => integrity name a
  | _ =>
    if a.nil then return ← typeErr "cannot convert to object"
    match name with
    | "Object.getPrototypeOf" | "Reflect.getPrototypeOf" => proto a
    | "Object.setPrototypeOf" | "Reflect.setPrototypeOf" =>
      let ok ← setProto a b
      if reflect then return .bool ok
      checked ok a
    | "Object.hasOwn" => return .bool (← own a (← key b))
    | "Object.defineProperty" | "Reflect.defineProperty" =>
      if !objectLike a then return ← typeErr "not an object"
      let ok ← define call a (← key b) c
      if reflect then return .bool ok
      checked ok a
    | "Object.defineProperties" =>
      if !objectLike a then return ← typeErr "not an object"
      many call a b
    | "Object.getOwnPropertyDescriptor" | "Reflect.getOwnPropertyDescriptor" =>
      descriptor a (← key b)
    | "Object.assign" =>
      let v ← box a
      for src in args.drop 1 do
        if !src.nil then
          for k in ← allKeys src do
            if ← enumerable src k then
              if !(← writeProp call v k (← readProp call src k src) v) then
                return ← typeErr "property is read-only"
      return v
    | "Object.fromEntries" =>
      let v ← objectV []
      for e in ← items a do
        if !objectLike e then return ← typeErr "not an object"
        let k ← readProp call e "0" e
        put v (← key k) (← readProp call e "1" e)
      return v
    | "Object.groupBy" =>
      if !(← callable b) then return ← typeErr "not a function"
      let v ← alloc {proto := .null}
      let xs ← items a
      for x in xs, i in [0:xs.length] do
        let k ← key (← call b .undef [x,natV i] false)
        let g := property (← obj v) k
        if g.isU then put v k (← arrayV [x])
        else changeObj g fun o => {o with elems := o.elems.push x}
      return v
    | "Reflect.deleteProperty" => return .bool (← deleteProp a (← key b))
    | "Reflect.get" => readProp call a (← key b) (args[2]?.getD a)
    | "Reflect.set" => return .bool (← writeProp call a (← key b) c (args[3]?.getD a))
    | "Reflect.has" => return .bool (!(← owner a (← key b)).isU)
    | "Reflect.apply" =>
      if !objectLike c then return ← typeErr "not an object"
      call a b (← items c) false
    | "Reflect.construct" =>
      if !objectLike b || !(← callable (args[2]?.getD a)) then return ← typeErr "not a constructor"
      call a .undef (← items b) true
    | _ => collect call name a

end Q.Objects
