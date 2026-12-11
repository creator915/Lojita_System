import Q.Core
import Q.Numbers
import Q.Value
import Q.Scope
import Q.Access
import Q.Arrays
import Q.Modern
import Q.Objects
import Q.Ops
import Q.Lib
import Q.Strings
import Q.Json
import Q.DateMath
import Q.Typed
import Q.Async
namespace Q.Native
open Q.Core Q.Value Q.Scope Q.Access

def dateProps (v : Val) : M Val := do
  if let .num t := (← obj v).data then
    put v "@iso" (.str (Q.DateMath.iso t))
    put v "@date" (← Q.DateMath.dateCall "toString" v [])
  return v

def display (x : Val) : M String := do
  if Q.Typed.types.contains (← kindOf x) then
    let xs ← Q.Typed.vals x
    changeObj x fun o => {o with elems := xs.toArray}
  inspect x

def numCall (name : String) (recv : Val) (args : List Val) : M Val := do
  let x := arg args
  if name.startsWith "is" then
    let .num n := x | return .bool false
    if name == "isNaN" then return .bool n.isNaN
    if name == "isFinite" then return .bool n.isFinite
    return .bool (n.isFinite && n.floor == n && (name == "isInteger" || n.abs < Float.ofNat 9007199254740992))
  if name.startsWith "parse" then return ← Q.Ops.global name args
  let n ← num recv
  if name == "valueOf" then return .num n
  let prec ← if x.isU then pure none else do pure (some (← int x))
  let s := Q.Numbers.numMethod name n prec
  if s == "RangeError" then rangeErr "invalid number of digits"
  return .str s

def bigCall (name : String) (recv : Val) (args : List Val) : M Val := do
  if name == "asIntN" || name == "asUintN" then
    let n ← nat (arg args)
    let .big x := arg args 1 | return ← typeErr "cannot convert to bigint"
    if n > 16777216 then rangeErr "invalid array length"
    let m := (2 : Int)^n
    let v := x % m
    return .big (if name == "asIntN" && 2*v >= m then v-m else v)
  if name == "valueOf" then return recv
  let .big x := recv | return .str (← str recv)
  let base ← if (arg args).isU then pure 10 else nat (arg args)
  if base < 2 || base > 36 then rangeErr "radix must be between 2 and 36"
  return .str (Q.Numbers.radix x base)

def arrayCall (call : Call) (kind name : String) (recv : Val) (args : List Val) : M Val := do
  let a := arg args
  if name == "isArray" then return .bool ((← kindOf a) == "Array")
  if name == "of" || name == "from" then
    let mut xs ← if name == "from" then iterable a else pure args
    if name == "from" && !(arg args 1).isU then
      let mut ys := #[]
      for x in xs, i in [:xs.length] do ys := ys.push (← call (arg args 1) (arg args 2) [x,natV i] false)
      xs := ys.toList
    let arr ← arrayV xs
    if kind == "Iterator" then return ← Q.Arrays.iterator xs.toArray
    if kind == "Array" then return arr
    return ← Q.Typed.make kind [arr]
  let k ← kindOf recv
  if Q.Typed.types.contains k then
    let arr ← arrayV (← Q.Typed.vals recv)
    let res ← Q.Arrays.run call name arr args
    if ["map","filter","toReversed","toSorted","with"].contains name then return ← Q.Typed.make k [res]
    return res
  Q.Arrays.run call name recv args

def iterCall (call : Call) (name : String) (recv : Val) (args : List Val) : M Val := do
  let xs := (← obj recv).elems
  if name == "next" || name == "return" then
    let done := xs.isEmpty || name == "return"
    let endVal := (← obj recv).data
    let val := if name == "return" then arg args else if done then endVal else xs[0]?.getD .undef
    changeObj recv fun o => {o with elems := if done then #[] else xs.extract 1 xs.size, data := .undef}
    return ← objectV [("value",val),("done",.bool done)]
  if name == "toArray" then return ← arrayV xs.toList
  if name == "take" || name == "drop" then
    let n ← nat (arg args)
    return ← Q.Arrays.iterator (if name == "take" then xs.extract 0 n else xs.extract n xs.size)
  let res ← Q.Arrays.run call name (← arrayV xs.toList) args
  if name == "map" || name == "filter" then return ← Q.Arrays.iterator (← obj res).elems
  return res

def symbolCall (name : String) (recv : Val) (args : List Val) : M Val := do
  let x := arg args
  if name == "valueOf" then return recv
  if name == "toString" then return .str (← str recv)
  if name == "keyFor" then
    if let .sym s := x then
      if s.endsWith "\x01for" then return .str (symDesc s)
    return .undef
  let s ← if x.isU && name != "for" then pure "" else str x
  if name == "for" then return .sym (s ++ "\x01for")
  let token ← alloc {}
  return .sym (s ++ "\x01" ++ toString token.id)

def regCtor (args : List Val) : M Val := do
  let a := arg args
  let b := arg args 1
  if (← kindOf a) == "RegExp" && b.isU then return a
  let p ← if a.isU then pure "" else str a
  let f ← if b.isU then pure "" else str b
  if f.toList.any (fun c => !"dgimsuvy".contains c) || f.toList.eraseDups.length != f.length then
    failJS "SyntaxError" "invalid regular expression flags"
  regex p f

def generic (ev : Eval) (call : Call) (name : String) (recv : Val) (args : List Val) (ctor : Bool) : M Val := do
  let x := arg args
  let y := arg args 1
  if errors.contains name then
    let msg := if name == "AggregateError" then y else x
    let m ← if msg.isU then pure "" else str msg
    let e ← newError name m
    if name == "AggregateError" then put e "errors" x
    if y.isRef && !(← field y "cause").isU then put e "cause" (← field y "cause")
    return e
  if typed name then return ← Q.Typed.make name args
  if colls.contains name then return ← Q.Arrays.collection name args
  match name with
  | "print" | "console.log" =>
    let xs ← args.mapM display
    emit (String.intercalate " " xs ++ "\n")
    return .undef
  | "performance.now" => return natV (← get).now
  | "Object" =>
    if x.nil then return ← objectV []
    if x.isRef || (← callable x) then return x
    alloc {kind := ← kindOf x,data := x}
  | "Array" =>
    if let [.num n] := args then
      if !n.isFinite || n < 0 || n.floor != n || n > 2000000 then rangeErr "invalid array length"
      return ← alloc {kind := "Array", elems := Array.replicate (truncInt n).toNat (.native "#hole")}
    arrayV args
  | "Date" => dateProps (← Q.DateMath.date args ctor)
  | "RegExp" => regCtor args
  | "Symbol" => symbolCall name recv args
  | "Boolean" | "String" | "Number" =>
    let v ← match name with
      | "Boolean" => pure (Val.bool (truth x))
      | "Number" => do pure (.num (← if args.isEmpty then pure 0 else num x))
      | _ => do pure (.str (← if args.isEmpty then pure "" else str x))
    if ctor then alloc {kind := name,data := v} else return v
  | "BigInt" =>
    match x with
    | .big _ => return x
    | .bool b => return .big (if b then 1 else 0)
    | .num f =>
      if !f.isFinite || f.floor != f then rangeErr "cannot convert to bigint"
      return .big (truncInt f)
    | _ =>
      let some i := Q.Numbers.parseBig (← str x) | return ← failJS "SyntaxError" "invalid bigint literal"
      return .big i
  | "Promise" => Q.Async.run call name recv args
  | "Proxy" => alloc {kind := "Proxy",data := x,extra := [y]}
  | "Function" =>
    let ps ← args.dropLast.mapM str
    let body ← if args.isEmpty then pure "" else str (args.getLast?.getD .undef)
    ev (.mk "evalText" ("(function anonymous(" ++ String.intercalate "," ps ++ "\n) {\n" ++ body ++ "\n})") [] {})
  | "isNaN" => return .bool (← num x).isNaN
  | "isFinite" => return .bool (← num x).isFinite
  | "parseInt" | "parseFloat" | "escape" | "unescape" | "encodeURI" | "encodeURIComponent" | "decodeURI" | "decodeURIComponent" =>
    Q.Ops.global name args
  | "eval" | "std.evalScript" =>
    let .str src := x | return x
    ev (.mk "evalText" src [] {})
  | "std.loadScript" | "__loadScript" => ev (.mk "loadScript" (← str x) [] {})
  | "import" => Q.Async.via (← Q.Async.create) (ev (.mk "loadModule" (← str x) [] {}))
  | "std.parseExtJSON" => Q.Json.run call "parseExtJSON" args
  | _ => typeErr "not a function"

def run (ev : Eval) (call : Call) (name : String) (recv : Val) (args : List Val) (ctor : Bool) : M Val := do
  let [k,m] := name.splitOn "." | return ← generic ev call name recv args ctor
  let a := arg args
  let b := arg args 1
  if k == "Function" then
    if m == "call" then return ← call recv a args.tail false
    if m == "apply" then return ← call recv a (← iterable b) false
    if m == "bind" then
      return ← alloc {kind := "Function",data := recv,extra := a::args.tail,props := [("@bound",.bool true),("name",.str ("bound " ++ (← fname recv)))]}
    return .str (← str recv)
  if k == "Object" || k == "Reflect" then return ← Q.Objects.run call name recv args
  if k == "Array" || Q.Typed.types.contains k || name == "Iterator.from" then return ← arrayCall call k m recv args
  if k == "ArrayBuffer" then return .bool (Q.Typed.types.contains (← kindOf a) || (← kindOf a) == "DataView")
  if k == "Typed" then return ← Q.Typed.method call m recv args
  if k == "Date" then
    let x ← Q.DateMath.dateCall m recv args
    if m.startsWith "set" then discard (dateProps recv)
    return x
  if k == "Atomics" then return ← Q.Modern.atomics m args
  if name == "Math.f16round" then return .num (Q.Typed.fromHalf (Q.Typed.halfBits (← num a)))
  if name == "Math.sumPrecise" then return ← Q.Modern.precise a
  if name == "RegExp.escape" then return ← Q.Modern.escape a
  if k == "Math" then return ← Q.DateMath.mathCall m args
  if k == "Iterator" then return ← iterCall call m recv args
  if k == "JSON" then return ← Q.Json.run call m args
  if k == "Number" then return ← numCall m recv args
  if k == "BigInt" then return ← bigCall m recv args
  if k == "String" || k == "RegExp" then return ← Q.Strings.run call m recv args
  if k == "Symbol" then return ← symbolCall m recv args
  if k == "Error" || k == "Boolean" then
    if m == "valueOf" then return recv
    return .str (← str recv)
  if k == "Promise" then return ← Q.Async.run call m recv args
  if colls.contains k then
    if m == "groupBy" || Q.Modern.mapMethods.contains m then return ← Q.Modern.mapOps call m recv a b
    if Q.Modern.setMethods.contains m then return ← Q.Modern.setOps m recv a
    if m == "forEach" then return ← Q.Arrays.collForEach call recv args
    return ← Q.Arrays.collCall m recv args
  if ["std","os","File"].contains k && !["loadScript","evalScript","parseExtJSON"].contains m then
    return ← Q.Lib.libCall call name recv args
  generic ev call name recv args ctor

end Q.Native
