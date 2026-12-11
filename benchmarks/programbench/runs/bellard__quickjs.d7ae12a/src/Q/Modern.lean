import Q.Core
import Q.Numbers
import Q.Value
import Q.Typed
import Q.Arrays
import Q.Ops
namespace Q.Modern
open Q.Core Q.Value

def mapMethods := ["getOrInsert","getOrInsertComputed"]
def setMethods := ["union","intersection","difference","symmetricDifference","isSubsetOf","isSupersetOf","isDisjointFrom"]
def atomicMethods := ["add","and","compareExchange","exchange","isLockFree","load","or","store","sub","xor","notify","wait"]

def atomics (name : String) (args : List Val) : M Val := do
  let a := arg args
  if name == "isLockFree" then return .bool ([1,2,4,8].contains (← nat a))
  if !(Q.Typed.types.contains (← kindOf a)) then typeErr "invalid typed array"
  let i ← nat (arg args 1)
  let k := toString i
  let x ← Q.Typed.getProp a k
  if x.isU then rangeErr "out-of-bound access"
  let y := arg args 2
  if name == "load" then return x
  if name == "notify" then return natV 0
  if name == "wait" then return .str (if equal x y then "timed-out" else "not-equal")
  let mut value := y
  if name == "compareExchange" then value := if equal x y then arg args 3 else x
  if let some op := [("add","+"),("sub","-"),("and","&"),("or","|"),("xor","^")].lookup name then
    value ← Q.Ops.binary op x y
  Q.Typed.setProp a k value
  return if name == "store" then value else x

def setOps (name : String) (recv other : Val) : M Val := do
  let xs := (← obj recv).elems
  let ys := (← obj other).elems
  let inside := fun (a : Array Val) x => a.any (Q.Arrays.same x)
  let common := xs.filter (inside ys)
  let diff := xs.filter (fun x => !inside ys x)
  let rest := ys.filter (fun x => !inside xs x)
  match name with
  | "isSubsetOf" => return .bool diff.isEmpty
  | "isSupersetOf" => return .bool rest.isEmpty
  | "isDisjointFrom" => return .bool common.isEmpty
  | _ =>
    let vs := if name == "union" then xs ++ rest else if name == "difference" then diff
      else if name == "intersection" then (if ys.size < xs.size then ys.filter (inside xs) else common)
      else diff ++ rest
    alloc {kind := "Set",elems := vs}

def mapOps (call : Call) (name : String) (recv a b : Val) : M Val := do
  if name == "groupBy" then
    let dest ← alloc {kind := "Map"}
    let xs ← items a
    for x in xs, i in [:xs.length] do
      let key ← call b .undef [x,natV i] false
      let old ← Q.Arrays.collCall "get" dest [key]
      if old.isU then discard (Q.Arrays.collCall "set" dest [key,← arrayV [x]])
      else changeObj old fun o => {o with elems := o.elems.push x}
    return dest
  if truth (← Q.Arrays.collCall "has" recv [a]) then return ← Q.Arrays.collCall "get" recv [a]
  let val ← if name == "getOrInsertComputed" then call b .undef [a] false else pure b
  discard (Q.Arrays.collCall "set" recv [a,val])
  return val

def escape (v : Val) : M Val := do
  let .str s := v | return ← typeErr "not a string"
  let mut out := ""
  for c in s.toList do
    if (out == "" && c.isAlphanum) || ",-=<>#&!%:;@~'\"\u0060 ".contains c then
      out := out ++ "\\x" ++ Q.Numbers.radix c.toNat 16
    else if "^$\\.*+?()[]{}|/".contains c then out := (out.push '\\').push c
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\t' then out := out ++ "\\t"
    else if c == '\r' then out := out ++ "\\r"
    else out := out.push c
  return .str out

def precise (v : Val) : M Val := do
  let mut sum : Float := -0.0
  let mut correction : Float := 0
  for x in ← items v do
    let .num n := x | return ← typeErr "not a number"
    let t := sum + n
    if t.isFinite then correction := correction + (if sum.abs >= n.abs then (sum-t)+n else (n-t)+sum)
    sum := t
  return .num (if correction == 0 then sum else sum + correction)

end Q.Modern
