import Q.Core
import Q.Value
namespace Q.Arrays
open Q.Core Q.Value

def methods : List String :=
  ["at","concat","copyWithin","entries","every","fill","filter","find","findIndex",
   "findLast","findLastIndex","flat","flatMap","forEach","includes","indexOf",
   "join","keys","lastIndexOf","map","pop","push","reduce","reduceRight",
   "reverse","shift","slice","some","sort","splice","toLocaleString","toReversed",
   "toSorted","toSpliced","toString","unshift","values","with"]

def hole := Val.native "#hole"
def missing : Val → Bool | .native "#hole" => true | _ => false
def dense (v : Val) := if missing v then Val.undef else v
def same (x y : Val) : Bool :=
  match x,y with
  | .num a,.num b => a == b || (a.isNaN && b.isNaN)
  | _,_ => equal x y

def iterator (xs : Array Val) := alloc {kind := "Iterator", elems := xs}

def collMethods (kind : String) : List String :=
  (if kind.endsWith "Map" then ["get","set"] else ["add"]) ++ ["has","delete"] ++
  (if kind.startsWith "Weak" then [] else ["clear","keys","values","entries","forEach"])

def locate (xs : Array Val) (k : Val) (step : Nat) : Option Nat := Id.run do
  for idx in [0:xs.size / step] do
    let i := idx*step
    if same xs[i]! k then return some i
  return none

def insertKV (xs : Array Val) (k v : Val) (step : Nat) :=
  match locate xs k step with
  | some i => if step == 2 then xs.set! (i+1) v else xs
  | none =>
    let key := match k with
      | .num x => if x == 0 then natV 0 else k
      | _ => k
    if step == 2 then (xs.push key).push v else xs.push key

def collection (name : String) (args : List Val) : M Val := do
  let src := arg args
  let map := name.endsWith "Map"
  let mut xs := #[]
  unless src.nil do
    unless src.isRef || (match src with | .str _ => true | _ => false) do
      return ← typeErr "not iterable"
    for x in ← items src do
      let mut k := dense x
      let mut v := Val.undef
      if map then
        unless x.isRef do return ← typeErr "iterator value is not an object"
        k ← field x "0"
        v ← field x "1"
      if name.startsWith "Weak" && !k.isRef then return ← typeErr "invalid weak key"
      xs := insertKV xs k v (if map then 2 else 1)
  alloc {kind := name, elems := xs}

def replaceElems (r : Val) (xs : Array Val) : M Unit :=
  changeObj r fun o => {o with elems := xs}

def collCall (name : String) (recv : Val) (args : List Val) : M Val := do
  let o ← obj recv
  unless ["Map","Set","WeakMap","WeakSet"].contains o.kind do
    return ← typeErr "incompatible receiver"
  let xs := o.elems
  let map := o.kind.endsWith "Map"
  let step := if map then 2 else 1
  let k := arg args
  match name with
  | "size" => return natV (xs.size / step)
  | "clear" => replaceElems recv #[]; return .undef
  | "set" | "add" =>
    if o.kind.startsWith "Weak" && !k.isRef then return ← typeErr "invalid weak key"
    replaceElems recv (insertKV xs k (arg args 1) step)
    return recv
  | "entries" | "keys" | "values" =>
    let mut out := #[]
    for idx in [0:xs.size / step] do
      let i := idx*step
      let key := xs[i]!
      let v := xs[i+step-1]!
      let x ← if name == "entries" then arrayV [key,v]
              else pure (if name == "keys" then key else v)
      out := out.push x
    iterator out
  | "get" | "has" | "delete" =>
    let some i := locate xs k step | return if name == "get" then .undef else .bool false
    if name == "get" then return xs[i+step-1]!
    if name == "delete" then
      replaceElems recv (xs.extract 0 i ++ xs.extract (i+step) xs.size)
    return .bool true
  | _ => typeErr "not a function"

-- The caller must supply Call for collection forEach; run dispatches this too.
def collForEach (call : Call) (recv : Val) (args : List Val) : M Val := do
  let fn := arg args
  unless ← callable fn do return ← typeErr "not a function"
  let o ← obj recv
  let step := if o.kind == "Map" then 2 else 1
  for idx in [0:o.elems.size / step] do
    let i := idx*step
    let k := o.elems[i]!
    let xs := (← obj recv).elems
    if let some j := locate xs k step then
      let _ ← call fn (arg args 1) [xs[j+step-1]!,k,recv] false
  return .undef

def integer (v : Val) : M Int := do
  let f ← num v
  if f.isNaN then return 0
  if f.isInf then return if f < 0 then -9007199254740991 else 9007199254740991
  return truncInt f

def rel (n : Nat) (v : Val) : M Int := do
  let i ← integer v
  return if i < 0 then n + i else i

def bound (n : Nat) (v : Val) (d := 0) : M Nat := do
  if v.isU then return d
  return min n (← rel n v).toNat

def flatten (xs : Array Val) (depth : Nat) : M (Array Val) := do
  let mut out := #[]
  for x in xs do
    if missing x then continue
    match depth with
    | 0 => out := out.push x
    | d+1 =>
      if x.isRef && (← obj x).kind == "Array" then
        out := out ++ (← flatten (← obj x).elems d)
      else out := out.push x
  return out

def before (call : Call) (cmp x y : Val) : M Bool := do
  if missing x then return false
  if missing y then return true
  if x.isU then return false
  if y.isU then return true
  if cmp.isU then return decide ((← str x) < (← str y))
  return decide ((← num (← call cmp .undef [x,y] false)) < 0)

-- Stable bottom-up merges. Compare the right head against the left for ties.
def sorted (call : Call) (cmp : Val) (xs : Array Val) : M (Array Val) := do
  unless cmp.isU || (← callable cmp) do return ← typeErr "not a function"
  let n := xs.size
  let mut a := xs
  let mut w := 1
  for _ in [0:n] do
    if w >= n then break
    let mut b := #[]
    for block in [0:(n+2*w-1)/(2*w)] do
      let s := block*2*w
      let m := min n (s+w)
      let e := min n (m+w)
      let mut i := s
      let mut j := m
      for _ in [s:e] do
        let right ← if i >= m then pure true else if j >= e then pure false
                    else before call cmp a[j]! a[i]!
        if right then
          b := b.push a[j]!
          j := j+1
        else
          b := b.push a[i]!
          i := i+1
    a := b
    w := w*2
  return a

def callbacks (call : Call) (name : String) (recv : Val) (args : List Val)
    (xs : Array Val) : M Val := do
  let fn := arg args
  unless ← callable fn do return ← typeErr "not a function"
  let right := name == "reduceRight" || name.startsWith "findLast"
  let reduce := name.startsWith "reduce"
  let find := name.startsWith "find"
  let mut acc := arg args 1
  let mut init := decide (args.length >= 2)
  let mut out := #[]
  let live := (← obj recv).kind == "Array"
  for j in [0:xs.size] do
    let i := if right then xs.size-1-j else j
    let a ← if live then pure (← obj recv).elems else pure xs
    let item := a[i]?.getD hole
    if missing item && !find then
      if name == "map" then out := out.push hole
      continue
    let x := dense item
    if reduce then
      if init then acc ← call fn .undef [acc,x,natV i,recv] false
      else
        init := true
        acc := x
    else
      let r ← call fn acc [x,natV i,recv] false
      match name with
      | "map" => out := out.push r
      | "flatMap" =>
        if r.isRef && (← obj r).kind == "Array" then
          out := out ++ (← obj r).elems.filter (fun v => !missing v)
        else out := out.push r
      | "filter" => if truth r then out := out.push x
      | "every" => if !truth r then return .bool false
      | "some" => if truth r then return .bool true
      | _ =>
        if find && truth r then return if name.endsWith "Index" then natV i else x
  if reduce then
    unless init do return ← typeErr "reduce of empty array with no initial value"
    return acc
  match name with
  | "every" | "some" => return .bool (name == "every")
  | "forEach" | "find" | "findLast" => return .undef
  | "findIndex" | "findLastIndex" => return intV (-1)
  | _ => alloc {kind := "Array", elems := out}

def commit (recv : Val) (old : Nat) (xs : Array Val) (len := false) : M Unit := do
  let o ← obj recv
  if o.kind == "Array" || o.kind.endsWith "Array" then
    replaceElems recv xs
  else
    unless recv.isRef do return ← typeErr "read-only property"
    for i in [0:xs.size] do
      unless missing xs[i]! do setField recv (toString i) xs[i]!
    changeObj recv fun ob => {ob with props := ob.props.filter fun p =>
      match p.1.toNat? with
      | some i => i >= max old xs.size || !missing (xs[i]?.getD hole)
      | _ => true}
    if len then setField recv "length" (natV xs.size)

def run (call : Call) (name : String) (recv : Val) (args : List Val) : M Val := do
  if recv.nil then return ← typeErr "cannot convert to object"
  let o ← obj recv
  if name == "forEach" && (o.kind == "Set" || o.kind == "Map") then
    return ← collForEach call recv args
  let mut a := o.elems
  if o.kind != "Array" then
    if o.kind == "Object" then
      let count ← nat (← field recv "length")
      for i in [0:count] do
        a := a.push ((o.props.lookup (toString i)).getD hole)
    else a := (← items recv).toArray
  let n := a.size
  let x := arg args
  let y := arg args 1
  let z := arg args 2
  match name with
  | "join" | "toString" | "toLocaleString" =>
    let sep ← if name == "join" && !x.isU then str x else pure ","
    let mut s := ""
    for i in [0:n] do
      if i != 0 then s := s ++ sep
      let v := dense a[i]!
      unless v.nil || (v.isRef && v.id == recv.id) do s := s ++ (← str v)
    return .str s
  | "entries" | "keys" | "values" =>
    let mut out := #[]
    for i in [0:n] do
      let v := dense a[i]!
      let item ← if name == "entries" then arrayV [natV i,v]
                 else pure (if name == "keys" then natV i else v)
      out := out.push item
    iterator out
  | "push" | "unshift" =>
    let b := if name == "push" then a ++ args.toArray else args.toArray ++ a
    commit recv n b true
    return natV b.size
  | "pop" | "shift" =>
    let first := name == "shift"
    commit recv n (if first then a.extract 1 n else a.pop) true
    return dense (a[if first then 0 else n-1]?.getD .undef)
  | "at" | "with" =>
    let i ← rel n x
    if i < 0 || i.toNat >= n then
      if name == "at" then return .undef
      return ← rangeErr "invalid array index"
    if name == "at" then return dense a[i.toNat]!
    alloc {kind := "Array", elems := (a.map dense).set! i.toNat y}
  | "includes" | "indexOf" | "lastIndexOf" =>
    let last := name == "lastIndexOf"
    let inc := name == "includes"
    if last then
      let i ← if args.length < 2 then pure (Int.ofNat n) else rel n y
      if i >= 0 then
        let stop := min n (i.toNat+1)
        for j in [0:stop] do
          let k := stop-1-j
          if !missing a[k]! && equal a[k]! x then return natV k
    else
      for i in [(← bound n y):n] do
        if inc then
          if same (dense a[i]!) x then return .bool true
        else if !missing a[i]! && equal a[i]! x then return natV i
    return if inc then .bool false else intV (-1)
  | "concat" =>
    let mut b := if o.kind == "Array" then a else #[recv]
    for v in args do
      let q ← obj v
      if q.kind == "Array" then b := b ++ q.elems else b := b.push v
    alloc {kind := "Array", elems := b}
  | "slice" =>
    let i ← bound n x
    let e ← bound n y n
    alloc {kind := "Array", elems := a.extract i e}
  | "splice" | "toSpliced" =>
    let i ← bound n x
    let d ← if args.isEmpty then pure 0 else if args.length == 1 then pure (n-i)
            else pure (min (n-i) (← integer y).toNat)
    let b := a.extract 0 i ++ (args.drop 2).toArray ++ a.extract (i+d) n
    if name == "toSpliced" then return ← alloc {kind := "Array", elems := b.map dense}
    commit recv n b true
    alloc {kind := "Array", elems := a.extract i (i+d)}
  | "fill" | "copyWithin" =>
    let fill := name == "fill"
    let i ← bound n y
    let e ← bound n z n
    let t ← if fill then pure i else bound n x
    let mut b := a
    for j in [0:min (e-i) (n-t)] do
      b := b.set! (t+j) (if fill then x else a[i+j]!)
    commit recv n b
    return recv
  | "reverse" | "toReversed" | "sort" | "toSorted" =>
    let copy := name.startsWith "to"
    let xs := if copy then a.map dense else a
    let b ← if name == "reverse" || name == "toReversed" then pure xs.reverse
            else sorted call x xs
    if copy then return ← alloc {kind := "Array", elems := b}
    commit recv n b
    return recv
  | "flat" =>
    let d ← if x.isU then pure 1 else pure (← integer x).toNat
    let b ← flatten a (min 1024 d)
    alloc {kind := "Array", elems := b}
  | _ => callbacks call name recv args a

end Q.Arrays
