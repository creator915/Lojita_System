import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LJ.Types
import LJ.Options
import LJ.Numeric
import LJ.Parse
import LJ.Foreign
import LJ.Strings
import LJ.Core
namespace LJ.Ops
open LojitaCtx.Posix LJ.Types LJ.Core

def ty (a : V) := if (fileIdx a).isSome then "userdata" else a.ty

def nameOf : Node → String
  | .var _ x | .index _ _ (.lit _ (.str x)) | .method _ _ x _ => x
  | _ => "?"

def attempt {α} (action : String) (v : V) (x : Option Node := none) : M α := do
  let ls := (← get).frame.vars
  let hint := match x with
    | some (.var _ n) => (if ls.lookup n |>.isSome then "local" else "global") ++ " '" ++ n ++ "'"
    | some (.index _ _ (.lit _ (.str n))) => "field '" ++ n ++ "'"
    | _ => ""
  let msg := "a " ++ ty v ++ " value"
  err ("attempt to " ++ action ++ " " ++ (if hint.isEmpty then msg else hint ++ " (" ++ msg ++ ")"))

def access (call : Call) (t k : V) (x : Option Node := none) : M V := do
  let mut obj := t
  for _ in [:100] do
    if let .tbl _ := obj then
      let a ← raw obj k
      if a != .nil then return a
    if let .complex r i := obj then
      if k == .str "re" then return .num r
      if k == .str "im" then return .num i
    if let .cdata _ := obj then
      let h := (← get).heap
      if let some o := LJ.Foreign.lookup obj h then
        if k.ty != "string" || (LJ.Foreign.subobject h o k).isOk || (← metaField obj "__index") == .nil then
          return arg (← foreignOp "get" [obj,k])
    if (fileIdx obj).isSome then
      if let .str key := k then return .builtin ("file." ++ key)
    let f ← metaField obj "__index"
    if f == .nil then
      if obj.ty == "table" then return .nil
      return ← attempt "index" obj x
    if f.ty == "function" then return arg (← call f [obj,k] "__index")
    obj := f
  err "loop in gettable"

def update (call : Call) (t k v : V) (x : Option Node := none) : M Unit := do
  let mut obj := t
  for _ in [:100] do
    if let .tbl _ := obj then
      if (← raw obj k) != .nil then return ← put obj k v
    if let .cdata _ := obj then
      let _ ← foreignOp "set" [obj,k,v]
      return
    let f ← metaField obj "__newindex"
    if f == .nil then
      if obj.ty == "table" then return ← put obj k v
      return ← attempt "index" obj x
    if f.ty == "function" then
      let _ ← call f [obj,k,v] "__newindex"
      return
    obj := f
  err "loop in settable"

def asString (call : Call) (v : V) : M String := do
  let f ← metaField v "__tostring"
  if f != .nil then return ← showV (arg (← call f [v] "__tostring"))
  showV v

def i64 (x : Int) (u : Bool) : V :=
  let w := LJ.Numeric.word x 64
  .int64 (if u then Int.ofNat w else LJ.Numeric.signed w 64) u

def unary (call : Call) (op : String) (a : V) (x : Node) : M V := do
  if op == "not" then return .bool (!a.truth)
  if op == "#" then
    if let .str s := a then return .nat s.length
    if let .tbl _ := a then
      if (← metaField a "__buffer").truth then return arg (← call (← metaField a "__len") [a] "__len")
      return .nat (tableOf (← get) a).len
    
    let f ← metaField a "__len"
    if f != .nil then return arg (← call f [a] "__len")
    if let .cdata _ := a then return arg (← foreignOp "len" [a])
    return ← attempt "get length of" a x
  if let .complex r i := a then return .complex (if r == 0 then 0 else -r) (-i)
  if let .int64 n u := a then return i64 (-n) u
  if let some n := number a then return .num (-n)
  let f ← metaField a "__unm"
  if f != .nil then return arg (← call f [a,a] "__unm")
  attempt "perform arithmetic on" a x

def mmName : String → String
  | "+" => "__add" | "-" => "__sub" | "*" => "__mul"
  | "/" => "__div" | "%" => "__mod" | "^" => "__pow" | ".." => "__concat"
  | "==" | "~=" => "__eq" | "<" | ">" => "__lt" | _ => "__le"

def isInt64 : V → Bool | .int64 .. => true | _ => false
def isUint64 : V → Bool | .int64 _ u => u | _ => false
def asInt64 (a : V) (u : Bool) : Int :=
  let x := match a with | .int64 n _ => n | _ => intOf a
  if u then Int.ofNat (LJ.Numeric.word x 64) else x

def intBinary (op : String) (a b : V) : V := Id.run do
  let u := isUint64 a || isUint64 b
  let x := asInt64 a u
  let y := asInt64 b u
  if (op == "/" || op == "%") && y == 0 then return .num ((Float.ofInt x) / 0)
  match op with
  | "+" => return i64 (x+y) u
  | "-" => return i64 (x-y) u
  | "*" => return i64 (x*y) u
  | "/" => return i64 (x.tdiv y) u
  | "%" => return i64 (x.tmod y) u
  | "^" =>
    let mut n := 1
    let mut p := x
    for i in [:64] do
      if y.toNat.testBit i then n := n*p % 2^64
      p := p*p % 2^64
    return i64 n u
  | "==" => return .bool (x == y)
  | "~=" => return .bool (x != y)
  | "<" => return .bool (x < y)
  | ">" => return .bool (x > y)
  | "<=" => return .bool (x <= y)
  | _ => return .bool (x >= y)

def arithmetic (op : String) (a b : Float) : Float :=
  match op with
  | "+" => a+b | "-" => a-b | "*" => a*b | "/" => a/b
  | "%" => a - (a/b).floor*b | _ => a.pow b

def ptrInfo (h : LJ.Foreign.Heap) (a : V) : Option (String × Nat × Nat) := do
  let o ← LJ.Foreign.lookup a h
  guard (!o.ctor && !o.ty.elem.isEmpty)
  let size := (LJ.Foreign.resolve h o.ty.elem).size
  return (o.ty.elem,size,LJ.Foreign.location h a)

def pointerOp (h : LJ.Foreign.Heap) (op : String) (a b : V) : M (Option V) := do
  let info := ptrInfo h a
  let other := ptrInfo h b
  if let some (_,size,p) := info then
    if let some (_,_,q) := other then
      match op with
      | "-" => return some (.int (((p : Int) - q).tdiv size))
      | "==" => return some (.bool (p == q))
      | "~=" => return some (.bool (p != q))
      | "<" => return some (.bool (p < q))
      | ">" => return some (.bool (p > q))
      | "<=" => return some (.bool (p <= q))
      | ">=" => return some (.bool (p >= q))
      | _ => return none
  if op == "+" || op == "-" then
    let item := if info.isNone && op == "+" then other else info
    let offset := if info.isNone then a else b
    if let some (elem,size,p) := item then
      if (number offset).isSome then
        let delta := (intOf offset)*size
        let q := (Int.ofNat p) + (if op == "+" then delta else -delta)
        return some (arg (← foreignOp "ffi.cast" [.str (elem ++ " *"), .int q]))
  return none

def binary (call : Call) (op : String) (a b : V) (x y : Node) : M V := do
  if op == "and" || op == "or" then return b
  let mut a := a
  let mut b := b
  if a.ty == "cdata" || b.ty == "cdata" then
    let h := (← get).heap
    if let some answer ← pointerOp h op a b then return answer
    if (a matches .complex ..) || (b matches .complex ..) then
      if op == "==" || op == "~=" then return .bool (op == "~=")
      let kind := fun (v : V) => if (v matches .complex ..) then "complex" else v.ty
      err ("attempt to perform arithmetic on '" ++ kind a ++ "' and '" ++ kind b ++ "'")
    let convert := fun v =>
      match LJ.Foreign.lookup v h with
      | some o =>
        if o.ctor || LJ.Foreign.aggregate o.ty || o.ty.name == "C" then v
        else if LJ.Foreign.isPtr o.ty then
          if LJ.Foreign.location h v == 0 then V.nil else v
        else if ["float","double"].contains o.ty.name then LJ.Foreign.scalar v h
        else i64 (LJ.Foreign.integer h v) false
      | none => v
    a := convert a
    b := convert b
  if op != ".." && (isInt64 a || isInt64 b) && (number a).isSome && (number b).isSome then
    return intBinary op a b
  let mm := mmName op
  if mm == "__eq" then
    let eq := a == b
    if !eq && a.ty == b.ty && (a.ty == "table" || a.ty == "cdata") then
      let f ← metaField a mm
      if f != .nil && f == (← metaField b mm) then
        return .bool ((arg (← call f [a,b] mm)).truth == (op == "=="))
    return .bool (eq == (op == "=="))
  if mm == "__lt" || mm == "__le" then
    let (l,r) := if op == ">" || op == ">=" then (b,a) else (a,b)
    let le := mm == "__le"
    match l,r with
    | .num n, .num m => return .bool (if le then n <= m else n < m)
    | .str n, .str m => return .bool (if le then n <= m else n < m)
    | _, _ =>
      let f ← metaField l mm
      if f != .nil && f == (← metaField r mm) then return .bool (arg (← call f [l,r] mm)).truth
      if le then
        let g ← metaField r "__lt"
        if g != .nil && g == (← metaField l "__lt") then return .bool (!(arg (← call g [r,l] "__lt")).truth)
      if a.ty == b.ty then err ("attempt to compare two " ++ ty a ++ " values")
      else err ("attempt to compare " ++ ty a ++ " with " ++ ty b)
  let cat := op == ".."
  let ok := fun (v : V) => v.ty == "number" || v.ty == "string"
  if cat then
    if ok a && ok b then return .str ((← showV a) ++ (← showV b))
  else
    if let some n := number a then
      if let some m := number b then return .num (arithmetic op n m)
  let left ← metaField a mm
  let f ← if left == .nil then metaField b mm else pure left
  if f != .nil then return arg (← call f [a,b] mm)
  let action := if cat then "concatenate" else "perform arithmetic on"
  if (if cat then ok a else (number a).isSome) then attempt action b y else attempt action a x

def tonumber (v : V) (base : Nat) : M V := do
  if base < 2 || base > 36 then err "bad argument #2 to 'tonumber' (base out of range)" "tonumber"
  if base == 10 then
    if let .complex r _ := v then return .num r
    if let some n := number v then return .num n
    if let some n := LJ.Foreign.number v (← get).heap then
      if v.ty == "cdata" then return .num n
    return .nil
  let s ← showV v
  let (neg,ds) := LJ.Numeric.takeSign s.trimAscii.toString.toLower.toList
  let ds := if base == 16 && ds.take 2 == ['0','x'] then ds.drop 2 else ds
  if ds.isEmpty then return .nil
  let mut n := 0
  for c in ds do
    let i := if c.isDigit then c.toNat-48 else if c.isLower then c.toNat-87 else 99
    if i >= base then return .nil
    n := n * base + i
  return .num (if neg then -(Float.ofNat n) else Float.ofNat n)

end LJ.Ops
