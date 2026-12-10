import Fblog.LuaSyntax
import Fblog.LuaPat
import Fblog.LuaNum
namespace Fblog.LuaVM
open Fblog.LuaPat (Bytes bytes asString)
open Fblog.LuaNum (N)
open Fblog.LuaSyntax (E S)

inductive V where
  | nil
  | bool (v : Bool)
  | num (v : N)
  | str (v : Bytes)
  | tbl (id : Nat)
  | cfun (s : String)
  | fn (id : Nat)
  | iterator (id : Nat)
  deriving Inhabited
def vs (s : String) := V.str (bytes s)
def vi (n : Int) := V.num (.i n)
def V.truth : V → Bool | .nil | .bool false => false | _ => true
def V.isNil : V → Bool | .nil => true | _ => false
def V.ty : V → String
  | .nil => "nil" | .bool _ => "boolean" | .num _ => "number" | .str _ => "string"
  | .tbl _ => "table" | _ => "function"
def V.same : V → V → Bool
  | .nil,.nil => true
  | .bool a,.bool b => a == b
  | .num a,.num b => Fblog.LuaNum.cmp a b == some .eq
  | .str a,.str b => a == b
  | .tbl a,.tbl b | .fn a,.fn b | .iterator a,.iterator b => a == b
  | .cfun a,.cfun b => a == b
  | _,_ => false
def V.asNum : V → Option N
  | .num n => some n
  | .str s => Fblog.LuaNum.read (asString s)
  | _ => none
def V.asBytes : V → Option Bytes
  | .str s => some s
  | .num n => some (bytes (Fblog.LuaNum.showN n))
  | _ => none

abbrev Tab := List (V × V)
abbrev Scope := List (String × Nat)
structure Closure where
  params : List String
  vararg : Bool
  body : List S
  env : Scope

structure Iter where
  s : Bytes
  pat : Bytes
  init : Nat
  lastEnd : Option Nat

structure VM where
  heap : Array Tab
  locals : Scope := []
  cells : Array V := #[]
  funs : Array Closure := #[]
  iters : Array Iter := #[]
  dots : List V := []
  out : String := ""
  chunk : String := "src/filter.rs:23"
  whereAmI : String := "main chunk"
  callers : List String := []
  budget : Nat := 100000

abbrev M := ExceptT String (StateM VM)

def indexOf (t : Tab) (k : V) : V := ((t.find? fun p => p.1.same k).map Prod.snd).getD .nil
def getTab (id : Nat) : M Tab := do return ((← get).heap[id]?).getD []
def getKey (id : Nat) (k : V) : M V := do return indexOf (← getTab id) k
def writeKey (id : Nat) (k v : V) : M Unit := do
  let t ← getTab id
  let t' := if v.isNil then t.filter (fun p => !p.1.same k)
            else if t.any (fun p => p.1.same k) then t.map (fun p => if p.1.same k then (k,v) else p)
            else (k,v)::t
  modify fun st => {st with heap := st.heap.setIfInBounds id t'}
def newTable : M Nat := do
  let st ← get
  set {st with heap := st.heap.push []}
  return st.heap.size
def localId (n : String) : M (Option Nat) := do
  return (((← get).locals.find? fun p => p.1 == n).map Prod.snd)
def bindLocal (n : String) (v : V) : M Unit := do
  modify fun st => {st with locals := (n,st.cells.size)::st.locals, cells := st.cells.push v}
def globalEnv : M V := do
  if let some j ← localId "_ENV" then return ((← get).cells[j]?).getD .nil
  return .tbl 0
def getVar (n : String) : M V := do
  if let some i ← localId n then return ((← get).cells[i]?).getD .nil
  let g ← globalEnv
  if n == "_ENV" then return g
  if let .tbl id := g then return ← getKey id (vs n)
  return .nil
def tableLen (id : Nat) : M Nat := do
  let t ← getTab id
  let rec go : Nat → Nat → Nat
    | 0, i => i
    | k+1, i => if (indexOf t (vi (i+1 : Nat))).isNil then i else go k (i+1)
  return go t.length 0

def registry (lib : String) (names : List String) : Tab :=
  names.map fun n => (vs n,.cfun (if lib == "" then n else lib ++ "." ++ n))

def strMethods := ["byte","char","find","format","gmatch","gsub","len","lower","match","rep","reverse","sub","upper"]
def mathMethods := ["abs","acos","asin","atan","ceil","cos","deg","exp","floor","fmod","log","max","min","modf",
  "rad","sin","sqrt","tan","tointeger","type","ult"]
def tabMethods := ["concat","insert","move","pack","remove","sort","unpack"]
def utfMethods := ["char","codepoint","len","offset"]
def baseMethods := ["assert","error","getmetatable","ipairs","next","pairs","pcall","print","rawequal","rawget",
  "rawlen","rawset","select","tonumber","tostring","type","xpcall"]

def initial : VM :=
  let g := [(vs "_G", V.tbl 0), (vs "_VERSION", vs "Lua 5.4"), (vs "string", .tbl 1),
            (vs "math", .tbl 2), (vs "table", .tbl 3), (vs "utf8", .tbl 4)] ++ registry "" baseMethods
  let math := [(vs "huge", V.num (.f (Float.ofBits 0x7ff0000000000000))),
               (vs "pi", .num (.f 3.141592653589793)), (vs "maxinteger", vi (Fblog.LuaNum.upper-1)),
               (vs "mininteger", vi (-Fblog.LuaNum.upper))] ++ registry "math" mathMethods
  { heap := #[g, registry "string" strMethods, math, registry "table" tabMethods, registry "utf8" utfMethods,
              [(vs "__index", V.tbl 1)]] }

def position (st : VM) (l : Nat) := st.chunk ++ ":" ++ toString l
def caller (st : VM) (l : Nat) := position st l ++ ": in " ++ st.whereAmI
def failL {α : Type} (l : Nat) (msg : String) (frames : List String := []) : M α := do
  let st ← get
  throw (position st l ++ ": " ++ msg ++ "\nstack traceback:" ++
    String.join ((frames ++ [caller st l] ++ st.callers).map (fun f => "\n\t" ++ f)))

def tick (l : Nat) : M Unit := do
  let st ← get
  if st.budget == 0 then failL l "filter evaluation limit exceeded"
  set {st with budget := st.budget-1}

structure Site where
  l : Nat
  name : String := "?"
  kind : String := ""
def Site.label (s : Site) := if s.kind.isEmpty then "?" else s.kind ++ " '" ++ s.name ++ "'"
def Site.note (s : Site) := if s.kind.isEmpty then "" else " (" ++ s.label ++ ")"

def describe (e : E) : M Site := do
  match e with
  | .var l n => return ⟨l,n,if (← localId n).isSome then "local" else "global"⟩
  | .idx l _ (.str _ key) => return ⟨l,asString key,"field"⟩
  | _ => return {l := e.line}

def typeFail {α : Type} (l : Nat) (op metam : String) (v : V) (e : E) : M α := do
  let site ← describe e
  failL l ("attempt to " ++ op ++ " a " ++ v.ty ++ " value" ++ site.note) ["[C]: in metamethod '" ++ metam ++ "'"]
def callFail {α : Type} (site : Site) (v : V) : M α :=
  failL site.l ("attempt to call a " ++ v.ty ++ " value" ++ site.note) ["[C]: in " ++ site.label]

def index (l : Nat) (recv : E) (t k : V) : M V := do
  match t with
  | .tbl id => getKey id k
  | .str _ => getKey 1 k
  | _ => typeFail l "index" "index" t recv

def checkKey (l : Nat) (k : V) : M Unit := do
  if k.isNil then failL l "table index is nil"
  if let .num (.f x) := k then
    if x.isNaN then failL l "table index is NaN"

def showV : V → String
  | .str s => asString s
  | .bool b => toString b
  | .num n => Fblog.LuaNum.showN n
  | .nil => "nil"
  | .tbl i => "table: " ++ toString i
  | .fn i | .iterator i => "function: " ++ toString i
  | .cfun _ => "function: builtin"

def ltBytes (a b : Bytes) : Ordering := compare a.toList b.toList
def order (l : Nat) (metam : String) (a b : V) : M Bool := do
  let ord ← match a,b with
    | .str x,.str y => pure (some (ltBytes x y))
    | .num x,.num y => pure (Fblog.LuaNum.cmp x y)
    | _,_ =>
      let ty := if a.ty == b.ty then "two " ++ a.ty ++ " values" else a.ty ++ " with " ++ b.ty
      failL l ("attempt to compare " ++ ty) ["[C]: in metamethod '" ++ metam ++ "'"]
  return ord == some .lt || (metam == "le" && ord == some .eq)

def metaOp (op : String) :=
  match op with
  | "+" => "add" | "-" => "sub" | "/" => "div" | "//" => "idiv" | "*" => "mul" | "%" => "mod"
  | "^" => "pow" | "|" => "bor" | "&" => "band" | "~" => "bxor" | "<<" => "shl" | _ => "shr"

def arith (l : Nat) (op : String) (a b : N) : M V := do
  let x := a.toF
  let y := b.toF
  if op == "+" then return .num (Fblog.LuaNum.op (·+·) (·+·) a b)
  if op == "-" then return .num (Fblog.LuaNum.op (·-·) (·-·) a b)
  if op == "*" then return .num (Fblog.LuaNum.op (·*·) (·*·) a b)
  if op == "/" then return .num (.f (x/y))
  if op == "^" then return .num (.f (Float.pow x y))
  if let (.i i,.i j) := (a,b) then
    if j == 0 then return ← failL l (if op == "%" then "attempt to perform 'n%0'" else "attempt to divide by zero")
    let q := if j < 0 then (-i)/(-j) else i/j
    return vi (Fblog.LuaNum.signed (if op == "%" then i-q*j else q))
  return .num (.f (if op == "%" then x - (x/y).floor*y else (x/y).floor))

def bits (i : Int) := UInt64.ofNat ((i % Fblog.LuaNum.modulus).toNat)
def asI (u : UInt64) := vi (Fblog.LuaNum.signed u.toNat)
def shift (u : UInt64) (n : Int) :=
  if n.natAbs ≥ 64 then 0 else if n < 0 then u >>> (UInt64.ofNat n.natAbs) else u <<< (UInt64.ofNat n.toNat)

def intForBits (l : Nat) (metam : String) (v : V) (e : E) : M Int := do
  if let .num n := v then
    if let some i := Fblog.LuaNum.integer? n then return i
    let site ← describe e
    return ← failL l ("number has no integer representation" ++ site.note) ["[C]: in metamethod '" ++ metam ++ "'"]
  typeFail l "perform bitwise operation on" metam v e

def binary (l : Nat) (op : String) (lhs rhs : E) (a b : V) : M V := do
  if op == "==" then return .bool (a.same b)
  if op == "~=" then return .bool (!a.same b)
  if op == "<" then return .bool (← order l "lt" a b)
  if op == ">" then return .bool (← order l "lt" b a)
  if op == "<=" then return .bool (← order l "le" a b)
  if op == ">=" then return .bool (← order l "le" b a)
  if op == ".." then
    let some x := a.asBytes | typeFail l "concatenate" "concat" a lhs
    let some y := b.asBytes | typeFail l "concatenate" "concat" b rhs
    return .str (x ++ y)
  let metam := metaOp op
  if ["|","&","~","<<",">>"].contains op then
    let i ← intForBits l metam a lhs
    let j ← intForBits l metam b rhs
    let u := bits i
    let v := bits j
    return asI (match op with
      | "|" => u ||| v | "&" => u &&& v | "~" => u ^^^ v | "<<" => shift u j | _ => shift u (-j))
  let some x := a.asNum | typeFail l "perform arithmetic on" metam a lhs
  let some y := b.asNum | typeFail l "perform arithmetic on" metam b rhs
  arith l op x y

def unary (l : Nat) (op : String) (arg : E) (v : V) : M V := do
  if op == "not" then return .bool (!v.truth)
  if op == "#" then
    match v with
    | .str s => return vi s.size
    | .tbl id => return vi (← tableLen id)
    | _ => return ← typeFail l "get length of" "len" v arg
  if op == "~" then return asI (~~~(bits (← intForBits l "bnot" v arg)))
  let some n := v.asNum | typeFail l "perform arithmetic on" "unm" v arg
  match n with
  | .i i => return vi (Fblog.LuaNum.signed (-i))
  | .f x => return .num (.f (-x))

end Fblog.LuaVM
