import Hush.Types
import Hush.Runtime
import Hush.Number
import LojitaCtx.Posix.Types
namespace Hush.Ops
open Hush.Types Hush.Runtime

mutual
def uses : Node → List String
  | .mk tag name _ ns => (if tag == "id" || tag == "var" then [name] else []) ++ usesNodes ns
def usesNodes : List Node → List String
  | [] => []
  | n::ns => uses n ++ usesNodes ns
end

def same : Nat → St → Val → Val → Bool
  | 0, _, _, _ => false
  | n+1, s, a, b =>
    match a,b with
    | .nil,.nil => true
    | .bool x,.bool y => x == y
    | .int x,.int y => x == y
    | .float x,.float y => x == y
    | .byte x,.byte y => x == y
    | .str x,.str y => Hush.Runtime.b x == Hush.Runtime.b y
    | .native x,.native y => (x.splitOn "\x00").head? == (y.splitOn "\x00").head?
    | .closure f env, .closure g env' => f.pos == g.pos && f.val == g.val && (env == env' || (uses (f.atN 1)).all fun key =>
        if (f.atN 0).kids.any (fun k => k.val == key) then true else
        let left := env.lookup key
        let right := env'.lookup key
        left == right || same n s ((left.bind fun i => s.cells[i]?).getD .nil) ((right.bind fun i => s.cells[i]?).getD .nil))
    | .arr x,.arr y =>
      let xs := (obj s x).items
      let ys := (obj s y).items
      x == y || (xs.length == ys.length && (xs.zip ys).all fun (v,w) => same n s v w)
    | .dict x,.dict y =>
      let xs := (obj s x).fields
      let ys := (obj s y).fields
      x == y || (xs.length == ys.length && xs.all fun (k,v) => ((ys.lookup k).map (same n s v)).getD false)
    | .iter x _,.iter y _ => x == y
    | .bound ..,.bound .. => true
    | .error m x,.error l y => m == l && same n s x y
    | _,_ => false

def checkedInt (p : Pos) (i : Int) : R Val :=
  if i < -(2^63 : Int) || i ≥ (2^63 : Int) then failAt p "integer overflow" else pure (.int i)

def unary (op : String) (p arg : Pos) (v : Val) : R Val :=
  if op == "not" then match v with | .bool b => pure (.bool (!b)) | _ => typeErr arg v "bool"
  else match v with
    | .int x => checkedInt p (-x)
    | .float x => pure (.float (-x))
    | _ => typeErr arg v "int or float"

def compareResult (op : String) (lt eq gt : Bool) : Val :=
  .bool (match op with | "<" => lt | ">" => gt | "<=" => lt || eq | _ => gt || eq)

def floatMod (a b : Float) : Float := Id.run do
  if a.isNaN || b.isNaN || a.isInf || b == 0 then return 0.0/0.0
  if b.isInf then return a
  let pair := fun (v : Float) =>
    let bits := v.toBits.toNat % 2^63
    let e := bits / 2^52
    Hush.Number.scaled 2 ((if e == 0 then 0 else 2^52) + bits % 2^52) 1 (Int.ofNat (max 1 e) - 1075)
  let (m,n) := pair a
  let (u,v) := pair b
  let r := Hush.Number.ratioBits ((m*v) % (n*u)) (n*v)
  return Float.ofBits (UInt64.ofNat (a.toBits.toNat / 2^63 * 2^63 + r))

def binary (op : String) (p l r : Pos) (a b : Val) : R Val := do
  if op == "==" || op == "!=" then
    let v := same 64 (← get) a b
    return .bool (if op == "==" then v else !v)
  if op == "and" || op == "or" then
    let .bool x := a | typeErr l a "bool"
    let .bool y := b | typeErr r b "bool"
    return .bool (if op == "and" then x && y else x || y)
  if op == "++" then
    let .str x := a | typeErr l a "string"
    let .str y := b | typeErr r b "string"
    return .str (unb (Hush.Runtime.b x ++ Hush.Runtime.b y))
  let cmp := ["<", ">", "<=", ">="].contains op
  match a with
  | .int x =>
    let .int y := b | typeErr r b "int"
    if cmp then return compareResult op (x < y) (x == y) (x > y)
    if (op == "/" || op == "%") && (y == 0 || (x == -(2^63) && y == -1)) then failAt p "division by zero"
    else checkedInt p (match op with | "+" => x+y | "-" => x-y | "*" => x*y | "/" => x.tdiv y | _ => x.tmod y)
  | .float x =>
    let .float y := b | typeErr r b "float"
    if cmp then return compareResult op (x.isNaN || x < y) (x == y) (!x.isNaN && (y.isNaN || x > y))
    return .float (match op with | "+" => x+y | "-" => x-y | "*" => x*y | "/" => x/y | _ => floatMod x y)
  | .str x =>
    unless cmp do typeErr l a "int or float"
    let .str y := b | typeErr r b "string"
    return compareResult op (x < y) (x == y) (x > y)
  | .byte x =>
    unless cmp do typeErr l a "int or float"
    let .byte y := b | typeErr r b "char"
    return compareResult op (x < y) (x == y) (x > y)
  | _ => typeErr l a (if cmp then "int, float, byte or string" else "int or float")

def bounds {α : Type} (p : Pos) (k : Val) : R α := do
  failAt p ("index (" ++ render (← get) k true ++ ") out of bounds")

def nameOfKey (s : St) : Val → String
  | .str k => if k.startsWith "\x00" then "\x00str:" ++ k else k
  | v => "\x00key:" ++ typeName v ++ ":" ++ render s v true

def getIndex (p kpos : Pos) (v k : Val) : R Val := do
  let s ← get
  match v with
  | .str txt =>
    let .int j := k | typeErr kpos k "int"
    if j < 0 then bounds kpos k else
      match (b txt)[j.toNat]? with
      | some c => return .byte c
      | none => bounds kpos k
  | .arr i =>
    let .int j := k | typeErr kpos k "int"
    if j < 0 then bounds kpos k else
      match (obj s i).items[j.toNat]? with
      | some w => return w
      | none => bounds kpos k
  | .dict i =>
    match (obj s i).fields.lookup (nameOfKey s k) with
    | some w => return w
    | none => bounds kpos k
  | .error m ctx =>
    match k with
    | .str "context" => return ctx
    | .str "description" => return .str m
    | _ => bounds kpos k
  | _ => typeErr p v "string, array, dict or error"

def setIndex (p kpos : Pos) (v k w : Val) : R Unit := do
  let s ← get
  match v with
  | .arr i =>
    let .int j := k | typeErr kpos k "int"
    let a := obj s i
    if j < 0 || j.toNat ≥ a.items.length then bounds kpos k
    else putObj i {a with items := a.items.set j.toNat w}
  | .dict i =>
    let a := obj s i
    let key := nameOfKey s k
    putObj i {a with fields := a.fields.filter (fun (nm,_) => nm != key) ++ [(key,w)],
                     keys := if key.startsWith "\x00" then (key,k)::a.keys.filter (fun e => e.1 != key) else a.keys}
  | .error .. => failAt kpos ("attempt to assign field (" ++ render s k true ++ "), which is readonly")
  | _ => typeErr p v "array, dict or error"

def cond (p : Pos) (v : Val) : R Bool := do
  let .bool x := v | failAt p ("condition (" ++ render (← get) v true ++ ") is not a boolean")
  return x

def asAtom (p : Pos) (v : Val) : R String := do
  match v with
  | .nil => return ""
  | .str t => return t
  | .bool _ | .int _ | .float _ | .byte _ => return render (← get) v
  | _ => typeErr p v "nil, bool, int, float, byte or string"

def asWords (p : Pos) (v : Val) : R (List String) := do
  match v with
  | .arr i => (obj (← get) i).items.mapM (asAtom p)
  | .nil => return []
  | _ => return [← asAtom p v]

end Hush.Ops
