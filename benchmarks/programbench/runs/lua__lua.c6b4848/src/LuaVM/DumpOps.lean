import LuaVM.Types
import LuaVM.Number
import LuaVM.Chunk
import LuaVM.DumpBase
namespace LuaVM.DumpOps
open LuaVM.Types LuaVM.Chunk LuaVM.DumpBase

def opList := #["+","-","*","%","^","/","//","&","|","~","<<",">>"]

def asFloat : Val → Option Float
  | .int n => some (intFloat n)
  | .float f => some f
  | _ => none

def asInt : Val → Option Int
  | .int n => some n
  | .float f => exactInt? f
  | _ => none

def bits (i : Int) := (i % 18446744073709551616).toNat

def shift (n : Nat) (amount : Int) : Int :=
  if amount.natAbs >= 64 then 0
  else wrapInt (Int.ofNat (if amount < 0 then n >>> amount.natAbs else n <<< amount.toNat))

def foldNum (o : String) (a b : Val) : Option Val := do
  if ["&","|","~","<<",">>"].contains o then
    let x ← asInt a
    let y ← asInt b
    let u := bits x
    let v := bits y
    return .int (if o=="<<" then shift u y else if o==">>" then shift u (-y)
      else wrapInt (Int.ofNat (if o=="&" then u &&& v else if o=="|" then u ||| v else u ^^^ v)))
  if let (.int x,.int y) := (a,b) then
    if o == "+" then return .int (wrapInt (x+y))
    if o == "-" then return .int (wrapInt (x-y))
    if o == "*" then return .int (wrapInt (x*y))
    if o == "//" || o == "%" then
      if y==0 then none else
        let q := if y<0 then (-x)/(-y) else x/y
        return .int (wrapInt (if o=="//" then q else x-q*y))
  let x ← asFloat a
  let y ← asFloat b
  let z ← match o with
    | "+" => some (x+y) | "-" => some (x-y) | "*" => some (x*y)
    | "/" => if y==0 then none else some (x/y)
    | "^" => some (Float.pow x y)
    | "//" => if y==0 then none else some ((x/y).floor)
    | _ => none
  if z.isNaN || z==0 then none else some (.float z)

def literal? : Node → Option Val
  | .nilLit => some .nil
  | .boolLit b => some (.bool b)
  | .num t => number? t
  | .str s => some (.str s)
  | .one x | .atLine _ x => literal? x
  | .unary o x => do
    let v ← literal? x
    if o=="not" then return .bool (!v.truth)
    if o=="~" then return .int (wrapInt (-(← asInt v)-1))
    if o != "-" then none else
      match v with
      | .int n => some (.int (wrapInt (-n)))
      | .float f => if f != 0 && !f.isNaN then some (.float (-f)) else none
      | _ => none
  | .binary o x y => do foldNum o (← literal? x) (← literal? y)
  | _ => none

def comparison (o : String) := ["==","~=","<","<=",">",">="].contains o

def flipped : String → String
  | "<" => ">" | ">" => "<" | "<=" => ">=" | ">=" => "<=" | o => o

def flag (b : Bool) : Nat := if b then 1 else 0

-- Emit a test that executes the following instruction exactly for the requested sense.
def compareNext (g : Gen) (op : String) (x y : Node) (base : Nat) (sense : Bool) : C Unit := do
  let k := flag (if op=="~=" then !sense else sense)
  let o := if op=="~=" then "==" else op
  let useLiteral (v : Val) (rhs : Node) (cmp : String) : C Bool := do
    if let some i := (asInt v).bind imm? then
      let (r,_) ← operand g rhs base
      let code := if cmp=="==" then 61 else if cmp=="<" then 62 else if cmp=="<=" then 63
        else if cmp==">" then 64 else 65
      ins code r i (match v with | .float _ => 1 | _ => 0) k
      return true
    if cmp=="==" then
      let (r,_) ← operand g rhs base
      let i ← kIndex v
      if i < 256 then ins 60 r i 0 k
      else
        let t := if r==base then base+1 else base
        loadValue t v
        ins 57 r t 0 k
      return true
    return false
  if let some v := literal? y then
    if ← useLiteral v x o then return
  if let some v := literal? x then
    if ← useLiteral v y (flipped o) then return
  let (l,n) ← operand g x base
  let (r,_) ← operand g y n
  match o with
  | "==" => ins 57 l r 0 k
  | "<" => ins 58 l r 0 k
  | "<=" => ins 59 l r 0 k
  | ">" => ins 58 r l 0 k
  | ">=" => ins 59 r l 0 k
  | _ => throw "bad comparison"

def condNext (g : Gen) (test : Node) (base : Nat) (sense : Bool) : C Unit := do
  match test with
  | .atLine l x => atSource l; condNext g x base sense
  | .one x => condNext g x base sense
  | .unary "not" x => condNext g x base (!sense)
  | .binary o x y =>
    if comparison o then compareNext g o x y base sense
    else
      let (r,_) ← operand g test base
      ins 66 r 0 0 (flag sense)
  | _ =>
    let (r,_) ← operand g test base
    ins 66 r 0 0 (flag sense)

-- K/immediate instructions are followed by the real metamethod instruction.
-- Its operands describe the original expression even when the fast path commutes
-- operands or represents subtraction as addition of a negative immediate.
def arithmetic (g : Gen) (o : Nat) (x y : Node) (dst base : Nat) : C Unit := do
  let attempt (v : Val) (other : Node) (swap : Bool) : C Bool := do
    if (asFloat v).isNone then return false
    if let .int z := v then
      if let some i := imm? z then
        let fast := if o==0 then some (21,i)
          else if o==1 && !swap then (imm? (-z)).map (21,·)
          else if o==10 && swap then some (32,i)
          else if o==10 then (imm? (-z)).map (33,·)
          else if o==11 && !swap then some (33,i)
          else none
        if let some (code,arg) := fast then
          let (r,_) ← operand g other base
          ins code dst r arg
          ins 47 r i (6+o) (flag swap)
          return true
    if o>=10 || (swap && ![0,2,7,8,9].contains o) then return false
    let (r,n) ← operand g other base
    let i ← kIndex v
    if i < 256 then
      ins (22+o) dst r i
      ins 48 r i (6+o) (flag swap)
    else
      loadValue n v
      let (a,b) := if swap then (n,r) else (r,n)
      ins (34+o) dst a b
      ins 46 a b (6+o)
    return true
  if let some v := literal? y then
    if ← attempt v x false then return
  if let some v := literal? x then
    if ← attempt v y true then return
  let (l,n) ← operand g x base
  let (r,_) ← operand g y n
  ins (34+o) dst l r
  ins 46 l r (6+o)

inductive Key where
  | reg (r : Nat)
  | index (n : Nat)
  | field (k : Nat)
  deriving Inhabited

def evalKey (g : Gen) (x : Node) (base : Nat) (snapshot := false) : C (Key × Nat) := do
  match literal? x with
  | some (.str s) =>
    if let some k ← shortKey s then return (.field k,base)
  | some (.int i) => if 0 <= i && i <= 255 then return (.index i.toNat,base)
  | _ => pure ()
  if snapshot then
    g.expr x base base
    return (.reg base,base+1)
  let (r,n) ← operand g x base
  return (.reg r,n)

def tableGet (dst tab : Nat) : Key → C Unit
  | .reg r => ins 12 dst tab r
  | .index i => ins 13 dst tab i
  | .field k => ins 14 dst tab k

def tableSet (tab : Nat) (key : Key) (value : Nat) (isK : Nat) : C Unit := do
  match key with
  | .reg r => ins 16 tab r value isK
  | .index i => ins 17 tab i value isK
  | .field k => ins 18 tab k value isK

def indexExp (g : Gen) (tab key : Node) (dst base : Nat) : C Unit := do
  if let (.var name,.str field) := (tab,key) then
    if let .up u ← resolve name then
      if let some k ← shortKey field then ins 11 dst u k; return
  let (r,n) ← operand g tab base
  let (k,_) ← evalKey g key n
  tableGet dst r k

def valueRK (g : Gen) (x : Node) (base : Nat) : C (Nat × Nat) := do
  if let some v := literal? x then
    let k ← kIndex v
    if k < 256 then return (k,1)
  let (r,_) ← operand g x base
  return (r,0)

end LuaVM.DumpOps
