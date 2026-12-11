import LuaVM.Types
import LuaVM.Chunk
import LuaVM.DumpBase
import LuaVM.DumpOps
namespace LuaVM.DumpExpr
open LuaVM.Types LuaVM.Chunk LuaVM.DumpBase LuaVM.DumpOps

def expands : Node → Bool
  | .call .. | .method .. | .dots => true
  | .atLine _ x => expands x
  | _ => false

def isCall : Node → Bool
  | .call .. | .method .. => true
  | .atLine _ x => isCall x
  | _ => false

-- Evaluate an expression list at consecutive registers. Only a syntactically
-- open last expression supplies a dynamic top; parentheses always force one.
def openList (g : Gen) (xs : List Node) (base : Nat) : C Bool := do
  let len := xs.length
  for (x,i) in xs.zipIdx do
    if i+1 == len && expands x then
      g.many x (base+i) none false
      return true
    g.expr x (base+i) (base+i)
  return false

def nilRange (base count : Nat) : C Unit := do
  if count != 0 then
    touch (base+count)
    ins 8 base (count-1) 0

def adjust (g : Gen) (xs : List Node) (base want : Nat) : C Unit := do
  let len := xs.length
  for (x,i) in xs.zipIdx do
    if i+1 == len && expands x then
      g.many x (base+i) (some (want-i)) false
      return
    g.expr x (base+i) (base+i)
  nilRange (base+len) (want-len)

def prepSelf (g : Gen) (obj : Node) (name : String) (base : Nat) : C Unit := do
  let (r,_) ← operand g obj base
  touch (base+2)
  if let some k ← shortKey name then ins 20 base r k 1
  else
    move (base+1) r
    loadValue base (.str name)
    ins 12 base (base+1) base

def multiStep (g : Gen) (node : Node) (base : Nat) (want : Option Nat) (tailCall : Bool) : C Unit := do
  touch (base+max 1 (want.getD 1))
  let c := (want.map (·+1)).getD 0
  if c >= 256 then throw "too many results"
  match node with
  | .atLine l x => atSource l; g.many x base want tailCall
  | .dots =>
    let s ← get
    if s.p.flags==0 then throw "vararg expression outside a variadic function"
    ins 80 base s.p.params c
  | .call fn args =>
    g.expr fn base base
    let dyn ← openList g args (base+1)
    ins (if tailCall then 69 else 68) base (if dyn then 0 else args.length+1) c
  | .method obj name args =>
    prepSelf g obj name base
    let dyn ← openList g args (base+2)
    ins (if tailCall then 69 else 68) base (if dyn then 0 else args.length+2) c
  | _ => throw "expression does not produce multiple results"

def concatParts : Node → List Node
  | .binary ".." x y => x :: concatParts y
  | x => [x]

def setList (base n offset : Nat) : C Unit := do
  let high := offset/1024
  if high >= 33554432 then throw "table constructor too large"
  emit (78 + 128*base + (if high==0 then 0 else 32768) + 65536*n + 4194304*(offset%1024))
  if high != 0 then emit (84+128*high)

def tableExp (g : Gen) (fields : List (Option Node × Node)) (dst base : Nat) : C Unit := do
  touch (base+1)
  ins 19 base 0 0
  emit 84
  let mut stored := 0
  let mut pending := 0
  let len := fields.length
  for ((key,x),i) in fields.zipIdx do
    let tmp := base+1+pending
    if let some k := key then
      let (keyArg,next) ← evalKey g k tmp
      let (val,isK) ← valueRK g x next
      tableSet base keyArg val isK
    else if i+1 == len && expands x then
      g.many x tmp none false
      setList base 0 stored
      pending := 0
    else
      g.expr x tmp tmp
      pending := pending+1
      if pending == 50 then
        setList base pending stored
        stored := stored+pending
        pending := 0
  if pending != 0 then setList base pending stored
  move dst base

def binaryExp (g : Gen) (o : String) (x y : Node) (dst base : Nat) : C Unit := do
  if comparison o then
    compareNext g o x y base true
    let j ← jumpSlot
    ins 6 dst 0 0
    fixJump j (← pc)
    ins 7 dst 0 0
  else if o=="and" || o=="or" then
    let (r,_) ← operand g x base
    if r == dst then ins 66 r 0 0 (flag (o=="or"))
    else ins 67 dst r 0 (flag (o=="or"))
    let j ← jumpSlot
    g.expr y dst base
    fixJump j (← pc)
  else if o==".." then
    let parts := x :: concatParts y
    for (p,i) in parts.zipIdx do g.expr p (base+i) (base+i)
    ins 53 base parts.length 0
    move dst base
  else if let some code := opList.findIdx? (· == o) then
    arithmetic g code x y dst base
  else throw ("unsupported binary operator " ++ o)

def exprStep (g : Gen) (node : Node) (dst base : Nat) : C Unit := do
  touch (dst+1)
  if let .atLine l x := node then atSource l; g.expr x dst base; return
  if let some v := literal? node then loadValue dst v; return
  match node with
  | .var name => readRef (← resolve name) dst base
  | .one x => g.expr x dst base
  | .dots => multiStep g node dst (some 1) false
  | .call .. | .method .. =>
    multiStep g node base (some 1) false
    move dst base
  | .index x k => indexExp g x k dst base
  | .func args variadic body => addChild g args variadic body dst
  | .unary o x =>
    let some j := #["-","~","not","#"].findIdx? (· == o) | throw ("unsupported unary operator " ++ o)
    let (r,_) ← operand g x base
    ins (49+j) dst r 0
  | .binary o x y => binaryExp g o x y dst base
  | .table fields => tableExp g fields dst base
  | .num t => throw ("unrecognized numeral " ++ t)
  | _ => throw "statement in expression position"

end LuaVM.DumpExpr
