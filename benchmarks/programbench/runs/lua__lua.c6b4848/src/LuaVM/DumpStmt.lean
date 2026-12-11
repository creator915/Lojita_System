import LuaVM.Types
import LuaVM.Chunk
import LuaVM.DumpBase
import LuaVM.DumpOps
import LuaVM.DumpExpr
namespace LuaVM.DumpStmt
open LuaVM.Types LuaVM.Chunk LuaVM.DumpBase LuaVM.DumpOps LuaVM.DumpExpr

inductive Target where
  | reg (r : Nat)
  | up (u : Nat)
  | upField (u k : Nat)
  | tab (r : Nat) (k : Key)
  deriving Inhabited

def address (g : Gen) (x : Node) (base : Nat) (save : Bool) : C (Target × Nat) := do
  match x with
  | .atLine l a => atSource l; address g a base save
  | .var name =>
    match ← resolve name with
    | .reg r => return (.reg r,base)
    | .up u => return (.up u,base)
    | .global _ =>
      if !save then
        if let some k ← shortKey name then
          if let some r ← lookupReg "_ENV" then return (.tab r (.field k),base)
          return (.upField (← upIndex "_ENV") k,base)
      readEnv base
      let (key,n) ← evalKey g (.str name) (base+1)
      return (.tab base key,n)
  | .index t k =>
    if !save then
      if let (.var nm,.str field) := (t,k) then
        if let .up u ← resolve nm then
          if let some ki ← shortKey field then return (.upField u ki,base)
    let (r,n) ← if save then do
        g.expr t base base
        pure (base,base+1)
      else operand g t base
    let (key,next) ← evalKey g k n save
    return (.tab r key,next)
  | _ => throw "invalid assignment target"

def storeVal (target : Target) (v k : Nat) : C Unit := do
  match target with
  | .reg r => move r v
  | .up u => ins 10 v u 0
  | .upField u ki => ins 15 u ki v k
  | .tab r key => tableSet r key v k

def assign (g : Gen) (ls rs : List Node) : C Unit := do
  let a ← active
  if let ([l],[x]) := (ls,rs) then
    let (t,b) ← address g l a false
    match t with
    | .reg r => g.expr x r b
    | .up _ => let (v,_) ← operand g x b; storeVal t v 0
    | _ => let (v,k) ← valueRK g x b; storeVal t v k
  else
    let mut next := a
    let mut ts := []
    for l in ls do
      let (t,n) ← address g l next true
      next := n
      ts := t :: ts
    adjust g rs next ts.length
    for (t,i) in ts.zipIdx do storeVal t (next+ts.length-1-i) 0

def returns (g : Gen) (xs : List Node) : C Unit := do
  let base ← active
  match xs with
  | [] => ins 71 base 1 0
  | [x] =>
    if isCall x && !(← get).locals.any (·.toClose) then
      g.many x base none true
      ins 70 base 0 0
    else if expands x then
      g.many x base none false
      ins 70 base 0 0
    else
      let (r,_) ← operand g x base
      ins 72 r 2 0
  | _ =>
    let dyn ← openList g xs base
    ins 70 base (if dyn then 0 else xs.length+1) 0

def noElse : Node → Bool
  | .block [] => true
  | _ => false

def conditional (g : Gen) (bs : List (Node × Node)) (alt : Node) : C Unit := do
  let mut doneAt := []
  let n := bs.length
  for ((t,body),i) in bs.zipIdx do
    condNext g t (← active) false
    let j ← jumpSlot
    inScope (bodyWith g body)
    if i+1 < n || !noElse alt then doneAt := (← jumpSlot)::doneAt
    fixJump j (← pc)
  inScope (bodyWith g alt)
  for j in doneAt do fixJump j (← pc)

def whileLoop (g : Gen) (test body : Node) : C Unit := do
  let start ← pc
  let a ← active
  condNext g test a false
  let j ← jumpSlot
  pushLoop a
  inScope (bodyWith g body)
  goToPC start
  fixJump j (← pc)
  popLoop

def repeatLoop (g : Gen) (body test : Node) : C Unit := do
  let a ← active
  let start ← pc
  pushLoop a
  startLabels
  bodyWith g body
  if (← get).locals.any (fun l => l.reg >= a && (l.captured || l.toClose)) then
    condNext g test (← active) true
    let j ← jumpSlot
    closeFrom a
    goToPC start
    fixJump j (← pc)
    leave a
  else
    condNext g test (← active) false
    goToPC start
    leave a false
  finishLabels false
  popLoop

def loopWord (o a offset : Nat) : C Nat := do
  if offset >= 131072 then throw "for-loop body too large"
  return abx o a offset

def numericLoop (g : Gen) (name : String) (lo hi step body : Node) : C Unit := do
  let a ← active
  g.expr lo a a
  g.expr hi (a+1) (a+1)
  g.expr step (a+2) (a+2)
  let prep ← pc
  for _ in [0:2] do enterLocal "(for state)" prep
  emit (abx 74 a 0)
  let first ← pc
  enterLocal name first
  pushLoop a
  inScope (bodyWith g body)
  leave (a+2)
  let back ← pc
  emit (← loopWord 73 a (back+1-first))
  patch prep (← loopWord 74 a (back-first))
  leave a
  popLoop

def genericLoop (g : Gen) (names : List String) (xs : List Node) (body : Node) : C Unit := do
  if names.isEmpty then throw "missing iterator variable"
  let a ← active
  adjust g xs a 4
  touch (a+6)
  let prep ← pc
  enterLocal "(for state)" prep
  enterLocal "(for state)" prep
  enterLocal "(for state)" prep true
  emit (abx 75 a 0)
  let first ← pc
  for x in names do enterLocal x first
  pushLoop a
  inScope (bodyWith g body)
  leave (a+3)
  let target ← pc
  patch prep (← loopWord 75 a (target-first))
  ins 76 a 0 names.length
  let back ← pc
  emit (← loopWord 77 a (back+1-first))
  leave a
  popLoop

def stmtStep (g : Gen) (node : Node) : C Unit := do
  match node with
  | .atLine l x => atSource l; g.stmt x
  | .block xs => inScope (xs.forM g.stmt)
  | .assign ls rs => assign g ls rs
  | .localBind ns xs =>
    adjust g xs (← active) ns.length
    let start ← pc
    for name in ns do enterLocal name start
  | .localFun name f =>
    let r ← active
    let start ← pc
    let i := (← get).p.locInfo.size
    enterLocal name start
    g.expr f r (r+1)
    let after ← pc
    modify fun s => {s with p.locInfo := s.p.locInfo.setIfInBounds i (name,after,0)}
  | .ret xs => returns g xs
  | .call .. | .method .. => multiStep g node (← active) (some 0) false
  | .ite bs other => conditional g bs other
  | .whileDo t b => whileLoop g t b
  | .repeatDo b t => repeatLoop g b t
  | .forNum x lo hi step b => numericLoop g x lo hi step b
  | .forIn ns xs b => genericLoop g ns xs b
  | .breakDo => breakLoop
  | .jump label => addMark label true
  | .label label => addMark label false
  | _ => throw "expression in statement position"

end LuaVM.DumpStmt
