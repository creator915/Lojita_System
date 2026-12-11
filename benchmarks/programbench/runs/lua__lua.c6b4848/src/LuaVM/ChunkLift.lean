import LuaVM.Types
import LuaVM.Number
import LuaVM.Chunk
namespace LuaVM.ChunkLift
open LuaVM.Types LuaVM.Chunk

def lit : Val → Node
  | .int n => .num (toString n)
  | .nan bits => .num ("!bits:" ++ toString bits.toNat)
  | .float f => if f.isInf then .num (if f < 0 then "-1e9999" else "1e9999") else .num (LuaVM.Number.showFloat f)
  | .bool b => .boolLit b
  | .str s => .str s
  | _ => .nilLit

def number (n : Nat) : Node := .num (toString n)
def labelName (pc : Nat) := "pc" ++ toString pc
def jump (pc : Nat) := Node.jump (labelName pc)

def ops := #["+","-","*","%","^","/","//","&","|","~","<<",">>"]

structure Ctx where
  p : Proto
  tag : String
  ups : Array String
  subs : Array Node

def regName (tag : String) (i : Nat) := tag ++ "r" ++ toString i
def Ctx.reg (q : Ctx) (i : Nat) := Node.var (regName q.tag i)
def Ctx.upv (q : Ctx) (i : Nat) := Node.var (q.ups[i]?.getD "_ENV")
def Ctx.k (q : Ctx) (i : Nat) := lit (q.p.consts[i]?.getD .nil)
def Ctx.regs (q : Ctx) (lo n : Nat) := (List.range n).map fun i => q.reg (lo+i)
def Ctx.seqArgs (q : Ctx) (pc first count : Nat) : List Node :=
  if count != 0 then q.regs first (count-1)
  else
    let prev := ra (q.p.code[pc-1]?.getD 0)
    q.regs first (prev-first) ++ [.call (.var "!unpack") [.var (q.tag ++ "!open")]]
def signed (n : Nat) (bias : Nat) := Int.ofNat n - Int.ofNat bias

def translate (q : Ctx) (pc w : Nat) : Node := Id.run do
  let o := op w
  let a := ra w
  let b := rb w
  let c := rc w
  let k := rk w != 0
  let r := q.reg
  let lhs := r a
  let assign (rhs : Node) := Node.assign [lhs] [rhs]
  let argC := if k then q.k c else r c
  let iC := Node.num (toString (signed c 127))
  let iB := Node.num (toString (signed b 127))
  let nop := Node.block []
  let test (cond : Node) (yes no : Node) := Node.ite [(cond, yes)] no
  let check (cond : Node) := if k then test cond nop (jump (pc+2)) else test cond (jump (pc+2)) nop
  if o == 0 then return assign (r b)
  if o == 1 || o == 2 then return assign (.num (toString (signed (bx w) 65535) ++ (if o == 2 then ".0" else "")))
  if o == 3 then return assign (q.k (bx w))
  if o == 4 then return assign (q.k ((q.p.code[pc+1]?.getD 0)/128))
  if o == 5 || o == 7 then return assign (.boolLit (o==7))
  if o == 6 then return .block [assign (.boolLit false),jump (pc+2)]
  if o == 8 then return .assign (q.regs a (b+1)) []
  if o == 9 then return assign (q.upv b)
  if o == 10 then return .assign [q.upv b] [lhs]
  if o == 11 then return assign (.index (q.upv b) (q.k c))
  if o >= 12 && o <= 14 then return assign (.index (r b) (if o==12 then r c else if o==13 then number c else q.k c))
  if o == 15 then return .assign [.index (q.upv a) (q.k b)] [argC]
  if o >= 16 && o <= 18 then return .assign [.index lhs (if o==16 then r b else if o==17 then number b else q.k b)] [argC]
  if o == 19 then return assign (.table [])
  if o == 20 then return .assign [lhs,r (a+1)] [.index (r b) (q.k c),r b]
  if o == 21 then return assign (.binary "+" (r b) iC)
  if o >= 22 && o <= 31 then return assign (.binary (ops[o-22]?.getD "+") (r b) (q.k c))
  if o == 32 then return assign (.binary "<<" iC (r b))
  if o == 33 then return assign (.binary ">>" (r b) iC)
  if o >= 34 && o <= 45 then return assign (.binary (ops[o-34]?.getD "+") (r b) (r c))
  if o >= 49 && o <= 52 then return assign (.unary (#["-","~","not","#"][o-49]?.getD "-") (r b))
  if o == 53 then return assign ((q.regs a (b-1)).foldr (Node.binary "..") (r (a+b-1)))
  if o == 56 then return jump ((Int.ofNat (pc+1) + signed (w/128) 16777215).toNat)
  if o >= 57 && o <= 59 then return check (.binary (#["==","<","<="][o-57]?.getD "==") lhs (r b))
  if o == 60 then return check (.binary "==" lhs (q.k b))
  if o >= 61 && o <= 65 then return check (.binary (#["==","<","<=",">",">="][o-61]?.getD "==") lhs iB)
  if o == 66 then return check lhs
  if o == 67 then return if k then test (r b) (assign (r b)) (jump (pc+2)) else test (r b) (jump (pc+2)) (assign (r b))
  if o == 68 || o == 69 || o == 80 then
    let expr := if o == 80 then Node.dots else Node.call lhs (q.seqArgs pc (a+1) b)
    if o == 69 then return .ret [expr]
    if c == 0 then return .assign [.var (q.tag ++ "!open")] [.call (.var "!pack") [expr]]
    if c == 1 then return if o==80 then nop else expr
    return .assign (q.regs a (c-1)) [expr]
  if o == 70 then return .ret (q.seqArgs pc a b)
  if o == 71 then return .ret []
  if o == 72 then return .ret [lhs]
  if o == 73 || o == 74 then
    let step := Node.var (regName q.tag a ++ "!step")
    let idx := r (a+2)
    let bound := r (a+1)
    let good := Node.binary "or" (.binary "and" (.binary ">" step (number 0)) (.binary "<=" idx bound))
      (.binary "and" (.binary "<=" step (number 0)) (.binary ">=" idx bound))
    if o == 73 then return .block [.assign [idx] [.binary "+" idx step],test good (jump (pc+1-bx w)) nop]
    return .block [.assign [step,idx] [idx,lhs],test good nop (jump (pc+2+bx w))]
  if o == 75 then return .block [.assign [r (a+3)] [r (a+2)],jump (pc+1+bx w)]
  if o == 76 then return .assign (q.regs (a+3) c) [.call lhs [r (a+1),r (a+3)]]
  if o == 77 then return test (.binary "~=" (r (a+3)) .nilLit) (jump (pc+1-bx w)) nop
  if o == 78 then
    let n := b%64
    let offset := (w/4194304) + (if k then ((q.p.code[pc+1]?.getD 0)/128)*1024 else 0)
    return .call (.var "!setlist") ([lhs,number offset] ++ q.seqArgs pc (a+1) (if n==0 then 0 else n+1))
  if o == 79 then return assign (q.subs[bx w]?.getD .nilLit)
  if o == 81 then return assign (.index (r b) argC)
  if o == 83 && q.p.flags%4==2 then return .assign [r q.p.params] [.call (.var "!pack") [.dots]]
  return nop

def regList (tag : String) (lo count : Nat) := (List.range count).map (fun i => regName tag (lo+i))

def liftFn : Nat → Proto → String → Array String → Node
  | 0, _, _, _ => .func [] false (.block [])
  | fuel+1, p, tag, ups => Id.run do
    let subs := (p.subs.toList.zipIdx.map (fun (sub,i) => liftFn fuel sub (tag ++ "." ++ toString i)
      (sub.ups.map (fun u => if u.parentLocal != 0 then regName tag u.index else ups[u.index]?.getD "_ENV")))).toArray
    let ctx : Ctx := ⟨p,tag,ups,subs⟩
    let mut stmts := #[]
    let mut line := Int.ofNat p.startLine
    for (w,pc) in p.code.toList.zipIdx do
      let d := p.lineInfo[pc]?.getD 0
      line := if d == 128 then Int.ofNat (((p.absInfo.toList.lookup pc).getD line.toNat)) else line + (if d < 128 then Int.ofNat d else Int.ofNat d - 256)
      stmts := (stmts.push (.label (labelName pc))).push (.atLine line.toNat (translate ctx pc w))
    let steps := p.code.toList.filterMap (fun w => if op w == 74 then some (regName tag (ra w) ++ "!step") else none)
    let locals := regList tag p.params (p.maxStack - p.params) ++ steps ++ [tag ++ "!open"]
    return .atLine p.startLine (.func (regList tag 0 p.params) (p.flags%4 != 0) (.block (.localBind locals [] :: stmts.toList)))

def bindEnv (env : Env) (name : String) (v : Val) : M Env := do
  let s ← get
  set {s with cells := s.cells.push v}
  return (name,s.cells.size)::env

def loadBin (shortName : String → String) (sourceName data : String) (env : Val) : M (Except String Val) := do
  match read data with
  | .error msg => return .error (sourceName ++ ": bad binary format (" ++ msg ++ ")")
  | .ok p =>
    let ups := (List.range p.ups.size).map (fun i => "!up" ++ toString i)
    let mut ctx := []
    for (name,i) in ups.zipIdx do ctx ← bindEnv ctx name (if i==0 then env else .nil)
    for n in ["pack","unpack","setlist"] do ctx ← bindEnv ctx ("!" ++ n) (.native ("(chunk." ++ n ++ ")"))
    let .atLine first (.func params variadic body) := liftFn 201 p "!b" ups.toArray | return .error "bad binary function"
    let src := if p.source == "" then "?" else shortName p.source
    return .ok (← makeFn {params, variadic, body, source := src, env := ctx, line := first, chunk := first == 0})

def helper (name : String) (args : List Val) : M (List Val) := do
  if name == "(chunk.pack)" then
    let t ← allocTab [] args.length
    for (v,i) in args.zipIdx do rawSet t (.int (Int.ofNat (i+1))) v
    rawSet t (.str "n") (.int (Int.ofNat args.length))
    return [t]
  if name == "(chunk.unpack)" || name == "(chunk.unpackVar)" then
    let t := args.headD Val.nil
    let .int n ← rawGet t (.str "n") | failLua "vararg table has no proper 'n'"
    if n < 0 then failLua "vararg table has no proper 'n'"
    if n > 1000000 then failLua "too many results to unpack"
    (List.range n.toNat).mapM (fun i => rawGet t (.int (Int.ofNat (i+1))))
  else
    let t := args.headD Val.nil
    let .int start := args[1]?.getD Val.nil | return []
    for (v,i) in (args.drop 2).zipIdx do rawSet t (.int (start+Int.ofNat i+1)) v
    return []

end LuaVM.ChunkLift
