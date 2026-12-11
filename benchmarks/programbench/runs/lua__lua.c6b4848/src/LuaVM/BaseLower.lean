import LuaVM.Types
namespace LuaVM.BaseLower

open LuaVM.Types

-- Coroutine-only lowering. A Lua call returns a request carrying its callee,
-- arguments and lexical continuation. The resumer drives these requests;
-- it never has to replay a statement or roll back a side effect.
abbrev Build := StateM Nat
abbrev Emitter := Node → (Node → Build Node) → Build Node

def fresh : Build String := do
  let n ← get
  set (n+1)
  return "(co." ++ toString n ++ ")"

def seqNode (a b : Node) : Node := .block [a,b]
def jumpTo (k : String) : Node := .ret [.var "(co.jump)", .var k]
def thunk (n : Node) : Node := .func [] false n

def saveOne (x : Node) (k : Node → Build Node) : Build Node := do
  let a ← fresh
  return seqNode (.localBind [a] [x]) (← k (.var a))

def joinAt (after : Node) (body : String → Build Node) : Build Node := do
  let dst ← fresh
  return seqNode (.localBind [dst] [thunk after]) (← body dst)

def listE (emit : Emitter) : List Node → (List Node → Build Node) → Build Node
  | [], k => k []
  | [x], k => emit x fun v => k [v]
  | x::y::xs, k => emit x fun v => saveOne v fun saved =>
    listE emit (y::xs) fun rest => k (saved :: rest)

def fieldsE (emit : Emitter) :
    List (Option Node × Node) → (List (Option Node × Node) → Build Node) → Build Node
  | [], k => k []
  | [(none,x)], k => emit x fun v => k [(none,v)]
  | (none,x)::xs, k => emit x fun v => saveOne v fun value =>
    fieldsE emit xs fun rest => k ((none,value)::rest)
  | (some key,x)::xs, k => emit key fun kv => saveOne kv fun savedKey =>
    emit x fun v => saveOne v fun savedVal =>
      fieldsE emit xs fun rest => k ((some savedKey,savedVal)::rest)

def callHint : Node → String
  | .var n => "$" ++ n
  | .index _ (.str n) => "field '" ++ n ++ "'"
  | _ => ""

def sendCall (k : Node → Build Node) (hint : String) (fn : Node) (args : List Node) : Build Node := do
  let cont := Node.func [] true (← k .dots)
  return .ret [.call (.var "(co.send)") ([cont,.str hint,fn] ++ args)]

def emitExpr : Nat → Emitter
  | 0, x, k => k x
  | fuel+1, x, k =>
    let emit := emitExpr fuel
    match x with
    | .call fn args => emit fn fun f => saveOne f fun saved =>
      listE emit args fun vs => sendCall k (callHint fn) saved vs
    | .method obj field args => emit obj fun v => saveOne v fun self =>
      saveOne (.index self (.str field)) fun func =>
        listE emit args fun vs => sendCall k ("method '" ++ field ++ "'") func (self::vs)
    | .dots => k (.call (.var "(co.unpack)") [.var "(co.argv)"])
    | .one v => emit v fun value => k (.one value)
    | .unary op v => emit v fun value => k (.unary op value)
    | .index obj key => emit obj fun v => saveOne v fun saved =>
      emit key fun keyV => k (.index saved keyV)
    | .binary op x y => do
      if op == "and" || op == "or" then
        let dst ← fresh
        let arg ← fresh
        let next := Node.func [arg] false (← k (.var arg))
        let pass := fun value => Node.ret [.var "(co.jump)",.var dst,.one value]
        return seqNode (.localBind [dst] [next]) (← emit x fun a => saveOne a fun v => do
          let rhs ← emit y fun b => pure (pass b)
          return if op == "and" then .ite [(v,rhs)] (pass v) else .ite [(v,pass v)] rhs)
      else emit x fun a => saveOne a fun saved => emit y fun b => k (.binary op saved b)
    | .table fs => fieldsE emit fs fun entries => k (.table entries)
    | .atLine l v => do return .atLine l (← emit v k)
    | v => k v

def targetsE (emit : Emitter) : List Node → (List Node → Build Node) → Build Node
  | [], k => k []
  | (.index t key)::xs, k => emit t fun tv => saveOne tv fun obj =>
    emit key fun kv => saveOne kv fun key' =>
      targetsE emit xs fun rest => k (.index obj key' :: rest)
  | x::xs, k => targetsE emit xs fun rest => k (x::rest)

def bodyNodes : Node → List Node
  | .block xs => xs
  | x => [x]

def loopJump (name : String) (work : Node) : Node :=
  seqNode (.localFun name (thunk work)) (jumpTo name)

def stmt : Nat → Node → Node → Option String → Build Node
  | 0, x, next, _ => pure (seqNode x next)
  | fuel+1, node, next, brk =>
    let emit := emitExpr (fuel+1)
    let lower := stmt fuel
    let body := fun (n : Node) (k : Node) (b : Option String) =>
      (bodyNodes n).foldrM (fun x acc => lower x acc b) k
    match node with
    | .atLine line x => do return .atLine line (← lower x next brk)
    | .assign lhs rhs => targetsE emit lhs fun targets =>
      listE emit rhs fun vs => pure (seqNode (.assign targets vs) next)
    | .localBind ns rhs => listE emit rhs fun vs => pure (seqNode (.localBind ns vs) next)
    | .ret xs => listE emit xs fun vs => pure (.ret vs)
    | .breakDo => do return brk.map jumpTo |>.getD .breakDo
    | .block xs =>
      joinAt next fun dst => xs.foldrM (fun x acc => lower x acc brk) (jumpTo dst)
    | .ite branches other =>
      joinAt next fun dst => do
        let no ← body other (jumpTo dst) brk
        branches.foldrM (fun (cond,b) rest => do
          let yes ← body b (jumpTo dst) brk
          emit cond fun v => pure (.ite [(v,yes)] rest)) no
    | .whileDo cond b =>
      joinAt next fun dst => do
        let loopName ← fresh
        let yes ← body b (jumpTo loopName) (some dst)
        return loopJump loopName (← emit cond fun v => pure (.ite [(v,yes)] (jumpTo dst)))
    | .repeatDo b cond =>
      joinAt next fun dst => do
        let loopName ← fresh
        let test ← emit cond fun v => pure (.ite [(v,jumpTo dst)] (jumpTo loopName))
        return loopJump loopName (← body b test (some dst))
    | .forNum name lo hi step b =>
      joinAt next fun dst => do
        let loopName ← fresh
        let counter ← fresh
        let val ← fresh
        let work ← body b (jumpTo loopName) (some dst)
        let iterate := loopJump loopName (seqNode
          (.localBind [val] [.call (.var "(co.fornext)") [.var counter]])
          (.ite [(.binary "==" (.var val) .nilLit,jumpTo dst)]
            (seqNode (.localBind [name] [.var val]) work)))
        listE emit [lo,hi,step] fun params =>
          pure (seqNode (.localBind [counter] [.call (.var "(co.forinit)") params]) iterate)
    | .forIn names xs b =>
      joinAt next fun dst => do
        let iter ← fresh
        let state ← fresh
        let ctrl ← fresh
        let loopName ← fresh
        let val := names.headD "(co.control)"
        let work ← body b (jumpTo loopName) (some dst)
        let iterate ← sendCall (fun vs => pure (seqNode (.localBind names [vs])
          (.ite [(.binary "==" (.var val) .nilLit,jumpTo dst)]
            (seqNode (.assign [.var ctrl] [.var val]) work)))) "for iterator" (.var iter) [.var state,.var ctrl]
        listE emit xs fun vs =>
          pure (seqNode (.localBind [iter,state,ctrl] vs) (loopJump loopName iterate))
    | .call .. | .method .. => emit node fun _ => pure next
    | other => pure (seqNode other next)

-- Goto/label need the containing VM block's program counter. Leave such
-- bodies to the ordinary evaluator rather than splitting their label scopes.
def scan : Nat → Node → Bool × Bool
  | 0, _ => (true,true)
  | fuel+1, node =>
    let children := fun (xs : List Node) =>
      xs.foldl (fun (a,b) x => let (c,d) := scan fuel x; (a || c,b || d)) (false,false)
    match node with
    | .label _ | .jump _ => (false,true)
    | .call .. | .method .. => (true,false)
    | .func .. | .localFun .. => (false,false)
    | .one v | .unary _ v | .atLine _ v => scan fuel v
    | .binary _ a b | .index a b | .whileDo a b | .repeatDo a b => children [a,b]
    | .table fs => children (fs.flatMap fun (k,v) => k.toList ++ [v])
    | .block xs | .localBind _ xs | .ret xs => children xs
    | .assign as bs => children (as ++ bs)
    | .ite bs e => children (e::bs.flatMap fun (a,b) => [a,b])
    | .forNum _ a b c d => children [a,b,c,d]
    | .forIn _ xs b => children (b::xs)
    | _ => (false,false)

def lowered (c : Closure) : Node :=
  let next := (bodyNodes c.body).foldrM (fun n k => stmt 512 n k none) (.ret [])
  let body := next.run' 0
  if c.variadic then seqNode (.localBind ["(co.argv)"] [.call (.var "(co.pack)") [.dots]]) body
  else body

def helpers : List (String × Val) :=
  [("(co.send)",.native "(base.co.send)"),("(co.jump)",.native "(base.co.jump)"),
   ("(co.pack)",.native "(base.co.pack)"),("(co.unpack)",.native "(base.co.unpack)"),
   ("(co.forinit)",.native "(base.co.forinit)"),("(co.fornext)",.native "(base.co.fornext)")]

def lowerFn (v : Val) : M Val := do
  let .fn i := v | return v
  let some c := (← get).funcs[i]? | return v
  let (calls,jumps) := scan 512 c.body
  if !calls || jumps then return v
  let env ← helpers.foldlM (fun env (key,val) => do
    let s ← get
    set {s with cells := s.cells.push val}
    pure ((key,s.cells.size)::env)) c.env
  makeFn {c with env, body := lowered c}

end LuaVM.BaseLower
