import Fblog.LuaSyntax
import Fblog.LuaVM
import Fblog.LuaNum
import Fblog.LuaLib
import Fblog.LuaString
namespace Fblog.LuaEval
open Fblog.LuaSyntax
open Fblog.LuaVM
open Fblog.LuaString (Invoke)
open Fblog.LuaNum (N)

inductive Flow where
  | cont
  | done (vs : List V)
  | brk
  deriving Inhabited

structure Run where
  ev : E → M (List V)
  stmt : S → M Flow
  call : Invoke

def one (r : Run) (e : E) : M V := return (← r.ev e).headD .nil
def many (r : Run) : List E → M (List V)
  | [] => pure []
  | [e] => r.ev e
  | e::xs => do
    let v ← one r e
    return v :: (← many r xs)
def sequenceSt (r : Run) : List S → M Flow
  | [] => pure .cont
  | s::ss => do
    match ← r.stmt s with
    | .cont => sequenceSt r ss
    | result => return result

def withScope {α : Type} (act : M α) : M α := do
  let scope := (← get).locals
  try
    let x ← act
    modify fun st => {st with locals := scope}
    return x
  catch err =>
    modify fun st => {st with locals := scope}
    throw err

def localsFor : List String → List V → M Unit
  | [], _ => pure ()
  | n::ns, vals => do
    bindLocal n (vals.headD .nil)
    localsFor ns (vals.drop 1)

def fill (r : Run) (id l : Nat) : Nat → List (Option E × E) → M Unit
  | _, [] => pure ()
  | j, (some key,v)::rest => do
    let k ← one r key
    let x ← one r v
    checkKey l k
    writeKey id k x
    fill r id l j rest
  | j, (none,v)::rest => do
    if rest.isEmpty then
      let xs ← r.ev v
      for (x,i) in xs.zipIdx do writeKey id (vi (j+i : Nat)) x
    else
      writeKey id (vi j) (← one r v)
      fill r id l (j+1) rest

def evalExpr (r : Run) (e : E) : M (List V) := do
  match e with
  | .nil _ => return [.nil]
  | .bool _ b => return [.bool b]
  | .num _ s => return [.num ((Fblog.LuaNum.read s).getD (.i 0))]
  | .str _ s => return [.str s]
  | .var _ n => return [← getVar n]
  | .group _ x => return [← one r x]
  | .dots _ => return (← get).dots
  | .idx l t k =>
    let obj ← one r t
    let key ← one r k
    return [← index l t obj key]
  | .call l f args =>
    let fv ← one r f
    let vals ← many r args
    let site ← describe f
    r.call {site with l := l} fv vals
  | .method l recv n args =>
    let obj ← one r recv
    let f ← index l recv obj (vs n)
    let vals ← many r args
    r.call ⟨l,n,"method"⟩ f (obj::vals)
  | .table l fs =>
    let i ← newTable
    fill r i l 1 fs
    return [.tbl i]
  | .unary l op x => return [← unary l op x (← one r x)]
  | .bin l op a b =>
    let x ← one r a
    if op == "and" then return [← if x.truth then one r b else pure x]
    if op == "or" then return [← if x.truth then pure x else one r b]
    let y ← one r b
    return [← binary l op a b x y]
  | .fn _ ps va ss =>
    let st ← get
    set {st with funs := st.funs.push ⟨ps,va,ss,st.locals⟩}
    return [.fn st.funs.size]

def callClosure (r : Run) (site : Site) (id : Nat) (vals : List V) : M (List V) := do
  let st ← get
  let some f := st.funs[id]? | callFail site .nil
  tick site.l
  modify fun cur => {cur with
    locals := f.env
    dots := if f.vararg then vals.drop f.params.length else []
    whereAmI := if site.kind != "" then site.label else "function"
    callers := caller st site.l :: st.callers}
  let restore := fun (cur : VM) => {cur with locals := st.locals,dots := st.dots,whereAmI := st.whereAmI,callers := st.callers}
  try
    localsFor f.params vals
    let result ← sequenceSt r f.body
    modify restore
    match result with | .done rs => return rs | _ => return []
  catch err =>
    modify restore
    throw err

def invoke (r : Run) (site : Site) (f : V) (vals : List V) : M (List V) := do
  match f with
  | .cfun n => Fblog.LuaLib.builtin r.call site n vals
  | .fn id => callClosure r site id vals
  | .iterator id => Fblog.LuaString.iterMatch site id
  | _ => callFail site f

inductive Target where
  | cell (id : Nat)
  | entry (t k : V) (base : E)

def locate (r : Run) : E → M Target
  | .var l n => do
    if let some i ← localId n then return .cell i
    return .entry (← globalEnv) (vs n) (.var l "_ENV")
  | .idx _ t k => do return .entry (← one r t) (← one r k) t
  | e => failL e.line "invalid assignment"

def assign (l : Nat) (x : Target) (v : V) : M Unit := do
  match x with
  | .cell i => modify fun st => {st with cells := st.cells.setIfInBounds i v}
  | .entry t k base => match t with
    | .tbl id => checkKey l k; writeKey id k v
    | _ => typeFail l "index" "newindex" t base

def choose (r : Run) (els : List S) : List (E × List S) → M Flow
  | [] => withScope (sequenceSt r els)
  | (p,body)::rest => do
    if (← one r p).truth then withScope (sequenceSt r body) else choose r els rest

def whileLoop (r : Run) (p : E) (body : List S) : Nat → M Flow
  | 0 => failL p.line "filter evaluation limit exceeded"
  | fuel+1 => do
    if !(← one r p).truth then return .cont
    tick p.line
    match ← withScope (sequenceSt r body) with
    | .cont => whileLoop r p body fuel
    | .brk => return .cont
    | .done vs => return .done vs

def doRepeat (r : Run) (p : E) (body : List S) : Nat → M Flow
  | 0 => failL p.line "filter evaluation limit exceeded"
  | fuel+1 => do
    tick p.line
    let (flow,stop) ← withScope (do
      let flow ← sequenceSt r body
      match flow with
      | .cont => pure (flow,(← one r p).truth)
      | _ => pure (flow,true))
    match flow with
    | .done rs => return .done rs
    | _ => if stop then return .cont else doRepeat r p body fuel

def forNumber (r : Run) (l : Nat) (n : String) (x mx step : N) (body : List S) : M Flow := do
  let forward := Fblog.LuaNum.cmp (.i 0) step == some .lt
  if Fblog.LuaNum.cmp step (.i 0) == some .eq then return ← failL l "'for' step is zero"
  let intMode := match x, step with | .i _,.i _ => true | _,_ => false
  let rec loop : Nat → N → M Flow
    | 0, _ => failL l "filter evaluation limit exceeded"
    | k+1, v => do
      let cmp := Fblog.LuaNum.cmp v mx
      if cmp != some .eq && cmp != some (if forward then .lt else .gt) then return .cont
      tick l
      let flow ← withScope (do bindLocal n (.num v); sequenceSt r body)
      match flow with
      | .done rs => return .done rs
      | .brk => return .cont
      | .cont =>
        if let (.i i,.i j) := (v,step) then
          if !Fblog.LuaNum.inRange (i+j) then return .cont
        loop k (Fblog.LuaNum.op (·+·) (·+·) v step)
  loop ((← get).budget+1) (if intMode then x else .f x.toF)

def forIterator (r : Run) (l : Nat) (names : List String) (vals : List V) (body : List S) : M Flow := do
  let f := vals[0]?.getD .nil
  let obj := vals[1]?.getD .nil
  let rec loop : Nat → V → M Flow
    | 0, _ => failL l "filter evaluation limit exceeded"
    | k+1, ctrl => do
      tick l
      let rs ← r.call ⟨l,"for iterator","for iterator"⟩ f [obj,ctrl]
      let v := rs.headD .nil
      if v.isNil then return .cont
      let flow ← withScope (do localsFor names rs; sequenceSt r body)
      match flow with
      | .cont => loop k v
      | .brk => return .cont
      | .done xs => return .done xs
  loop ((← get).budget+1) (vals[2]?.getD .nil)

def forVal (l : Nat) (what : String) (v : V) : M N := do
  if let some n := v.asNum then return n
  failL l ("bad 'for' " ++ what ++ " (number expected, got " ++ v.ty ++ ")")

def evalStmt (r : Run) : S → M Flow
  | .ret _ xs => do return .done (← many r xs)
  | .act v => do let _ ← r.ev v; return .cont
  | .set l ks vs => do
    let dest ← ks.mapM (locate r)
    let vals ← many r vs
    for (d,i) in dest.zipIdx.reverse do assign l d (vals[i]?.getD .nil)
    return .cont
  | .localVars ns vs => do localsFor ns (← many r vs); return .cont
  | .localFn n f => do
    bindLocal n .nil
    assign f.line (← locate r (.var f.line n)) (← one r f)
    return .cont
  | .cond bs els => choose r els bs
  | .block ss => withScope (sequenceSt r ss)
  | .loop p ss => do whileLoop r p ss ((← get).budget+1)
  | .repeatLoop ss p => do doRepeat r p ss ((← get).budget+1)
  | .brk _ => return .brk
  | .forNum l n a b step ss => do
    let v ← one r a
    let stop ← one r b
    let d ← if let some e := step then one r e else pure (vi 1)
    forNumber r l n (← forVal l "initial value" v) (← forVal l "limit" stop) (← forVal l "step" d) ss
  | .forIn l ns vs ss => do forIterator r l ns (← many r vs) ss

def runners : Nat → Run
  | 0 => {ev := fun e => failL e.line "filter nesting limit exceeded",
          stmt := fun _ => failL 1 "filter nesting limit exceeded",
          call := fun s _ _ => failL s.l "filter nesting limit exceeded"}
  | k+1 =>
    let r := runners k
    {ev := evalExpr r, stmt := evalStmt r, call := invoke r}

def runtime := runners 1024

def execute (vm : VM) (chunk : String) (ss : List S) : Except String (List V) × VM :=
  let act : M (List V) := do
    match ← sequenceSt runtime ss with
    | .done rs => return rs
    | .cont => return []
    | .brk => failL 1 "break outside loop"
  act.run {vm with chunk := chunk, locals := [], dots := [], callers := [], whereAmI := "main chunk"}

end Fblog.LuaEval
