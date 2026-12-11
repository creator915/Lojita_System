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
import LJ.Ops
namespace LJ.Eval
open LojitaCtx.Posix LJ.Types LJ.Core LJ.Ops

abbrev Builtin := Call → String → Vs → M Vs

structure Recurs where
  expr : Node → M Vs
  exec : Block → M Unit
  call : Call

def one (ev : Recurs) (x : Node) : M V := do return arg (← ev.expr x)

def many (ev : Recurs) (xs : Block) : M Vs := do
  let mut acc : Vs := []
  for x in xs.dropLast do acc := (← one ev x)::acc
  if let some x := xs.getLast? then return acc.reverse ++ (← ev.expr x)
  return []

def bindNames (names : List String) (values : Vs) : M Unit := do
  let mut vs := values
  for n in names do
    localVar n (arg vs)
    vs := vs.drop 1

def lookupVar (call : Call) (name : String) : M V := do
  let fr := (← get).frame
  if let some i := fr.vars.lookup name then return (← get).cells[i]?.getD .nil
  access call fr.env (.str name)

def assignVar (call : Call) (name : String) (v : V) : M Unit := do
  let fr := (← get).frame
  if let some i := fr.vars.lookup name then return ← setCell i v
  update call fr.env (.str name) v

def assign (ev : Recurs) (xs es : Block) : M Unit := do
  let mut dests : List (V → M Unit) := []
  for x in xs do
    match x with
    | .var _ name => dests := assignVar ev.call name :: dests
    | .index _ obj key =>
      let t ← one ev obj
      let k ← one ev key
      dests := (fun v => update ev.call t k v obj) :: dests
    | _ => err "syntax error"
  let vs ← many ev es
  for (f,i) in dests.zipIdx do f (arg vs (dests.length-1-i))

-- Only discard slots when no closure can have captured them.
def restoreLocals (vars : Locals) (base count : Nat) : M Unit := modify fun s =>
  { s with frame := { s.frame with vars }, cells :=
      if s.funcs.size == count && s.threads.size == 1 then s.cells.shrink base else s.cells }

def withScope {α} (body : M α) : M α := do
  let vars := (← get).frame.vars
  let size := (← get).cells.size
  let count := (← get).funcs.size
  try
    let a ← body
    restoreLocals vars size count
    return a
  catch e =>
    restoreLocals vars size count
    throw e

def threshold (s : VM) := (s.jit.params.lookup "hotloop").getD 56

def hotLoop (ev : Recurs) : M Unit := do
  let current := (← get).frame
  if !(← get).jit.enabled || (← get).excluded.contains current.fn then return
  let id := (← get).traceCount + 1
  modify fun s => {s with traceCount := id}
  if let some fn := (← get).hooks.lookup "trace" then
    let _ ← ev.call fn [.str "start",.nat id,current.fn,.nat current.line] "?"
    let _ ← ev.call fn [.str "stop",.nat id,current.fn] "?"

def loopGuard (ev : Recurs) (i : Nat) : M Unit := do
  if i+1 == threshold (← get) then hotLoop ev
  if i%128 == 127 then
    let _ ← switchTo .tick
    return

def untilBreak (body : M Unit) : M Unit := do
  try body
  catch e =>
    match e with
    | .brk => return
    | _ => throw e

def forValue (v : V) (what : String) : M Float := do
  let some x := number v | err ("'for' " ++ what ++ " must be a number")
  return x

def addRange : Nat → Float → Float → Float → Float
  | 0, r, _, _ => r
  | n+1, r, j, step => addRange n (r+j) (j+step) step

-- Positive unit-step sums can cross the exact-integer range of binary64.
-- Within one exponent bin, q is the spacing. Just after a halfway input,
-- the sum is an even multiple of q. Each following q inputs therefore add
-- q times their midpoint rounded down (the last tie rounds to even).
def consecutive : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, z => z
  | fuel+1, n, x, z =>
    if n == 0 then z else
    let q := 2^(z.log2 - 52)
    let room := 9007199254740992*q - z - 1
    let count := min n (room / (x+n+1))
    let k := if q == 1 then count else
      if x % q == q/2 && z % (2*q) == 0 then count / q * q else 0
    if k > 0 then
      let delta := k*(2*x+k+(if q == 1 then 1 else 0))/2
      consecutive fuel (n-k) (x+k) (z+delta)
    else
      let full := z+x+1
      let grid := 2^(full.log2-52)
      consecutive fuel (n-1) (x+1) (LJ.Numeric.rounded full grid * grid)

-- Specialize a linear accumulator loop without allocating per-iteration slots.
def fastSum (ev : Recurs) (name : String) (lo hi step : Float) (body : Block) : M Bool := do
  let [.assign _ [.var _ lhs] [.bin _ "+" (.var _ acc) (.var _ i)]] := body | return false
  if acc != lhs || i != name || acc == name || step == 0 then return false
  let some slot := (← get).frame.vars.lookup lhs | return false
  let .num init ← lookupVar ev.call lhs | return false
  let n := ((hi-lo)/step).floor+1
  if n <= 0 then return true
  if !n.isFinite then return false
  if n >= Float.ofNat (threshold (← get)) then hotLoop ev
  let mut r := init
  if n*(lo.abs + hi.abs) + init.abs < 9007199254740992 && init.floor == init &&
      lo.floor == lo && step.floor == step then
    r := init + (lo + (lo+(n-1)*step))*n/2
  else if lo >= 1 && step == 1 && init >= 0 && init < 9007199254740992 &&
          init.floor == init && lo.floor == lo && hi <= 10000000000 then
    let count := n.toUInt64.toNat
    r := Float.ofNat (consecutive count count (lo.toUInt64.toNat - 1) init.toUInt64.toNat)
  else
    r := addRange n.toUInt64.toNat init lo step
  setCell slot (.num r)
  return true

def doFor (ev : Recurs) (name : String) (a b c : Node) (body : Block) : M Unit := do
  let lo ← forValue (← one ev a) "initial value"
  let hi ← forValue (← one ev b) "limit"
  let step ← forValue (← one ev c) "step"
  if ← fastSum ev name lo hi step body then return
  untilBreak do
    let mut x := lo
    for i in [:0x7fffffffffffffff] do
      if (if step < 0 then x < hi else x > hi) then break
      loopGuard ev i
      withScope do
        localVar name (.num x)
        ev.exec body
      x := x+step

def doGeneric (ev : Recurs) (names : List String) (es body : Block) : M Unit := do
  let vs ← many ev es
  untilBreak do
    let mut c := arg vs 2
    for i in [:0x7fffffffffffffff] do
      let args ← ev.call (arg vs) [arg vs 1,c] "(for generator)"
      c := arg args
      if c == .nil then break
      loopGuard ev i
      withScope do
        bindNames names args
        ev.exec body

def doLoop (ev : Recurs) (test : Node) (body : Block) (post : Bool) : M Unit :=
  untilBreak do
    for i in [:0x7fffffffffffffff] do
      loopGuard ev i
      if post then
        let stop ← withScope do
          ev.exec body
          one ev test
        if stop.truth then break
      else
        if !(← one ev test).truth then break
        withScope (ev.exec body)

def literalTable (ev : Recurs) (entries : List (Option Node × Node)) : M V := do
  let fixed := entries.head?.any fun p => p.1.isSome
  let slots := (entries.filter (·.1.isNone)).length
  let t ← newTable {data := Array.replicate slots .nil, fixed}
  let mut n := 1
  let size := entries.length
  for ((key,x),j) in entries.zipIdx do
    if let some k := key then
      let a ← one ev k
      put t a (← one ev x)
    else
      let vs ← if j+1 == size then ev.expr x else do pure [← one ev x]
      for v in vs do
        put t (.nat n) v
        n := n + 1
  return t

def callNode (ev : Recurs) (l : Nat) (fn : Node) (args : Block) : M Vs := do
  let f ← one ev fn
  let vs ← many ev args
  setLine l
  if f.ty != "function" && f.ty != "cdata" && (← metaField f "__call") == .nil then
    return ← attempt "call" f fn
  ev.call f vs (nameOf fn)

def evalNode (ev : Recurs) (x : Node) : M Vs := do
  match x with
  | .lit _ v => return [v]
  | .var _ n => return [← lookupVar ev.call n]
  | .dots _ => return (← get).frame.dots
  | .single _ a => return [← one ev a]
  | .index l a k =>
    let t ← one ev a
    let key ← one ev k
    setLine l
    return [← access ev.call t key a]
  | .fn l ps va body last =>
    let fr := (← get).frame
    return [← allocFn ⟨fr.source,l,last,ps,va,body,fr.vars,fr.env,""⟩]
  | .table _ fs => return [← literalTable ev fs]
  | .un l op a =>
    let v ← one ev a
    setLine l
    return [← unary ev.call op v a]
  | .bin l op a b =>
    let u ← one ev a
    if (op == "or" && u.truth) || (op == "and" && !u.truth) then return [u]
    let v ← one ev b
    setLine l
    return [← binary ev.call op u v a b]
  | .call l fn es => callNode ev l fn es
  | .method l a key es =>
    let t ← one ev a
    let f ← access ev.call t (.str key) a
    let args ← many ev es
    setLine l
    if f == .nil then err ("attempt to call method '" ++ key ++ "' (a nil value)")
    ev.call f (t::args) key
  | .decl _ names es => bindNames names (← many ev es); return []
  | .localfn _ n f =>
    localVar n .nil
    assignVar ev.call n (← one ev f)
    return []
  | .assign _ xs es => assign ev xs es; return []
  | .ret _ [.call l fn es] =>
    let f ← one ev fn
    let vs ← many ev es
    setLine l
    if f.ty == "function" then throw (Fault.tail f vs)
    if f.ty != "cdata" && (← metaField f "__call") == .nil then return ← attempt "call" f fn
    throw (Fault.ret (← ev.call f vs (nameOf fn)))
  | .ret _ [.method l a key es] =>
    let t ← one ev a
    let f ← access ev.call t (.str key) a
    let vs ← many ev es
    setLine l
    if f == .nil then err ("attempt to call method '" ++ key ++ "' (a nil value)")
    throw (Fault.tail f (t::vs))
  | .ret _ es => throw (Fault.ret (← many ev es))
  | .brk _ => throw Fault.brk
  | .label .. => return []
  | .jump _ n => throw (Fault.jump n)
  | .scope _ body => withScope (ev.exec body); return []
  | .cond _ a yes no =>
    withScope (ev.exec (if (← one ev a).truth then yes else no))
    return []
  | .loop _ test body => doLoop ev test body false; return []
  | .rep _ body test => doLoop ev test body true; return []
  | .fornum _ n a b c body => doFor ev n a b c body; return []
  | .forin _ ns es body => doGeneric ev ns es body; return []

def execBlock (ev : Recurs) (body : Block) : M Unit := do
  let mut todo := body
  for i in [:0x7fffffffffffffff] do
    let x::xs := todo | break
    todo := xs
    setLine x.line
    try
      let _ ← ev.expr x
    catch e =>
      match e with
      | .jump n =>
        let target := body.dropWhile fun
          | .label _ lab => lab != n
          | _ => true
        if target.isEmpty then throw e
        todo := target
        let _ ← switchTo .tick
      | _ => throw e
    if i % 128 == 127 then
      let _ ← switchTo .tick
      continue

def popFrame (size count : Nat) : M Unit := modify fun s =>
  {s with frame := s.stack.headD {}, stack := s.stack.drop 1, cells :=
    if s.funcs.size == count && s.threads.size == 1 then s.cells.shrink size else s.cells}

def invokeOnce (ev : Recurs) (lib : Builtin) (fn : V) (args : Vs) (name : String) : M Vs := do
  match fn with
  | .builtin op => lib ev.call op args
  | .func idx =>
    let size := (← get).cells.size
    let count := (← get).funcs.size
    let c := (← get).funcs[idx]!
    let frame : Frame := { fn, name, source := c.source, vars := c.captured, env := c.env,
                           main := c.start == 0, dots := if c.vararg then args.drop c.params.length else [] }
    modify fun s => {s with frame, stack := s.frame :: s.stack}
    bindNames c.params args
    try
      ev.exec c.body
      popFrame size count
      return []
    catch e =>
      popFrame size count
      match e with
      | .ret vs => return vs
      | _ => throw e
  | .cdata _ => foreignOp "call" (fn::args)
  | _ =>
    let mm ← metaField fn "__call"
    if mm == .nil then return ← attempt "call" fn
    ev.call mm (fn::args) "__call"

-- Tail-position calls replace the current frame rather than nesting a new
-- continuation. Periodic suspension bounds host stack use in long tail chains.
def invoke (ev : Recurs) (lib : Builtin) (fn : V) (args : Vs) (name : String) : M Vs := do
  if fn.ty != "function" || (fn matches .builtin _) then return ← invokeOnce ev lib fn args name
  let mut target := fn
  let mut params := args
  for i in [:0x7fffffffffffffff] do
    if i % 64 == 63 then
      let _ ← switchTo .tick
    try
      return ← invokeOnce ev lib target params name
    catch e =>
      match e with
      | .tail f vs =>
        target := f
        params := vs
      | .error (.str msg) bt =>
        if let .builtin b := target then
          let orig := (b.splitOn ".").getLast?.getD b
          let mt := msg.replace (" to '" ++ orig ++ "'") (" to '" ++ name ++ "'")
          let loc := (← get).frame.loc ++ ": "
          let mt := if (name == "?" || name == "") && mt.startsWith loc then (mt.drop loc.length).toString else mt
          throw (Fault.error (.str mt) (bt.replace ("function '" ++ orig ++ "'") ("function '" ++ name ++ "'")))
        throw e
      | _ => throw e
  err "stack overflow"

inductive Job where
  | expr (e : Node)
  | exec (b : Block)
  | call (fn : V) (args : Vs) (name : String)

def run (lib : Builtin) : Nat → Job → M Vs
  | 0, _ => err "stack overflow"
  | n+1, job =>
    let ev : Recurs := {
      expr := fun x => run lib n (.expr x)
      exec := fun b => do let _ ← run lib n (.exec b); pure ()
      call := fun f vs name => run lib n (.call f vs name) }
    match job with
    | .expr x => evalNode ev x
    | .exec b => do execBlock ev b; return []
    | .call f vs name => invoke ev lib f vs name

def callFn (lib : Builtin) : Call := fun f args name => run lib 1600 (.call f args name)

end LJ.Eval
