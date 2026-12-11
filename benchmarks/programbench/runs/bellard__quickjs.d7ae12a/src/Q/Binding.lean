import Q.Core
import Q.Value
import Q.Scope
import Q.Access
import Q.Async
import Q.Native
namespace Q.Binding
open Q.Core Q.Value Q.Scope Q.Access

def pattern (ev : Eval) (call : Call) : Nat → Node → Val → String → M Unit
  | 0, _,_,_ => rangeErr "stack overflow"
  | d+1,n,v,style => do
    let sub := pattern ev call d
    match n.tag with
    | "id" =>
      here n.loc
      bindName n.text v style
    | "get" =>
      let x ← ev (n.atN 0)
      let k ← keyOf (← ev (n.atN 1))
      here n.loc
      writeProp call x k v
    | "bin" =>
      let x ← if v.isU then ev (n.atN 1) else pure v
      sub (n.atN 0) x style
    | "decl" => sub ((n.atN 0).atN 0) v n.text
    | "array" =>
      let vs ← iterable v
      for a in n.args, i in [:n.args.length] do
        if a.tag == "spread" then sub (a.atN 0) (← arrayV (vs.drop i)) style
        else sub a (arg vs i) style
    | "object" =>
      let mut used := []
      for a in n.args do
        if a.tag == "spread" then
          let o ← objectV []
          for k in ← keys v do
            if !used.contains k then put o k (← getProp call v k)
          sub (a.atN 0) o style
        else
          let k ← keyOf (← ev (a.atN 0))
          used := k :: used
          sub (a.atN 1) (← getProp call v k) style
    | _ => pure ()

def assign (ev : Eval) (call : Call) := pattern ev call 60

def evalList (ev : Eval) (xs : List Node) : M (List Val) := do
  let mut vs := #[]
  for a in xs do
    if a.tag == "spread" then vs := vs ++ (← iterable (← ev (a.atN 0))).toArray
    else vs := vs.push (← ev a)
  return vs.toList

def addEntry (ev : Eval) (call : Call) (v : Val) (a : Node) (base : Val := .undef) (cls := false) : M Unit := do
  if a.tag == "spread" then
    let x ← ev (a.atN 0)
    for k in ← keys x do put v k (← getProp call x k)
    return
  let k ← keyOf (← ev (a.atN 0))
  let x ← ev (a.atN 1)
  if x.isRef && (← callable x) then
    inferName x k
    if cls then put x "@super" base
  if a.text.endsWith "get" || a.text.endsWith "set" then
    if (← field v k).isU then put v k .undef
    put v ((if a.text.endsWith "get" then "@get:" else "@set:") ++ k) x
  else setField v k x
  if cls then changeObj v fun o => {o with hidden := k :: o.hidden}

def makeClass (ev : Eval) (call : Call) (n : Node) : M Val := do
  let parent ← ev (n.atN 0)
  let ctor := n.args.tail.find? fun a => (a.atN 0).text == "constructor"
  let ps := Node.mk "params" "" [] n.loc
  let code := (ctor.map (fun a => (a.atN 1).args)).getD [ps,.mk "block" "" [] n.loc]
  let f ← makeFun (.mk "fn" n.text code n.loc)
  let proto ← field f "prototype"
  put f "@class" (.bool true)
  put f "@super" parent
  if ctor.isNone then put f "@default" (.bool true)
  if !parent.isU then
    let p ← field parent "prototype"
    changeObj f fun o => {o with proto := parent}
    changeObj proto fun o => {o with proto := p}
  let mut init := #[]
  for a in n.args.tail do
    if (a.atN 0).text == "constructor" then continue
    if a.text.startsWith "static" then addEntry ev call f a parent true
    else if (a.atN 1).tag == "fn" then addEntry ev call proto a parent true
    else init := init.push a
  changeObj f fun o => {o with code := .mk "fn" n.text (code.take 2 ++ init.toList) n.loc}
  return f

def suspends : Nat → Node → Bool
  | 0, _ => false
  | d+1, n => (n.tag == "un" && n.text == "await") ||
      (!["fn","funDecl","class","classDecl"].contains n.tag && n.args.any (suspends d))

-- Reify the remainder of a function body as a closure over its current environment.
def startAsync (ev : Eval) (body : Node) : M Val := do
  let statements := if body.tag == "block" then body.args else [body]
  let (first,rest) := statements.span fun a => !suspends 80 a
  if rest.isEmpty then return ← ev body
  for a in first do discard (ev a)
  let resumeBody := if body.tag == "block" then Node.mk "block" "" rest body.loc else body
  let fn ← makeFun (.mk "fn" "" [.mk "params" "arrow" [] body.loc,resumeBody] body.loc)
  let p ← Q.Async.create
  modify fun s => {s with jobs := s.jobs ++ [{fn,target := p}]}
  return p

def invoke (ev : Eval) (call : Call) (fn recv : Val) (args : List Val) (ctor : Bool) : M Val := do
  let o ← obj fn
  let n := o.code
  let ps := n.atN 0
  let b := n.atN 1
  let arrow := ps.text.contains "arrow"
  let gen := ps.text.contains "*"
  let name ← fname fn
  let caller := (← get).frame
  let stk := (← get).stack
  if stk.length > 260 then failJS "InternalError" "stack overflow"
  let mut self := recv
  if ctor then self ← alloc {proto := property o "prototype"}
  else if arrow then self := o.data
  else if self.nil && !o.strict && (b.atN 0).text != "use strict" then self := .ref 1
  let current := self
  saveCtx do
    let scope ← alloc {kind := "call"}
    modify fun s => {s with
      scope := scope.id :: o.scope
      frame := ⟨o.file,name,n.loc⟩
      stack := caller :: stk
      thisVal := current
      newTarget := if ctor then fn else .undef
      strict := o.strict || truth (property o "@class") || (b.atN 0).text == "use strict"}
    if n.text != "" then put scope n.text fn
    if !arrow then put scope "arguments" (← arrayV args)
    let parent := property o "@super"
    if !parent.isU then put scope "super" parent
    for a in ps.args, i in [:ps.args.length] do
      if a.tag == "spread" then assign ev call (a.atN 0) (← arrayV (args.drop i)) "param"
      else assign ev call a (arg args i) "param"
    if ctor && truth (property o "@default") && !parent.isU then discard (call parent current args false)
    for a in n.args.drop 2 do
      if a.tag == "entry" then addEntry ev call current a
    let old := (← get).yields
    if gen then modify fun s => {s with yields := []}
    let mut v := Val.undef
    try
      let async := ps.text.contains "async" && !gen
      let x ← if async then startAsync ev b else ev b
      if b.tag != "block" || (async && (← Q.Async.isPromise x)) then v := x
    catch
      | .ret x => v := x
      | e => throw e
    if gen then
      let ys := (← get).yields.reverse.toArray
      modify fun s => {s with yields := old}
      return ← alloc {kind := "Iterator",elems := ys,data := v}
    if ctor && !v.isRef then return current
    return v

def applyFn (ev : Eval) (call : Call) : Call := fun fn recv args ctor => do
  if let .native name := fn then return ← Q.Native.run ev call name recv args ctor
  let o ← obj fn
  if o.kind != "Function" then typeErr (if ctor then "not a constructor" else "not a function")
  if truth (property o "@bound") then return ← call o.data (arg o.extra) (o.extra.tail ++ args) ctor
  let resolveFlag := property o "@resolve"
  if !resolveFlag.isU then
    discard (Q.Async.settle o.data (arg args) (truth resolveFlag))
    return .undef
  if (rawStr (property o "@flags")).contains "async" then
    return ← Q.Async.via (← Q.Async.create) (invoke ev call fn recv args ctor)
  invoke ev call fn recv args ctor

end Q.Binding
