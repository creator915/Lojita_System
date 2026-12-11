import Q.Core
import Q.Value
import Q.Scope
namespace Q.Async
open Q.Core Q.Value Q.Scope

def create : M Val := alloc {kind := "Promise"}

def isPromise (v : Val) : M Bool := do return (← kindOf v) == "Promise"
def rejected (v : Val) : M Bool := do return truth (← field v "@reject")
def pending (v : Val) : M Bool := do return (← field v "@reject").isU
def handled (v : Val) : M Unit := do
  put v "@handled" (.bool true)
  modify fun s => {s with rejected := s.rejected.filter fun x => !equal x v}

def settle (p x : Val) (bad := false) : M Val := do
  if !(← pending p) then return p
  let mut v := x
  let mut err := bad
  if !bad && (← isPromise x) then
    handled x
    if ← pending x then
      modify fun s => {s with jobs := s.jobs ++ [{fn := .native "#then",recv := x,target := p}]}
      return p
    v := (← obj x).data
    err ← rejected x
  changeObj p fun o => {o with data := v}
  put p "@reject" (.bool err)
  if err && !truth (← field p "@handled") then modify fun s => {s with rejected := s.rejected ++ [p]}
  return p

def promise (x : Val) (bad := false) : M Val := do
  if !bad && (← isPromise x) then return x
  settle (← create) x bad

def unwrap (v : Val) : M Val := do
  if !(← isPromise v) then return v
  handled v
  let x := (← obj v).data
  if ← rejected v then raise x else return x

def via (p : Val) (body : M Val) : M Val := do
  try
    settle p (← body)
  catch
    | .exc x st => setStack x st; settle p x true
    | e => throw e

def resolver (p : Val) (bad : Bool) : M Val :=
  alloc {kind := "Function",data := p,props := [("@resolve",.bool bad)]}

def run (call : Call) (name : String) (recv : Val) (args : List Val) : M Val := do
  let a := arg args
  if name == "resolve" then return ← promise a
  if name == "reject" then return ← promise a true
  let p ← create
  if name == "Promise" || name == "withResolvers" then
    let yes ← resolver p false
    let no ← resolver p true
    if name == "withResolvers" then return ← objectV [("promise",p),("resolve",yes),("reject",no)]
    try
      discard (call a .undef [yes,no] false)
      return p
    catch
      | .exc e st => setStack e st; return ← settle p e true
      | e => throw e
  if ["then","catch","finally"].contains name then
    handled recv
    let cbs := if name == "catch" then [Val.undef,a] else if name == "finally" then [a,a,.bool true] else args.take 2
    modify fun s => {s with jobs := s.jobs ++ [{fn := .native "#then",recv,args := cbs,target := p}]}
    return p
  if name == "try" then return ← via p (call a .undef args.tail false)
  let mut vs := #[]
  for x in ← items a do
    let px ← promise x
    handled px
    let v := (← obj px).data
    let bad ← rejected px
    if name == "allSettled" then
      let o ← objectV [("status",.str (if bad then "rejected" else "fulfilled")),(if bad then "reason" else "value",v)]
      vs := vs.push o
    else if name == "race" || (name == "any" && !bad) || (name == "all" && bad) then return ← settle p v bad
    else vs := vs.push v
  settle p (← arrayV vs.toList)

def dispatch (call : Call) (j : Job) : M Unit := do
  if equal j.fn (.native "#then") then
    let bad ← rejected j.recv
    let v := (← obj j.recv).data
    let f := arg j.args (if bad then 1 else 0)
    if ← callable f then
      if truth (arg j.args 2) then
        discard (call f .undef [] false)
      else
        discard (via j.target (call f .undef [v] false))
        return
    discard (settle j.target v bad)
  else if j.target.isU then discard (call j.fn j.recv j.args false)
  else discard (via j.target (call j.fn j.recv j.args false))

def drain (call : Call) : M Unit := do
  let mut skips := 0
  for _ in [:100000] do
    let jobs := (← get).jobs
    let some j := (jobs.mergeSort (fun x y => x.delay <= y.delay)).head? | break
    modify fun s => {s with jobs := jobs.eraseP fun a => a.delay == j.delay}
    if equal j.fn (.native "#then") && (← pending j.recv) then
      if skips >= jobs.length then break
      skips := skips+1
      modify fun s => {s with jobs := s.jobs ++ [{j with delay := jobs.foldl (fun n a => max a.delay n) 0}]}
    else
      skips := 0
      dispatch call j

end Q.Async
