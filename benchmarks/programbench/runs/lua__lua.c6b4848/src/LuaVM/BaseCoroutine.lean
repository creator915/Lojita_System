import LuaVM.Types
import LuaVM.BaseCore
import LuaVM.BaseLower
namespace LuaVM.BaseCoroutine

open LuaVM.Types LuaVM.BaseCore

def wrapPrefix := "@base.wrap:"

def wrapId? (n : String) : Option Nat :=
  if n.startsWith wrapPrefix then ((n.drop wrapPrefix.length).toString).toNat? else none

def threadTab : Val → Val
  | .thread (i+1) => .tab (i+1)
  | _ => .nil

def prop (co : Val) (key : String) : M Val := rawGet (threadTab co) (.str key)
def put (co : Val) (key : String) (v : Val) : M Unit := rawSet (threadTab co) (.str key) v

def current : M Val := do
  let t ← stateGet "co:current"
  return if t.eqv .nil then .thread 0 else t

def status (co : Val) : M String := do
  if co.eqv (← current) then return "running"
  if co.eqv (.thread 0) then return "normal"
  let .str s ← prop co "status" | return "dead"
  return s

def newThread (fn : Val) : M Val := do
  let .tab i ← allocTab [(.str "entry",fn),(.str "status",.str "suspended")] | return .thread 0
  return .thread i

def pack (vs : List Val) : M Val :=
  allocTab (vs.zipIdx.map fun (v,i) => (Val.int (i+1),v))

def unpack (t : Val) : M (List Val) := do return (← getTab t).entries.map Prod.snd

def savedTrace (co : Val) : M (List String) := do
  let trace ← if co.eqv (.thread 0) then stateGet "co:mainTrace" else prop co "trace"
  let vs ← unpack trace
  return vs.filterMap fun | .str s => some s | _ => none

def saveTrace (co : Val) (tr : List String) : M Unit := do
  let t ← pack (tr.map Val.str)
  if co.eqv (.thread 0) then stateSet "co:mainTrace" t else put co "trace" t

inductive ReturnSite where
  | resumeAt (cont : Val) (line : String)
  | protect (handler : Val) (line : String)

def ReturnSite.root : ReturnSite → Val
  | .resumeAt k _ | .protect k _ => k

def ReturnSite.line : ReturnSite → String
  | .resumeAt _ l | .protect _ l => l

def freezeSites (ks : List ReturnSite) : M Val :=
  allocTab (ks.flatMap fun
    | .resumeAt k l => [(k,Val.str l)]
    | .protect h l => [(Val.bool false,h),(Val.nil,Val.str l)])

def thawEntries : List (Val × Val) → List ReturnSite
  | (.bool false,h)::(.nil,.str l)::xs => .protect h l :: thawEntries xs
  | (k,.str l)::xs => .resumeAt k l :: thawEntries xs
  | _ => []

inductive Work where
  | enter (fn : Val) (args : List Val) (hint : String) (lower : Bool)
  | deliver (vs : List Val)
  | unwind (err : Val) (trace : List String)

inductive Outcome where
  | yielded (vs : List Val) (ks : List ReturnSite) (line : String)
  | done (vs : List Val)
  | failed (err : Val) (trace : List String)

def hintOfLine (line : String) : String :=
  ((line.splitOn ": in ")[1]?).getD ""

def cLine (name hint : String) : String :=
  if hint.isEmpty then "[C]: in function '" ++ name ++ "'" else "[C]: in " ++ hint

def nextWork (vs : List Val) (ks : List ReturnSite) : Work × List ReturnSite :=
  match vs with
  | (.native "(base.co.send)")::cont::(.str line)::(.str hint)::fn::args =>
    (.enter fn args hint true, .resumeAt cont line :: ks)
  | (.native "(base.co.jump)")::cont::args =>
    (.enter cont args "" false, ks)
  | _ => (.deliver vs,ks)

def callInThread (invoke : Invoke) (sites : List ReturnSite) (fn : Val) (args : List Val)
    (hint : String) (lower : Bool) : M (Except (Val × List String) (List Val)) := do
  let f ← if lower then LuaVM.BaseLower.lowerFn fn else pure fn
  -- A suspended Lua caller's lexical environment is captured by its return site.
  -- Preserve it for inspection by native debug functions at the call site.
  let action : M (List Val) := fun caller =>
    let env := match sites with
      | .resumeAt (.fn i) _ :: _ => (caller.funcs[i]?.map Closure.env).getD caller.locals
      | _ => caller.locals
    let scopedCall := holdRoots (caller.locals.map Prod.snd) (fn :: sites.map ReturnSite.root)
      (callOn invoke (sites.map ReturnSite.line) f args hint)
    match scopedCall {caller with locals := env} with
    | .ok vs after => .ok vs {after with locals := caller.locals}
    | .error e after => .error e {after with locals := caller.locals}
  let guarded := match f with
    | .native n => n != "coroutine.isyieldable"
    | _ => false
  if !guarded then captureLua action
  else
    let t ← current
    let previous ← prop t "barrier"
    put t "barrier" (.bool true)
    let leave := put t "barrier" previous
    let wrapped : M (List Val) := fun s =>
      match action s with
      | .ok vs after =>
        match leave after with
        | .ok _ final => .ok vs final
        | .error e final => .error e final
      | .error e after =>
        match leave after with
        | .ok _ final | .error _ final => .error e final
    captureLua wrapped

def drive (invoke : Invoke) : Nat → Work → List ReturnSite → M Outcome
  | 0, _, ks => pure (.failed (.str "coroutine execution limit exceeded") (ks.map ReturnSite.line))
  | fuel+1, work, ks => do
    match work with
    | .deliver vs =>
      match ks with
      | [] => return .done vs
      | .resumeAt k l::rest => drive invoke fuel (.enter k vs (hintOfLine l) false) rest
      | .protect _ _::rest => drive invoke fuel (.deliver (.bool true :: vs)) rest
    | .unwind err trace =>
      match ks with
      | [] => return .failed err trace
      | .resumeAt _ _::rest => drive invoke fuel (.unwind err trace) rest
      | .protect handler _::rest =>
        let mut e := err
        if !handler.eqv .nil then
          match ← holdRoots [] (rest.map ReturnSite.root) (captureLua (callOn invoke trace handler [err])) with
          | .ok xs => e := xs.headD .nil
          | .error _ => e := .str "error in error handling"
        drive invoke fuel (.deliver [.bool false,e]) rest
    | .enter fn args hint lower =>
      if fn.eqv (.native "coroutine.yield") then
        return .yielded args ks (cLine "coroutine.yield" hint)
      if fn.eqv (.native "pcall") && !args.isEmpty then
        drive invoke fuel (.enter (atArg args 1) (args.drop 1) "" true) (.protect .nil (cLine "pcall" hint)::ks)
      else if fn.eqv (.native "xpcall") && isFn (atArg args 2) then
        drive invoke fuel (.enter (atArg args 1) (args.drop 2) "" true) (.protect (atArg args 2) (cLine "xpcall" hint)::ks)
      else
        let f ← if isFn fn then pure .nil else metaField fn "__call"
        if !f.eqv .nil then drive invoke fuel (.enter f (fn::args) hint true) ks
        else
          match ← callInThread invoke ks fn args hint lower with
          | .error (e,tr) => drive invoke fuel (.unwind e tr) ks
          | .ok vs =>
            let (next,sites) := nextWork vs ks
            drive invoke fuel next sites

-- Keep non-Lua faults on the host-request path. Only dynamic resumer
-- bookkeeping is unwound here; writes/IO/heap effects are never discarded.
def scopedResume (co parent : Val) (body : M Outcome) : M Outcome := fun s =>
  let leave : M Unit := do
    stateSet "co:current" parent
    put parent "status" (.str "running")
  match body s with
  | .ok v after =>
    match leave after with
    | .ok _ final => .ok v final
    | .error e final => .error e final
  | .error e after =>
    let cleanup := do leave; put co "status" (.str "suspended")
    match cleanup after with
    | .ok _ final | .error _ final => .error e final

def resume (invoke : Invoke) (co : Val) (args : List Val) : M (List Val) := do
  let st ← status co
  if st != "suspended" then
    return [.bool false,.str (if st == "dead" then "cannot resume dead coroutine" else "cannot resume non-suspended coroutine")]
  let parent ← current
  let sitesVal ← prop co "sites"
  let (work,sites) ← if sitesVal.eqv .nil then do
      let f ← prop co "entry"
      pure (Work.enter f args "" true,[])
    else do pure (Work.deliver args,thawEntries (← getTab sitesVal).entries)
  saveTrace parent (nativeStack (← get) "coroutine.resume")
  put parent "status" (.str "normal")
  put co "status" (.str "running")
  stateSet "co:current" co
  match ← scopedResume co parent (holdRoots [] [parent,co] (drive invoke 1000000 work sites)) with
  | .done vs =>
    put co "status" (.str "dead")
    put co "trace" .nil
    put co "sites" .nil
    return .bool true :: vs
  | .yielded vs ks line =>
    put co "sites" (← freezeSites ks)
    put co "status" (.str "suspended")
    saveTrace co (line :: ks.map ReturnSite.line)
    return .bool true :: vs
  | .failed e tr =>
    put co "status" (.str "dead")
    put co "failed" (.bool true)
    put co "error" e
    put co "sites" .nil
    saveTrace co tr
    return [.bool false,e]

def close (co : Val) : M (List Val) := do
  let st ← status co
  if st == "running" || st == "normal" then
    raiseVal "coroutine.close" (.str ("cannot close a " ++ st ++ " coroutine"))
  else
    put co "status" (.str "dead")
    put co "sites" .nil
    put co "trace" .nil
    if (← prop co "failed").truth then
      let e ← prop co "error"
      put co "failed" .nil
      put co "error" .nil
      return [.bool false,e]
    return [.bool true]

def asFloat? (v : Val) : Option Float := do
  match ← numeric? v with
  | .nan bits => some (Float.ofBits bits)
  | .float f => some f
  | .int n => some (intFloat n)
  | _ => none

def forInit (args : List Val) : M (List Val) := do
  let lo := atArg args 1
  let hi := atArg args 2
  let step := atArg args 3
  let some a := asFloat? lo | raiseVal "" (.str ("bad 'for' initial value (number expected, got " ++ lo.kind ++ ")"))
  let some b := asFloat? hi | raiseVal "" (.str ("bad 'for' limit (number expected, got " ++ hi.kind ++ ")"))
  let some c := asFloat? step | raiseVal "" (.str ("bad 'for' step (number expected, got " ++ step.kind ++ ")"))
  if c == 0 then raiseVal "" (.str "'for' step is zero")
  else
    let (cur,lim,inc) := match lo,step with
      | .int _,.int _ =>
        let edge := if c > 0 then b.floor else b.ceil
        let fixed := if let .int _ := hi then hi
          else if b >= 9223372036854775808.0 then Val.int 9223372036854775807
          else if b < -9223372036854775808.0 then Val.int (-9223372036854775808)
          else ((exactInt? edge).map Val.int).getD .nil
        let empty := fixed.eqv .nil || (c > 0 && b < -9223372036854775808.0) || (c < 0 && b >= 9223372036854775808.0)
        (if empty then Val.nil else lo,fixed,step)
      | _,_ => (Val.float a,Val.float b,Val.float c)
    return [← pack [cur,lim,inc]]

def forNext (t : Val) : M (List Val) := do
  match ← unpack t with
  | [.int n,.int limit,.int step] =>
    if (step > 0 && n <= limit) || (step < 0 && n >= limit) then
      let m := n + step
      let next := if m < -9223372036854775808 || m > 9223372036854775807 then Val.nil else Val.int m
      setTab t {entries := [(.int 1,next),(.int 2,.int limit),(.int 3,.int step)]}
      return [.int n]
  | [.float n,.float limit,.float step] =>
    if (step > 0 && n <= limit) || (step < 0 && n >= limit) then
      rawSet t (.int 1) (.float (n+step))
      return [.float n]
  | _ => pure ()
  return [.nil]

def run (invoke : Invoke) (name : String) (args : List Val) : M (List Val) := do
  if let some i := wrapId? name then
    let co ← match ← stateGet ("wrap:cell:" ++ toString i) with
      | .int idx => do pure ((← get).cells[idx.toNat]?.getD Val.nil)
      | _ => pure (.thread i)
    if co.kind != "thread" then raiseVal name (.str "thread expected")
    let result ← resume invoke co args
    if (result.headD .nil).truth then return result.drop 1
    raiseVal name (atArg result 2)
  else
    match name with
    | "coroutine.running" =>
      let t ← current
      return [t,.bool (t.eqv (.thread 0))]
    | "coroutine.create" => return [← newThread (← needKind name args 1 "function")]
    | "coroutine.wrap" =>
      let .thread i ← newThread (← needKind name args 1 "function") | return [.nil]
      return [.native (wrapPrefix ++ toString i)]
    | "coroutine.resume" => resume invoke (← needKind name args 1 "thread") (args.drop 1)
    | "coroutine.close" => close (← needKind name args 1 "thread")
    | "coroutine.status" => return [.str (← status (← needKind name args 1 "thread"))]
    | "coroutine.isyieldable" =>
      let t ← if args.isEmpty then current else needKind name args 1 "thread"
      return [.bool (!(t.eqv (.thread 0) || (← prop t "barrier").truth))]
    | "coroutine.yield" =>
      let msg := if (← current).eqv (.thread 0) then "attempt to yield from outside a coroutine"
        else "attempt to yield across a C-call boundary"
      raiseVal name (.str msg)
    | "(base.co.send)" =>
      let s ← get
      let .str hint := atArg args 2 | return []
      let n := (hint.drop 1).toString
      let desc := if hint.startsWith "$" then
          (if s.locals.any (fun p => p.1 == n) then "local '" else "global '") ++ n ++ "'"
        else hint
      return [.native name, atArg args 1, .str (whereAt s), .str desc] ++ args.drop 2
    | "(base.co.pack)" => return [← pack args]
    | "(base.co.unpack)" => unpack (atArg args 1)
    | "(base.co.forinit)" => forInit args
    | "(base.co.fornext)" => forNext (atArg args 1)
    | _ => raiseVal name (.str ("unknown coroutine function '" ++ name ++ "'"))

end LuaVM.BaseCoroutine
