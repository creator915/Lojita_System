import LuaVM.Types
import LuaVM.BaseCore
import LuaVM.BaseCoroutine
import LuaVM.BaseInspect
namespace LuaVM.BaseDebug

open LuaVM.Types LuaVM.BaseCore LuaVM.BaseInspect

def target (args : List Val) : M (Val × Nat) := do
  if let .thread i := atArg args 1 then return (.thread i,1)
  return (← LuaVM.BaseCoroutine.current,0)

def traceText (lines : List String) : String :=
  let visible := if lines.length <= 21 then lines else
    lines.take 10 ++ ["...\t(skipping " ++ toString (lines.length-21) ++ " levels)"] ++ lines.drop (lines.length-11)
  "stack traceback:" ++ String.join (visible.map ("\n\t" ++ ·))

def traceback (name : String) (args : List Val) : M (List Val) := do
  let (co,off) ← target args
  let msg := atArg args (off+1)
  let txt := asText? msg
  if !msg.eqv .nil && txt.isNone then return [msg]
  let lvl ← optInt name args (off+2) (if co.eqv (← LuaVM.BaseCoroutine.current) then 1 else 0)
  let lines ← traceFor (← get) name co
  let tr := traceText (if lvl < 0 then [] else lines.drop lvl.toNat)
  return [.str ((txt.map (· ++ "\n")).getD "" ++ tr)]

def getInfo (name : String) (args : List Val) : M (List Val) := do
  let s ← get
  let (co,off) ← target args
  let arg := atArg args (off+1)
  let opts ← if (atArg args (off+2)).eqv .nil then pure "flnSrtu" else needText name args (off+2)
  let (fn,frame) ← if isFn arg then pure (arg, none) else do
    let n ← needInt name args (off+1)
    let frames ← traceFor s name co
    if n < 0 then pure (Val.nil,none)
    else match frames[n.toNat]? with
      | none => pure (Val.nil,none)
      | some line =>
        let f ← if n == 0 && co.eqv (← LuaVM.BaseCoroutine.current) then pure (.native name)
          else findFn s line
        pure (f,some line)
  if fn.eqv .nil && frame.isNone then return [.nil]
  if opts.toList.any (fun c => !("flnSrtuL".contains c)) then
    badArg name (off+2) "invalid option"
  else return [← info fn frame opts]

def registry : M Val := do
  let old ← stateGet "debug:registry"
  if !old.eqv .nil then return old
  let t ← allocTab [(.int 1,.bool false),(.int 2,.tab 0),(.int 3,.thread 0)]
  rawSet t (.str "_CLIBS") (← allocTab)
  let pkg ← getGlobal "package"
  rawSet t (.str "_LOADED") (← rawGet pkg (.str "loaded"))
  rawSet t (.str "_PRELOAD") (← rawGet pkg (.str "preload"))
  rawSet t (.str "_IO_input") (← get).input
  rawSet t (.str "_IO_output") (← get).output
  rawSet t (.str "FILE*") (← fileMeta)
  stateSet "debug:registry" t
  return t

def nativeWrapCell (i : Nat) : M Nat := do
  let key := "wrap:cell:" ++ toString i
  if let .int idx ← stateGet key then return idx.toNat
  let s ← get
  set {s with cells := s.cells.push (.thread i)}
  stateSet key (.int s.cells.size)
  return s.cells.size

def upCell (f : Val) (n : Int) : M (Option (String × Nat)) := do
  match f with
  | .fn i => cellFor i n
  | .native name =>
    if n == 1 then
      if let some i := LuaVM.BaseCoroutine.wrapId? name then return some ("", ← nativeWrapCell i)
    return none
  | _ => return none

def upvalue (name : String) (args : List Val) : M (List Val) := do
  let f ← needKind name args 1 "function"
  let n ← needInt name args 2
  if name == "debug.setupvalue" then
    let v ← requireArg name args 3
    let some (k,i) ← upCell f n | return []
    modify fun s => {s with cells := s.cells.setIfInBounds i v}
    return [.str k]
  if name == "debug.upvaluejoin" then
    let .fn i := f | badArg name 1 "Lua function expected"
    let some (k,_) ← cellFor i n | badArg name 2 "invalid upvalue index"
    let g ← needKind name args 3 "function"
    let .fn j := g | badArg name 3 "Lua function expected"
    let m ← needInt name args 4
    let some (_,newCell) ← cellFor j m | badArg name 4 "invalid upvalue index"
    bindCell i k newCell
    return []
  let info? ← upCell f n
  if name == "debug.upvalueid" then
    let some (_,i) := info? | return [.nil]
    return [.file (cellHandleBase+i)]
  else
    let some (k,i) := info? | return []
    return [.str k,(← get).cells[i]?.getD .nil]

def envFor (co : Val) (level : Nat) (frame : String) : M Env := do
  let s ← get
  if co.eqv (← LuaVM.BaseCoroutine.current) then
    if level != 1 || frame.startsWith "[C]:" then return []
    let fn ← findFn s frame
    let outer := match fn with
      | .fn i => (s.funcs[i]?.map Closure.env).getD []
      | _ => []
    return s.locals.reverse.filter fun p => !(p.1.startsWith "(co." || outer.contains p)
  let sites ← LuaVM.BaseCoroutine.prop co "sites"
  let ks := LuaVM.BaseCoroutine.thawEntries (← getTab sites).entries
  if level > 0 then
    if let some (.resumeAt (.fn i) _) := ks[level-1]? then
      if let some c := s.funcs[i]? then return c.env.reverse.filter fun p => !(p.1.startsWith "(co.")
  return []

def localVar (name : String) (args : List Val) : M (List Val) := do
  let isSet := name == "debug.setlocal"
  let (co,off) ← target args
  let mut newVal := Val.nil
  if isSet then newVal ← requireArg name args (off+3)
  let n ← needInt name args (off+2)
  let selector := atArg args (off+1)
  if !isSet && isFn selector then
    if let .fn id := selector then
      if let some cl := (← get).funcs[id]? then
        if n > 0 then return [(cl.params[n.toNat-1]?.map Val.str).getD .nil]
    return [.nil]
  let level ← needInt name args (off+1)
  let s ← get
  let trace ← traceFor s name co
  if level < 0 || level.toNat >= trace.length then badArg name (off+1) "level out of range"
  else if level == 0 && co.eqv (← LuaVM.BaseCoroutine.current) then
    if n <= 0 then return [.nil]
    let some value := args[n.toNat-1]? | return [.nil]
    return if isSet then [.str "(C temporary)"] else [.str "(C temporary)",value]
  else if n < 0 && level == 1 && co.eqv (← LuaVM.BaseCoroutine.current) then
    let idx := n.natAbs-1
    let some v := s.varargs[idx]? | return [.nil]
    if isSet then
      modify fun vm => {vm with varargs := vm.varargs.set idx newVal}
      return [.str "(vararg)"]
    return [.str "(vararg)",v]
  else
    let env ← envFor co level.toNat (trace[level.toNat]?.getD "")
    if n <= 0 then return [.nil]
    let some (k,idx) := env[n.toNat-1]? | return [.nil]
    if isSet then
      modify fun vm => {vm with cells := vm.cells.setIfInBounds idx newVal}
      return [.str k]
    return [.str k,s.cells[idx]?.getD .nil]

def hookKey : Val → String
  | .thread i => "debug:hook:" ++ toString i
  | _ => "debug:hook:0"

def hook (name : String) (args : List Val) : M (List Val) := do
  let (co,off) ← target args
  let key := hookKey co
  if name == "debug.gethook" then
    let t ← stateGet key
    if t.eqv .nil then return [.nil]
    return [← rawGet t (.int 1),← rawGet t (.int 2),← rawGet t (.int 3)]
  if (atArg args (off+1)).eqv .nil then
    stateSet key .nil
    modify fun s => {s with tracing := false,hookTicks := 0,hookCount := 0,hookLast := none}
  else
    let h ← needKind name args (off+1) "function"
    let raw ← needText name args (off+2)
    let m := String.ofList ("crl".toList.filter (fun c => raw.contains c))
    let count ← optInt name args (off+3) 0
    if m == "" && count <= 0 then stateSet key .nil
    else stateSet key (← LuaVM.BaseCoroutine.pack [h,.str m,.int count])
    modify fun s => {s with tracing := m != "" || count > 0, hookCount := count.toNat, hookTicks := 0, hookLast := none}
  return []

-- Optional evaluator integration point. Masked or recursively entered hooks
-- do nothing. The evaluator owns instruction counting and line transitions.
def fireHook (invoke : Invoke) (event : String) (line : Option Nat) : M Unit := do
  let slot := hookKey (← LuaVM.BaseCoroutine.current)
  let key := slot ++ ":active"
  let t ← stateGet slot
  if t.eqv .nil || (← stateGet key).truth then return ()
  let .str mask ← rawGet t (.int 2) | return ()
  let count ← rawGet t (.int 3)
  let yes := match event with
    | "call" | "tail call" => mask.contains 'c'
    | "return" => mask.contains 'r'
    | "line" => mask.contains 'l'
    | "count" => ((intOf? count).getD 0) > 0
    | _ => false
  if yes then
    let fn ← rawGet t (.int 1)
    stateSet key (.bool true)
    let r ← captureLua (invoke fn [.str event,(line.map (fun n => Val.int n)).getD .nil])
    stateSet key .nil
    match r with
    | .ok _ => return ()
    | .error (e,tr) => throw (.lua e tr)

def console (invoke : Invoke) : Nat → M (List Val)
  | 0 => pure []
  | fuel+1 => do
    modify fun s => {s with err := s.err ++ "lua_debug> "}
    let s ← get
    let some input := s.stdin | throw .needInput
    let chars := input.toList.drop s.inPos
    if chars.isEmpty then return []
    let line := chars.takeWhile (· != '\n')
    let advance := min chars.length (line.length+1)
    modify fun vm => {vm with inPos := s.inPos + advance}
    let cmd := String.ofList line
    if cmd == "cont" then return []
    let result ← captureLua (callFrom invoke "debug.debug" (.native "load") [.str cmd,.str "=(debug command)"])
    let err ← match result with
      | .error (e,_) => pure (some e)
      | .ok vs => do
        let f := vs.headD .nil
        if f.eqv .nil then pure (some (atArg vs 2))
        else match ← captureLua (callFrom invoke "debug.debug" f []) with
          | .error (e,_) => pure (some e)
          | .ok _ => pure none
    if let some e := err then
      modify fun vm => {vm with err := vm.err ++ (asText? e).getD "(error object is not a string)" ++ "\n"}
    console invoke fuel

def run (invoke : Invoke) (name : String) (args : List Val) : M (List Val) := do
  match name with
  | "debug.getregistry" => return [← registry]
  | "debug.getmetatable" => return [← actualMeta (← requireArg name args 1)]
  | "debug.setmetatable" =>
    let v ← requireArg name args 1
    let mt := atArg args 2
    if args.length < 2 || !(mt.eqv .nil || mt.kind == "table") then
      badArg name 2 "nil or table expected"
    else
      putMeta v mt
      return [v]
  | "debug.getinfo" => getInfo name args
  | "debug.traceback" => traceback name args
  | "debug.getupvalue" | "debug.setupvalue" | "debug.upvalueid" | "debug.upvaluejoin" => upvalue name args
  | "debug.getlocal" | "debug.setlocal" => localVar name args
  | "debug.gethook" | "debug.sethook" => hook name args
  | "debug.getuservalue" =>
    let _ ← optInt name args 2 1
    let _ ← requireArg name args 1
    return [.nil]
  | "debug.setuservalue" =>
    let _ ← optInt name args 3 1
    let v ← needKind name args 1 "userdata"
    if let .file i := v then
      if i >= cellHandleBase then badArg name 1 "full userdata expected"
    let _ ← requireArg name args 2
    return [.nil]
  | "debug.debug" =>
    let some s := (← get).stdin | throw .needInput
    console invoke (s.length+1)
  | _ => raiseVal name (.str ("unknown debug function '" ++ name ++ "'"))

end LuaVM.BaseDebug
