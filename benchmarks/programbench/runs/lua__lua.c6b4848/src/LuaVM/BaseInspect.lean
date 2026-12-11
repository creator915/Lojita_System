import LuaVM.Types
import LuaVM.BaseCore
import LuaVM.BaseCoroutine
namespace LuaVM.BaseInspect

open LuaVM.Types LuaVM.BaseCore

def introduced : Node → List String
  | .localBind names _ => names
  | .localFun n _ => [n]
  | .atLine _ x => introduced x
  | _ => []

-- A closure's saved lexical environment includes more cells than the
-- function actually references. Recover upvalues by following free uses,
-- with locals entering scope *after* their initializing expressions.
def uses : Nat → List String → Node → List String
  | 0, _, _ => []
  | fuel+1, bound, node =>
    let sub := uses fuel bound
    match node with
    | .var n => if bound.contains n then [] else [n]
    | .one x | .unary _ x | .atLine _ x => sub x
    | .binary _ a b | .index a b | .whileDo a b => sub a ++ sub b
    | .call f xs | .method f _ xs => sub f ++ xs.flatMap sub
    | .table fs => fs.flatMap fun (k,v) => k.toList.flatMap sub ++ sub v
    | .func ps _ b => uses fuel (ps ++ bound) b
    | .block xs =>
      (xs.foldl (fun (names,parts) x =>
        (introduced x ++ names, uses fuel names x :: parts)) (bound,[])).2.reverse.flatten
    | .ret xs | .localBind _ xs => xs.flatMap sub
    | .assign xs ys => (xs ++ ys).flatMap sub
    | .localFun n fn => uses fuel (n::bound) fn
    | .ite branches other => branches.flatMap (fun (x,b) => sub x ++ sub b) ++ sub other
    | .repeatDo body test =>
      let names := match body with | .block xs => xs.flatMap introduced | n => introduced n
      sub body ++ uses fuel (names ++ bound) test
    | .forNum n a b c d => sub a ++ sub b ++ sub c ++ uses fuel (n::bound) d
    | .forIn ns xs b => xs.flatMap sub ++ uses fuel (ns ++ bound) b
    | _ => []

def upNames (c : Closure) : List String := Id.run do
  let mut answer := if c.chunk then ["_ENV"] else []
  for n in uses 512 c.params c.body do
    let k := if c.env.any (fun p => p.1 == n) then n else "_ENV"
    if !answer.contains k then answer := answer ++ [k]
  return answer

def bindCell (f : Nat) (key : String) (id : Nat) : M Unit := do
  let s ← get
  if let some c := s.funcs[f]? then
    let env := (key,id) :: c.env.filter fun p => p.1 != key
    set {s with funcs := s.funcs.setIfInBounds f {c with env}}

def cellFor (f : Nat) (n : Int) : M (Option (String × Nat)) := do
  let s ← get
  let some cl := s.funcs[f]? | return none
  if n <= 0 then return none
  let some key := (upNames cl)[n.toNat-1]? | return none
  if let some pair := cl.env.find? (fun p => p.1 == key) then return some pair
  let i := s.cells.size
  set {s with cells := s.cells.push (.tab 0)}
  bindCell f key i
  return some (key,i)

def lineNumbers : Nat → Node → List Nat
  | 0, _ => []
  | fuel+1, node =>
    let loop := lineNumbers fuel
    match node with
    | .atLine l x => l :: loop x
    | .block xs | .localBind _ xs | .ret xs => xs.flatMap loop
    | .ite bs e => bs.flatMap (fun (a,b) => loop a ++ loop b) ++ loop e
    | .assign as bs => (as ++ bs).flatMap loop
    | .forNum _ a b c d => [a,b,c,d].flatMap loop
    | .whileDo a b | .repeatDo a b | .binary _ a b | .index a b => loop a ++ loop b
    | .forIn _ xs b => xs.flatMap loop ++ loop b
    | .call f xs | .method f _ xs => loop f ++ xs.flatMap loop
    | .one x | .unary _ x => loop x
    | .table fs => fs.flatMap fun (k,v) => k.toList.flatMap loop ++ loop v
    | _ => []

def traceFor (s : VM) (fn : String) (co : Val) : M (List String) := do
  if co.eqv (← LuaVM.BaseCoroutine.current) then return nativeStack s fn
  LuaVM.BaseCoroutine.savedTrace co

def frameLabel (frame : String) : String := (frame.splitOn ": ").getLast?.getD ""
def frameSource (frame : String) : String :=
  let parts := ((lineLoc frame).getD "").splitOn ":"
  ":".intercalate parts.dropLast

def frameLine (frame : String) : Int :=
  (((((lineLoc frame).getD "").splitOn ":").getLast?.getD "").toInt?).getD (-1)

def nameParts (label : String) : String × Option String :=
  let desc := if label.startsWith "in " then (label.drop 3).toString else label
  let parts := desc.splitOn "'"
  match parts[1]? with
  | some name =>
    let what := (parts.headD "").trimAscii.toString
    (if what == "function" then "" else what, some name)
  | none => ("",none)

def findFn (s : VM) (frame : String) : M Val := do
  let (what,n) := nameParts (frameLabel frame)
  let c := frame.startsWith "[C]:"
  if let some key := n then
    if !c && what != "global" then
      if let some (_,i) := s.locals.find? (fun p => p.1 == key) then
        if let some (.fn j) := s.cells[i]? then return .fn j
    let g ← getGlobal key
    if (c && g.kind == "function") || (!c && (match g with | .fn _ => true | _ => false)) then return g
    if c then return .native key
  if c then return .native "?"
  let src := frameSource frame
  let ln := frameLine frame
  let main := frameLabel frame == "in main chunk"
  let mut best := Val.nil
  let mut first := 0
  for (f,i) in s.funcs.toList.zipIdx do
    if f.source == src && f.chunk == main && (main || (Int.ofNat f.line <= ln && f.line >= first)) then
      best := .fn i
      first := f.line
  return best

def sourcePair (s : String) : String × String :=
  if s.startsWith "@" || s.startsWith "=" then (s,(s.drop 1).toString)
  else if s.startsWith "[string \"" && s.endsWith "\"]" then
    (((s.drop 9).dropEnd 2).toString,s)
  else if s.startsWith "(" || s == "stdin" then ("=" ++ s,s)
  else ("@" ++ s,s)

def info (fn : Val) (frame : Option String) (opts : String) : M Val := do
  let s ← get
  let cl := match fn with | .fn i => s.funcs[i]? | _ => none
  let label := frameLabel (frame.getD "")
  let c := match frame with
    | some l => l.startsWith "[C]:"
    | none => (match fn with | .native _ => true | _ => false)
  let main := label == "in main chunk" || (cl.map Closure.chunk).getD false
  let lines := (cl.map (fun f => lineNumbers 512 f.body)).getD []
  let t ← allocTab
  let field := fun (k : String) (v : Val) => rawSet t (.str k) v
  if opts.contains 'S' then
    let file := (cl.map Closure.source).getD (frameSource (frame.getD ""))
    let (src,short) := if c then ("=[C]","[C]") else sourcePair file
    let start := if c then (-1 : Int) else if main then 0 else Int.ofNat ((cl.map Closure.line).getD 0)
    let last := if c || main then start else max start (Int.ofNat (lines.foldl max 0))
    field "source" (.str src)
    field "short_src" (.str short)
    field "linedefined" (.int start)
    field "lastlinedefined" (.int last)
    field "what" (.str (if c then "C" else if main then "main" else "Lua"))
  if opts.contains 'l' then field "currentline" (.int (frame.map frameLine |>.getD (-1)))
  if opts.contains 'n' then
    let (kind,n) := nameParts label
    field "namewhat" (.str kind)
    if let some k := n then field "name" (.str k)
  if opts.contains 'u' then
    let nups := match fn with
      | .native n => if (LuaVM.BaseCoroutine.wrapId? n).isSome then 1 else 0
      | _ => ((cl.map upNames).getD []).length
    field "nups" (.int nups)
    field "nparams" (.int ((cl.map Closure.params).getD []).length)
    field "isvararg" (.bool (c || main || (cl.map Closure.variadic).getD false))
  if opts.contains 't' then field "istailcall" (.bool false)
  if opts.contains 'r' then
    field "ftransfer" (.int 0)
    field "ntransfer" (.int 0)
  if opts.contains 'f' then field "func" fn
  if opts.contains 'L' && !c then
    let active ← allocTab
    for l in lines do rawSet active (.int (Int.ofNat l)) (.bool true)
    field "activelines" active
  return t

end LuaVM.BaseInspect
