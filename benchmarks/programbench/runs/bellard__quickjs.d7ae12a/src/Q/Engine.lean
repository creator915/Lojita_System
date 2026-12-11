import Q.Core
import Q.Numbers
import Q.Value
import Q.Scope
import Q.Access
import Q.Async
import Q.Binding
import Q.Ops
import Q.Lib
import Q.Parse
namespace Q.Engine
open Q.Core Q.Value Q.Scope Q.Access Q.Binding

def syntaxFail {α} (name msg whereAt : String) : M α := do
  let v ← newError name msg
  put v "stack" (.str (if whereAt == "" then "\n" else whereAt))
  throw (.exc v [])

def readSource (file : String) : M String := do
  let r ← perform (.read file)
  if r.errno != 0 then
    emit (file ++ ": " ++ Q.Lib.errorText r.errno ++ "\n") true
    throw (.stop 1)
  return (String.fromUTF8? r.bytes.toByteArray).getD ""

def runSource (ev : Eval) (file src : String) (mod := false) (nested := false) : M Val := do
  let tree ← match Q.Parse.parse src mod (← get).opts.strict with
    | .ok n => pure n
    | .error (e,l) => syntaxFail "SyntaxError" e ("    at " ++ file ++ ":" ++ toString l.line ++ ":" ++ toString l.col ++ "\n")
  let mut exports := Val.undef
  if mod then
    exports ← alloc {kind := "Module"}
    modify fun s => {s with modules := (file,exports) :: s.modules}
  let ex := exports
  saveCtx do
    let vm ← get
    let mut scope := if nested then vm.scope else [2,1]
    if mod then scope := [(← alloc {kind := "module"}).id,2,1]
    modify fun s => {s with
      scope
      exports := ex
      strict := mod || s.opts.strict || (tree.atN 0).text == "use strict"
      thisVal := if mod then .undef else if nested then s.thisVal else .ref 1
      files := putPair s.files file src
      frame := ⟨file,if mod then "<anonymous>" else "<eval>",{}⟩
      stack := if nested then s.frame::s.stack else []}
    let r ← ev tree
    return if mod then ex else r

def loadModule (ev : Eval) (path : String) : M Val := do
  let file := modulePath (← get).frame.file path
  if let some v := (← get).modules.lookup file then return v
  if file == "os" || file == "std" then
    let v ← Q.Lib.initLib file
    modify fun s => {s with modules := (file,v) :: s.modules}
    return v
  let r ← perform (.read file)
  if r.errno != 0 then syntaxFail "ReferenceError" ("could not load module filename '" ++ file ++ "'") ""
  runSource ev file ((String.fromUTF8? r.bytes.toByteArray).getD "") true

def publish (dest : Val) (localName publicName : String) (v : Val) : M Unit := do
  put dest publicName v
  let scope ← resolve localName
  if scope.isRef then
    put scope ("@export:" ++ localName) dest
    put scope ("@public:" ++ localName) (.str publicName)

def moduleOp (ev : Eval) (n : Node) : M Val := do
  let dest := (← get).exports
  if n.tag == "evalText" then return ← runSource ev "<input>" n.text false true
  if n.tag == "loadScript" then return ← runSource ev n.text (← readSource n.text)
  if n.tag == "loadModule" then return ← loadModule ev n.text
  if n.tag == "import" || n.tag == "exportList" then
    let m ← if n.text == "" then pure .undef else loadModule ev n.text
    for a in n.args do
      if a.tag == "*" then
        if n.tag == "import" then bindName a.text m "const"
        else if a.text != "" then put dest a.text m
        else
          for k in ← keys m do put dest k (← field m k)
      else
        let x ← if m.isU then lookup a.tag else field m a.tag
        if x.isU && !m.isU && ((← obj m).props.lookup a.tag).isNone then
          let file := modulePath (← get).frame.file n.text
          syntaxFail "SyntaxError" ("Could not find export '" ++ a.tag ++ "' in module '" ++ file ++ "'") ""
        if n.tag == "import" then
          bindName a.text x "const"
          let env ← resolve a.text
          put env ("@import:" ++ a.text) m
          put env ("@remote:" ++ a.text) (.str a.tag)
        else if m.isU then publish dest a.tag a.text x
        else put dest a.text x
  else
    let x := n.atN 0
    let v ← ev x
    if n.tag == "exportDefault" then put dest "default" v
    else if x.tag == "decl" then
      for a in x.args do
        let k := (a.atN 0).text
        publish dest k k (← lookup k)
    else publish dest x.text x.text (← lookup x.text)
  return .undef

def sequenceJS (ev : Eval) (xs : List Node) : M Val := do
  let mut v := Val.undef
  for a in xs do
    if a.tag == "funDecl" then discard (ev a)
    if a.tag == "decl" then
      for b in a.args do
        let lhs := b.atN 0
        if lhs.tag == "id" then
          if a.text == "var" then
            if (← resolve lhs.text).isU then bindName lhs.text .undef "var"
          else bindName lhs.text (.native "#tdz") "let"
  for a in xs do
    if a.tag != "funDecl" then v ← ev a
  return v

def callExpr (ev : Eval) (call : Call) (n : Node) : M Val := do
  let a := n.atN 0
  let mut fn := Val.undef
  let mut recv := Val.undef
  if a.tag == "get" then
    recv ← ev (a.atN 0)
    if recv.nil && a.text == "?." then return .undef
    let k ← keyOf (← ev (a.atN 1))
    here a.loc
    if (a.atN 0).text == "super" then
      fn ← getProp call (← field recv "prototype") k
      recv := (← get).thisVal
    else fn ← getProp call recv k
  else
    fn ← ev a
    if a.text == "super" then recv := (← get).thisVal
  if n.text == "?." && fn.nil then return .undef
  let vs ← evalList ev n.args.tail
  here n.loc
  call fn recv vs (n.tag == "new")

def binExpr (ev : Eval) (call : Call) (n : Node) : M Val := do
  let op := n.text
  let lhs := n.atN 0
  let rhs := n.atN 1
  let isAsn := Q.Parse.prec op == 2
  let a ← if op == "=" then pure .undef else ev lhs
  if ["&&","&&="].contains op && !truth a then return a
  if ["||","||="].contains op && truth a then return a
  if ["??","??="].contains op && !a.nil then return a
  let b ← ev rhs
  here n.loc
  if op == "instanceof" then return .bool (← instanceOf a b)
  let mut v := b
  if !["&&","||","??","=","&&=","||=","??="].contains op then
    v ← Q.Ops.binary (if isAsn then (op.dropEnd 1).toString else op) a b
  if isAsn then assign ev call lhs v ""
  return v

def unExpr (ev : Eval) (call : Call) (n : Node) : M Val := do
  let op := n.text
  let a := n.atN 0
  if op == "typeof" && a.tag == "id" then return .str (← typeOf (← lookup a.text false))
  if op == "delete" then
    if a.tag == "get" then return ← removeProp (← ev (a.atN 0)) (← keyOf (← ev (a.atN 1)))
    return .bool true
  let v ← ev a
  here n.loc
  if op == "++" || op == "--" then
    let step := match v with | .big _ => Val.big 1 | _ => natV 1
    let x ← Q.Ops.binary (if op == "++" then "+" else "-") v step
    assign ev call a x ""
    return if n.tag == "post" then v else x
  if op == "await" then
    if (← Q.Async.isPromise v) && (← Q.Async.pending v) then Q.Async.drain call
    return ← Q.Async.unwrap v
  if op == "yield" || op == "yield*" then
    let vs ← if op == "yield*" then iterable v else pure [v]
    modify fun s => {s with yields := vs.reverse ++ s.yields}
    return .undef
  Q.Ops.unary op v

def loopBody (ev : Eval) (body : Node) : M Bool := do
  try
    discard (ev body)
    return true
  catch
    | .cont => return true
    | .brk => return false
    | e => throw e

def loops (ev : Eval) (call : Call) (n : Node) : M Val := withScope do
  let a := n.atN 0
  let b := n.atN 1
  let c := n.atN 2
  if n.tag == "for" then
    discard (ev a)
    for i in [:2000000] do
      if b.tag != "" && (n.text != "do" || i > 0) then
        if !truth (← ev b) then break
      unless ← loopBody ev (n.atN 3) do break
      if a.tag == "decl" && a.text == "let" then
        let ids := (← get).scope
        let copy ← alloc (← obj (.ref (ids.headD 2)))
        modify fun s => {s with scope := copy.id::ids.tail}
      discard (ev c)
  else
    let xs ← ev b
    let vs ← if n.text == "of" then iterable xs else do pure ((← keys xs).map Val.str)
    for x in vs do
      let go ← withScope do
        assign ev call a x ""
        loopBody ev c
      if !go then break
  return .undef

def tryJS (ev : Eval) (call : Call) (n : Node) : M Val := do
  try
    ev (n.atN 0)
  catch
      | .exc v st =>
        if (n.atN 2).tag == "" then throw (.exc v st)
        setStack v st
        withScope do
          assign ev call (n.atN 1) v "let"
          ev (n.atN 2)
      | e => throw e
  finally
    if (n.atN 3).tag != "" then discard (ev (n.atN 3))

def switchJS (ev : Eval) (n : Node) : M Val := do
  let x ← ev (n.atN 0)
  let mut matched := false
  try
    for a in n.args.tail do
      if a.tag == "case" then
        if !matched then matched := a.text == "default" || equal x (← ev (a.atN 0))
      else if matched then discard (ev a)
  catch
    | .brk => pure ()
    | e => throw e
  return .undef

def evalNode (ev : Eval) (call : Call) (n : Node) : M Val := do
  let a := n.atN 0
  let b := n.atN 1
  let k := n.text
  match n.tag with
  | "program" | "seq" => sequenceJS ev n.args
  | "block" => withScope (sequenceJS ev n.args)
  | "id" => here n.loc; lookup k
  | "str" => return .str k
  | "num" =>
    let s := k.replace "_" ""
    if s.endsWith "n" then return .big ((Q.Numbers.parseBig (s.dropEnd 1).toString).getD 0)
    return .num (parseNum s)
  | "tpl" =>
    let mut s := ""
    for x in n.args do s := s ++ (← str (← ev x))
    return .str s
  | "re" =>
    let parts := k.splitOn "/"
    regex (String.intercalate "/" parts.dropLast) (parts.getLast?.getD "")
  | "hole" => return .native "#hole"
  | "array" => arrayV (← evalList ev n.args)
  | "object" =>
    let v ← objectV []
    for x in n.args do addEntry ev call v x
    return v
  | "fn" => makeFun n
  | "class" => makeClass ev call n
  | "get" =>
    let recv ← ev a
    if recv.nil && k == "?." then return .undef
    let key ← keyOf (← ev b)
    here n.loc
    getProp call recv key
  | "new" | "call" => callExpr ev call n
  | "bin" => binExpr ev call n
  | "post" | "un" => unExpr ev call n
  | "cond" => if truth (← ev a) then ev b else ev (n.atN 2)
  | "funDecl" | "classDecl" =>
    let v ← ev a
    bindName k v (if n.tag == "funDecl" then "fun" else "let")
    return v
  | "decl" =>
    for x in n.args do
      if k == "var" && (x.atN 1).tag == "" then continue
      let v ← ev (x.atN 1)
      assign ev call (x.atN 0) v k
    return .undef
  | "with" =>
    let x ← ev a
    saveCtx do
      modify fun s => {s with scope := x.id::s.scope}
      ev b
  | "switch" => switchJS ev n
  | "for" | "each" => loops ev call n
  | "try" => tryJS ev call n
  | "break" => throw .brk
  | "continue" => throw .cont
  | "return" => throw (.ret (← ev a))
  | "throw" => raise (← ev a)
  | "evalText" | "loadScript" | "loadModule" | "import" | "exportDefault" | "exportList" | "export" => moduleOp ev n
  | _ => return .undef

structure Engine where
  ev : Eval
  call : Call

def make : Nat → Engine
  | 0 => ⟨fun _ => failJS "InternalError" "stack overflow",fun _ _ _ _ => failJS "InternalError" "stack overflow"⟩
  | n+1 =>
    let e := make n
    ⟨evalNode e.ev e.call,applyFn e.ev e.call⟩

def engine := make 1200

end Q.Engine
