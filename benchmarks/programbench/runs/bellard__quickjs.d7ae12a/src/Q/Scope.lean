import Q.Core
import Q.Value
namespace Q.Scope
open Q.Core Q.Value

def here (l : Loc) : M Unit :=
  modify fun vm => {vm with frame := {vm.frame with loc := l}}

def withScope {α : Type} (body : M α) : M α := do
  let old := (← get).scope
  let v ← alloc {kind := "block"}
  modify fun s => {s with scope := v.id::old}
  try body finally modify fun s => {s with scope := old}

def resolve (k : String) : M Val := do
  for id in (← get).scope do
    if ((← obj (.ref id)).props.lookup k).isSome then return .ref id
  return .undef

def unknown {α} (k : String) : M α := failJS "ReferenceError" ("'" ++ k ++ "' is not defined")

def lookup (k : String) (check := true) : M Val := do
  match k with
  | "this" => return (← get).thisVal
  | "new.target" => return (← get).newTarget
  | "true" => return .bool true
  | "false" => return .bool false
  | "null" => return .null
  | "import" => return .native "import"
  | _ =>
    let x ← resolve k
    if x.isU then
      if check then unknown k else return .undef
    else
      let env ← obj x
      let remote := property env ("@import:" ++ k)
      if remote.isRef then return ← field remote (rawStr (property env ("@remote:" ++ k)))
      let v := property env k
      if equal v (.native "#tdz") then failJS "ReferenceError" (k ++ " is not initialized")
      return v

def inferName (x : Val) (k : String) : M Unit := do
  if x.isRef && (← callable x) && (← fname x) == "" then put x "name" (.str k)

def bindName (k : String) (x : Val) (style : String) : M Unit := do
  let vm ← get
  let mut v := Val.ref (vm.scope.headD 1)
  if style == "var" || style == "fun" then
    for i in vm.scope do
      if ["call","module","global"].contains (← obj (.ref i)).kind then v := .ref i; break
  if style == "" then
    v ← resolve k
    if v.isU then
      if vm.strict then unknown k
      v := .ref 1
    if (← obj v).consts.contains k then typeErr ("'" ++ k ++ "' is read-only")
  if k != "this" && k != "arguments" && k != "super" then inferName x k
  put v k x
  if style == "" then
    let env ← obj v
    let dest := property env ("@export:" ++ k)
    if dest.isRef then put dest (rawStr (property env ("@public:" ++ k))) x
  if style == "const" then changeObj v fun o => {o with consts := k::o.consts}

def setStack (v : Val) (st : List Frame) : M Unit := do
  if v.isRef && (← kindOf v) == "Error" && (← field v "stack").isU then
    let stack := stackStr st (← get).opts.strip
    put v "stack" (.str stack)
    changeObj v fun o => {o with hidden := "stack" :: o.hidden}

def newError (name msg : String) : M Val := do
  let st ← get
  let v ← alloc {kind := "Error", props := [("name",.str name),("message",.str msg)], hidden := ["name","message"]}
  setStack v (st.frame :: st.stack)
  return v

def raise {α} (v : Val) : M α := do
  let s ← get
  throw (.exc v (s.frame :: s.stack))

def saveCtx {α} (body : M α) : M α := do
  let s ← get
  let scope := s.scope
  let stack := s.stack
  let frame := s.frame
  let thisVal := s.thisVal
  let strict := s.strict
  let newTarget := s.newTarget
  let exports := s.exports
  try body finally modify fun t => {t with scope,stack,frame,thisVal,strict,newTarget,exports}

def keyOf (v : Val) : M String := do
  if let .sym s := v then return "@sym:" ++ s
  str v

def makeFun (n : Node) : M Val := do
  let s ← get
  let ps := n.atN 0
  let flags := ps.text
  let src := (s.files.lookup s.frame.file).getD ""
  let stop := (n.atN 2).loc.pos
  let source := if s.opts.stripSource || s.opts.strip then "function " ++ n.text ++ "() {\n    [native code]\n}"
    else (String.ofList ((src.toList.drop n.loc.pos).take (stop - n.loc.pos))).trimAscii.toString
  let v ← alloc {
    kind := "Function", code := n, scope := s.scope, file := s.frame.file, strict := s.strict,
    data := s.thisVal, props := [("name",.str n.text),("length",natV (ps.args.takeWhile (fun x => x.tag != "spread" && x.tag != "bin")).length),
      ("@source",.str source),("@flags",.str flags)],hidden := ["name","length","prototype"]}
  if !flags.contains "arrow" then
    let p ← alloc {props := [("constructor",v)],hidden := ["constructor"]}
    put v "prototype" p
  return v

def regex (pat flags : String) : M Val := do
  let p := if pat == "" then "(?:)" else pat
  let fs := String.ofList ("dgimsuvy".toList.filter fun c => flags.contains c)
  let ps := [("source",Val.str p),("flags",.str fs),("lastIndex",natV 0)] ++
    (["hasIndices","global","ignoreCase","multiline","dotAll","unicode","unicodeSets","sticky"].zip "dgimsuvy".toList).map
       fun (k,c) => (k,.bool (flags.contains c))
  alloc {kind := "RegExp",props := ps,hidden := ps.map Prod.fst}

def modulePath (file spec : String) : String := Id.run do
  if !spec.startsWith "./" && !spec.startsWith "../" then return spec
  let mut path := (file.splitOn "/").dropLast
  for x in spec.splitOn "/" do
    if x == "." then continue
    if x == ".." && !path.isEmpty && path.getLast? != some ".." then path := path.dropLast
    else path := path ++ [x]
  return String.intercalate "/" path

end Q.Scope
