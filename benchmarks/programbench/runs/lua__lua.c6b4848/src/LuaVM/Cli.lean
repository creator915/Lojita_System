import LuaVM.Types
import LuaVM.Number
import LuaVM.Init
import LuaVM.ModuleLib
namespace LuaVM.Cli
open LuaVM.Types LuaVM.Init

structure Language where
  parse : Compile
  eval : Node → M (List Val)
  invoke : Invoke
  finalize : M Unit := pure ()

inductive After where
  | exitWith (code : UInt32)
  | prompt (pending : String) (eofErr : String)
  deriving Inhabited

def appendOut (x : String) : M Unit := modify fun s => {s with out := s.out ++ x}
def appendErr (x : String) : M Unit := modify fun s => {s with err := s.err ++ x}

def errText (v : Val) (trace : List String) := Id.run do
  let msg := match v with
    | .str s => s
    | .int i => toString i
    | .nan _ => LuaVM.Number.showVal v
    | .float f => LuaVM.Number.showFloat f
    | _ => "(error object is a " ++ v.kind ++ " value)"
  let t := if trace.length > 21 then trace.take 10 ++ ["...\t(skipping " ++ toString (trace.length-21) ++ " levels)"] ++ trace.drop (trace.length-11) else trace
  let diag := if trace.isEmpty then "" else "\nstack traceback:" ++ String.join (t.map (fun s => "\n\t" ++ s))
  return (msg.splitOn (String.singleton (Char.ofNat 0))).headD "" ++ diag ++ "\n"

def message {α : Type} (s : String) : M α := throw (.lua (.str s) [])

def executeTree (lang : Language) (src : String) (tree : Node) (args : List Val := []) : M (List Val) := do
  let s ← get
  set {s with locals := [], varargs := args, line := 1, source := src, frame := "in main chunk", frames := ["[C]: in ?"], callHint := ""}
  bindLocal "_ENV" (.tab 0)
  lang.eval tree

def execute (lang : Language) (src text : String) (args : List Val := []) : M Unit := do
  if text.startsWith (byteText [27]) then
    match ← LuaVM.ModuleLib.compileChunk lang.parse src text "bt" (.tab 0) with
    | .error e => message e
    | .ok v => let _ ← lang.invoke v args; return ()
  match lang.parse src text with
  | .error e => message e
  | .ok t => let _ ← executeTree lang src t args; pure ()

def scriptArgs : M (List Val) := do
  let argTab ← getGlobal "arg"
  let .tab _ := argTab | message "'arg' is not a table"
  (List.range (← rawLen argTab)).mapM fun i => rawGet argTab (.int (Int.ofNat (i+1)))

def execFile (lang : Language) (p : Option String) (passArgs : Bool) : M Unit := do
  match ← LuaVM.ModuleLib.fileCode p with
  | .error e => message e
  | .ok (src,c) =>
    if c.startsWith (byteText [27]) then
      match ← LuaVM.ModuleLib.compileChunk lang.parse src c "bt" (.tab 0) with
      | .error msg => message msg
      | .ok v =>
        let args ← if passArgs then scriptArgs else pure []
        let _ ← lang.invoke v args
    else
      match lang.parse src c with
      | .error msg => message msg
      | .ok t =>
        let args ← if passArgs then scriptArgs else pure []
        let _ ← executeTree lang src t args

def loadLibrary (lang : Language) (x : String) : M Unit := do
  let parts := x.splitOn "="
  let (globalName,modName) := match parts with
    | g::m::ms => (g,String.intercalate "=" (m::ms))
    | _ => ((x.splitOn "-").headD x, x)
  modify fun s => {s with source := "", frame := "in ?", frames := [], callHint := "function 'require'"}
  let vals ← lang.invoke (← getGlobal "require") [.str modName]
  setGlobal globalName (vals.headD .nil)

def start (lang : Language) (args : List String) (tty : Bool) : M After := do
  let .ok o := getopt args | match getopt args with
    | .ok _ => return .exitWith 1
    | .error e => appendErr (prog ++ ": " ++ e ++ "\n" ++ usage); return .exitWith 1
  setup args o
  if o.version then appendOut banner
  if !o.noenv then
    if let some (key,initCode) := varSetting (← get).environ "LUA_INIT" then
      modify fun s => {s with warnings := true}
      if initCode.startsWith "@" then execFile lang (some (initCode.drop 1).toString) false
      else execute lang key initCode
  modify fun s => {s with warnings := false}
  for action in o.actions do
    match action with
    | .exec c => execute lang "(command line)" c
    | .lib n => loadLibrary lang n
    | .warnOn => modify fun s => {s with warnings := true}
  if let some p := o.script then
    execFile lang (if p == "-" && !o.stop then none else some p) true
  let implicitInput := o.script.isNone && !o.hasCmd && !o.version
  if o.interactive || (implicitInput && tty) then
    if !o.version then appendOut banner
    return .prompt "" ""
  if implicitInput then
    try execFile lang none false
    catch
      | .lua v t => appendErr (prog ++ ": " ++ errText v t)
      | e => throw e
  return .exitWith 0

def lineHasLocal : Node → Bool
  | .atLine _ (.localBind ..) | .atLine _ (.localFun ..) | .localBind .. | .localFun .. => true
  | _ => false

def topHasLocal : Node → Bool
  | .block xs => xs.any lineHasLocal
  | .atLine _ (.block xs) => xs.any lineHasLocal
  | _ => false

def repl (lang : Language) (line pending : String) : M After := do
  let src := if pending == "" then line else pending ++ "\n" ++ line
  let parsed := if pending != "" then lang.parse "stdin" src else
    match lang.parse "stdin" ("return " ++ src ++ ";") with
    | .ok e => .ok e
    | .error _ => lang.parse "stdin" src
  match parsed with
  | .ok tree =>
    if topHasLocal tree then appendErr "warning: locals do not survive across lines in interactive mode\n"
    let args ← executeTree lang "stdin" tree
    if !args.isEmpty then
      let _ ← lang.invoke (← getGlobal "print") args
      pure ()
    return .prompt "" ""
  | .error msg =>
    if msg.endsWith "<eof>" then return .prompt src msg
    appendErr (msg ++ "\n")
    return .prompt "" ""

def promptText (next : After) : M String := do
  let .prompt pending _ := next | return ""
  let v ← getGlobal (if pending == "" then "_PROMPT" else "_PROMPT2")
  return (LuaVM.ModuleLib.strVal? v).getD (if pending == "" then "> " else ">> ")

end LuaVM.Cli
