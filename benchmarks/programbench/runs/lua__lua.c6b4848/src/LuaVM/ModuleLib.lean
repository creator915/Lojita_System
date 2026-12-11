import LuaVM.Types
import LuaVM.Number
import LuaVM.ChunkLift
namespace LuaVM.ModuleLib
open LuaVM.Types LuaVM.Number

def shortName (s : String) : String := Id.run do
  if s.startsWith "=" then return (s.drop 1 |>.take 59).toString
  if s.startsWith "@" then
    let p := (s.drop 1).toString
    return if p.length <= 59 then p else "..." ++ (p.drop (p.length-56)).toString
  let head := ((s.splitOn "\n").headD "")
  let fragment := if head.length >= 45 || head != s then (head.take 45).toString ++ "..." else head
  return "[string \"" ++ fragment ++ "\"]"

def stripHead (data : String) : String := Id.run do
  let bom := byteText [239,187,191]
  let s := if data.startsWith bom then (data.drop 3).toString else data
  if s.startsWith "#" then return String.ofList (s.toList.dropWhile (· != '\n'))
  return s

def stdinRest : M String := do
  let s ← get
  let some text := s.stdin | throw .needInput
  modify fun v => {v with inPos := text.length}
  return (text.drop s.inPos).toString

def fileCode (name : Option String) : M (Except String (String × String)) := do
  match name with
  | none => return .ok ("stdin", stripHead (← stdinRest))
  | some p =>
    let some data ← readVirtual p | return .error (((← get).fileErrors.lookup p).getD ("cannot open " ++ p ++ ": No such file or directory"))
    return .ok (shortName ("@" ++ p), stripHead data)

def strVal? : Val → Option String
  | .str s => some s
  | .int i => some (toString i)
  | v@(.nan _) => some (showVal v)
  | .float f => some (showFloat f)
  | _ => none

def frameName (s : VM) (fallback : String) := if s.callHint == "" then "function '" ++ fallback ++ "'" else s.callHint

def modError {α : Type} (msg name : String) (withLoc : Bool := true) (extra : List String := []) : M α := do
  let s ← get
  let trace := if s.source == "" then ["[C]: in function '" ++ name ++ "'", "[C]: in ?"]
    else ["[C]: in " ++ frameName s name, whereAt s] ++ s.frames
  let pre := if withLoc && s.source != "" then loc s ++ ": " else ""
  throw (.lua (.str (pre ++ msg)) (extra ++ trace))

def checkArg (args : List Val) (i : Nat) (name expected : String) : M String := do
  if let some v := args[i]? then
    if let some str := strVal? v then return str
  let kind := ((args[i]?).map Val.kind).getD "no value"
  modError ("bad argument #" ++ toString (i+1) ++ " to '" ++ name ++ "' (" ++ expected ++ " expected, got " ++ kind ++ ")") name

def compileChunk (parse : Compile) (sourceName data mode : String) (env : Val) : M (Except String Val) := do
  let binary := data.startsWith (byteText [27])
  if !mode.contains (if binary then 'b' else 't') then
    return .error ("attempt to load a " ++ (if binary then "binary" else "text") ++ " chunk (mode is '" ++ mode ++ "')")
  if binary then return ← LuaVM.ChunkLift.loadBin shortName sourceName data env
  match parse sourceName data with
  | .error e => return .error e
  | .ok body =>
    let s ← get
    set {s with cells := s.cells.push env}
    let v ← makeFn {params := [], variadic := true, body, env := [("_ENV",s.cells.size)], source := sourceName, line := 0, chunk := true}
    return .ok v

def collectSource (invoke : Invoke) (f : Val) : Nat → String → M (Except String String)
  | 0, _ => return .error "reader function returned too many fragments"
  | n+1, acc => do
    let res ← invoke f []
    match res.headD Val.nil with
    | Val.nil => return .ok acc
    | v =>
      let some s := strVal? v | return ← modError "reader function must return a string" "load"
      if s == "" then return .ok acc
      collectSource invoke f n (acc ++ s)

def eitherLoad (r : Except String Val) : List Val := match r with
  | .ok v => [v]
  | .error e => [Val.nil, .str e]

def loadFn (parse : Compile) (invoke : Invoke) (args : List Val) : M (List Val) := do
  let arg := args[0]?.getD Val.nil
  let mut data := ""
  let mut name := "=(load)"
  if let some s := strVal? arg then
    data := s
    name := s
  else if arg.kind == "function" then
    let state ← get
    let ans ← try collectSource invoke arg 262144 "" catch
      | .lua val trace =>
        let msg := (strVal? val).getD ("(error object is a " ++ val.kind ++ " value)")
        let quiet := state.source == "[C]" || state.frames.any (fun s => s.endsWith "'pcall'" || s.endsWith "'xpcall'")
        let frames := if quiet || trace.isEmpty then "" else "\nstack traceback:" ++ String.join (trace.map (fun s => "\n\t" ++ s))
        pure (Except.error (msg ++ frames))
      | other => throw other
    match ans with
    | .ok s => data := s
    | .error e => return [Val.nil,.str e]
  else
    let kind := (args.head?.map Val.kind).getD "no value"
    modError ("bad argument #1 to 'load' (function expected, got " ++ kind ++ ")") "load"
  if !(args[1]?.getD Val.nil).eqv Val.nil then name ← checkArg args 1 "load" "string"
  let mode ← if (args[2]?.getD Val.nil).eqv Val.nil then pure "bt" else checkArg args 2 "load" "string"
  let display := if data.startsWith (byteText [27]) then
      if name.startsWith "@" || name.startsWith "=" then (name.drop 1).toString else if name.startsWith (byteText [27]) then "binary string" else name
    else shortName name
  return eitherLoad (← compileChunk parse display data mode (args[3]?.getD (.tab 0)))

def loadPath (parse : Compile) (invoke : Invoke) (name : String) (args : List Val) : M (List Val) := do
  let p ← if (args[0]?.getD Val.nil).eqv Val.nil then pure none else some <$> checkArg args 0 name "string"
  let code ← fileCode p
  let mode ← if name == "dofile" || (args[1]?.getD Val.nil).eqv Val.nil then pure "bt" else checkArg args 1 name "string"
  let env := if name == "dofile" then Val.tab 0 else (args[2]?.getD (.tab 0))
  let r ← match code with
    | .ok (src,ss) => compileChunk parse src ss mode env
    | .error e => pure (.error e)
  if name == "loadfile" then return eitherLoad r
  match r with
  | .ok v => invoke v []
  | .error e => modError e name false

def findPath (name paths sep repl : String) : M (Except String String) := do
  let name := if sep == "" then name else name.replace sep repl
  let mut failures := []
  for pattern in paths.splitOn ";" do
    let file := pattern.replace "?" name
    if (← readVirtual file).isSome then return .ok file
    failures := ("no file '" ++ file ++ "'") :: failures
  return .error (String.intercalate "\n\t" failures.reverse)

def pkgSearcher (parse : Compile) (name fn : String) : M (List Val) := do
  let pkg := (← get).packageTable
  if fn == "package.searcher1" then
    let v ← rawGet (← get).preloadTable (.str name)
    if !v.eqv Val.nil then return [v, .str ":preload:"]
    return [.str ("no field package.preload['" ++ name ++ "']")]
  let luaFile := fn == "package.searcher2"
  let root := fn == "package.searcher4"
  if root && !name.contains '.' then return []
  let key := if luaFile then "path" else "cpath"
  let paths ← rawGet pkg (.str key)
  let some paths := strVal? paths | modError ("'package." ++ key ++ "' must be a string") "require" false
  let r ← findPath (if root then (name.splitOn ".").headD name else name) paths "." "/"
  match r with
  | .error msg => return [.str msg]
  | .ok file =>
    if !luaFile then return [.str ("no module '" ++ name ++ "' in file '" ++ file ++ "'")]
    let data := (← readVirtual file).getD ""
    let res ← compileChunk parse (shortName ("@" ++ file)) (stripHead data) "bt" (.tab 0)
    match res with
    | .ok fn => return [fn, .str file]
    | .error e => modError ("error loading module '" ++ name ++ "' from file '" ++ file ++ "':\n\t" ++ e) "require" false ["[C]: in ?"]

def requireMod (parse : Compile) (invoke : Invoke) (name : String) : M (List Val) := do
  let pkg := (← get).packageTable
  let loaded := (← get).loadedTable
  let last ← rawGet loaded (.str name)
  if last.truth then return [last]
  let search ← rawGet pkg (.str "searchers")
  let .tab _ := search | modError "'package.searchers' must be a table" "require" false
  let mut msgs := []
  for ix in List.range (← rawLen search) do
    let fn ← rawGet search (.int (Int.ofNat (ix+1)))
    let r ← match fn with
      | .native n => if n.startsWith "package.searcher" then pkgSearcher parse name n else invoke fn [.str name]
      | _ => invoke fn [.str name]
    let f := r.headD Val.nil
    if f.kind == "function" then
      let data := r[1]?.getD Val.nil
      let vs ← invoke f [.str name,data]
      let m := vs.headD Val.nil
      if !m.eqv Val.nil then rawSet loaded (.str name) m
      else if (← rawGet loaded (.str name)).eqv Val.nil then rawSet loaded (.str name) (.bool true)
      return [← rawGet loaded (.str name),data]
    if let .str e := f then msgs := e :: msgs
  modError ("module '" ++ name ++ "' not found:" ++ String.join (msgs.reverse.map (fun s => "\n\t" ++ s))) "require"

def run (parse : Compile) (invoke : Invoke) (name : String) (args : List Val) : M (List Val) := do
  if name == "load" then loadFn parse invoke args
  else if name == "loadfile" || name == "dofile" then loadPath parse invoke name args
  else if name == "require" then requireMod parse invoke (← checkArg args 0 name "string")
  else if name == "package.searchpath" then
    let path ← checkArg args 1 name "string"
    let modName ← checkArg args 0 name "string"
    match ← findPath modName path ((args[2]?.bind strVal?).getD ".") ((args[3]?.bind strVal?).getD "/") with
    | .ok s => return [.str s]
    | .error e => return [Val.nil,.str e]
  else if name == "package.loadlib" then
    let p ← checkArg args 0 name "string"
    return [Val.nil,.str (p ++ ": cannot open shared object file: No such file or directory"),.str "open"]
  else
    pkgSearcher parse (← checkArg args 0 name "string") name

end LuaVM.ModuleLib
