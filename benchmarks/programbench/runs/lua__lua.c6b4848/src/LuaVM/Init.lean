import LuaVM.Types
namespace LuaVM.Init
open LuaVM.Types

def prog := "/workspace/executable"
def banner := "Lua 5.5.1  Copyright (C) 1994-2026 Lua.org, PUC-Rio\n"
def usage := "usage: " ++ prog ++ " [options] [script [args]]\nAvailable options are:\n  -e stat   execute string 'stat'\n  -i        enter interactive mode after executing 'script'\n  -l mod    require library 'mod' into global 'mod'\n  -l g=mod  require library 'mod' into global 'g'\n  -v        show version information\n  -E        ignore environment variables\n  -W        turn warnings on\n  --        stop handling options\n  -         stop handling options and execute stdin\n"

inductive Action where
  | exec (code : String)
  | lib (name : String)
  | warnOn
  deriving Inhabited

structure Options where
  actions : List Action := []
  version : Bool := false
  interactive : Bool := false
  noenv : Bool := false
  hasCmd : Bool := false
  stop : Bool := false
  script : Option String := none
  scriptIx : Nat := 0
  deriving Inhabited

def getopt (args : List String) : Except String Options :=
  go {} 1 args
where
  go (o : Options) (ix : Nat) : List String → Except String Options
    | [] => .ok o
    | a :: as => Id.run do
      if a == "--" then
        return .ok {o with stop := true, script := as.head?, scriptIx := if as.isEmpty then 0 else ix+1}
      if a == "-" || !a.startsWith "-" then return .ok {o with script := some a, scriptIx := ix}
      if a == "-v" then return go {o with version := true} (ix+1) as
      if a == "-i" then return go {o with version := true, interactive := true} (ix+1) as
      if a == "-E" then return go {o with noenv := true} (ix+1) as
      if a == "-W" then return go {o with actions := o.actions ++ [.warnOn]} (ix+1) as
      if a.startsWith "-e" || a.startsWith "-l" then
        let exe := a.startsWith "-e"
        let add (x : String) := {o with actions := o.actions ++ [if exe then .exec x else .lib x], hasCmd := o.hasCmd || exe}
        if a.length > 2 then return go (add (a.drop 2).toString) (ix+1) as
        match as with
        | x::xs =>
          if !x.startsWith "-" then return go (add x) (ix+2) xs
        | [] => pure ()
        return .error ("'" ++ a ++ "' needs argument")
      return .error ("unrecognized option '" ++ a ++ "'")

def defaultPath := "/usr/local/share/lua/5.5/?.lua;/usr/local/share/lua/5.5/?/init.lua;/usr/local/lib/lua/5.5/?.lua;/usr/local/lib/lua/5.5/?/init.lua;./?.lua;./?/init.lua"
def defaultCPath := "/usr/local/lib/lua/5.5/?.so;/usr/local/lib/lua/5.5/loadall.so;./?.so"

def varSetting (env : List (String × String)) (name : String) := Id.run do
  for n in [name ++ "_5_5", name] do
    if let some v := env.lookup n then return some (n,v)
  return none

def pathOf (env : List (String × String)) (n df : String) := Id.run do
  let some (_,s) := varSetting env n | return df
  match s.splitOn ";;" with
  | pre :: r :: rs =>
    let tailStr := String.intercalate ";;" (r::rs)
    return (if pre == "" then "" else pre ++ ";") ++ df ++ (if tailStr == "" then "" else ";" ++ tailStr)
  | _ => return s

def functions (lib names : String) : List (Val × Val) :=
  (names.splitOn " ").map fun n => (.str n, .native (if lib == "" then n else lib ++ "." ++ n))

def globalNatives := "assert collectgarbage dofile error getmetatable ipairs load loadfile next pairs pcall print rawequal rawget rawlen rawset require select setmetatable tonumber tostring type warn xpcall"

def libs : List (String × String) := [
  ("math","abs acos asin atan ceil cos deg exp floor fmod frexp ldexp log max min modf rad random randomseed sin sqrt tan tointeger type ult"),
  ("table","concat create insert move pack remove sort unpack"),
  ("string","byte char dump find format gmatch gsub len lower match pack packsize rep reverse sub unpack upper"),
  ("io","close flush input lines open output popen read tmpfile type write"),
  ("os","clock date difftime execute exit getenv remove rename setlocale time tmpname"),
  ("coroutine","close create isyieldable resume running status wrap yield"),
  ("utf8","char codepoint codes len offset"),
  ("package","loadlib searchpath"),
  ("debug","debug gethook getinfo getlocal getmetatable getregistry getupvalue getuservalue sethook setlocal setmetatable setupvalue setuservalue traceback upvalueid upvaluejoin")]

def setup (args : List String) (o : Options) : M Unit := do
  setTab (.tab 0) {entries := functions "" globalNatives}
  setGlobal "_G" (.tab 0)
  setGlobal "_VERSION" (.str "Lua 5.5")
  let argTab ← allocTab <| (prog :: args).zipIdx.map fun (s,i) => (.int (Int.ofNat i - Int.ofNat o.scriptIx), .str s)
  setGlobal "arg" argTab
  let loaded ← allocTab [(.str "_G",.tab 0)]
  for (lib, names) in libs do
    let t ← allocTab (functions lib names)
    setGlobal lib t
    rawSet loaded (.str lib) t
  let math ← getGlobal "math"
  rawSet math (.str "pi") (.float (Float.ofBits 0x400921fb54442d18))
  rawSet math (.str "huge") (.float (Float.ofBits 0x7ff0000000000000))
  rawSet math (.str "mininteger") (.int (-9223372036854775808))
  rawSet math (.str "maxinteger") (.int 9223372036854775807)
  let lib ← getGlobal "io"
  for (name,i) in ["stdin","stdout","stderr"].zipIdx do rawSet lib (.str name) (.file i)
  let sMeta ← allocTab ((.str "__index", ← getGlobal "string") :: functions "string" "__add __sub __mul __mod __pow __div __idiv __unm")
  modify fun s => {s with stringMeta := sMeta, handles := #[⟨"stdin",0,"r",false⟩,⟨"stdout",0,"w",false⟩,⟨"stderr",0,"w",false⟩]}
  rawSet (← getGlobal "utf8") (.str "charpattern") (.str (byteText [91,0,45,127,194,45,253,93,91,128,45,191,93,42]))
  let pkg ← getGlobal "package"
  rawSet pkg (.str "loaded") loaded
  let preload ← allocTab
  rawSet pkg (.str "preload") preload
  modify fun s => {s with packageTable := pkg, loadedTable := loaded, preloadTable := preload}
  let searchers ← allocTab ((List.range 4).map (fun i => (.int (Int.ofNat (i+1)), .native ("package.searcher" ++ toString (i+1)))))
  rawSet pkg (.str "searchers") searchers
  let vars := (← get).environ
  let env := if o.noenv then [] else vars
  rawSet pkg (.str "path") (.str (pathOf env "LUA_PATH" defaultPath))
  rawSet pkg (.str "cpath") (.str (pathOf env "LUA_CPATH" defaultCPath))
  rawSet pkg (.str "config") (.str "/\n;\n?\n!\n-\n")

end LuaVM.Init
