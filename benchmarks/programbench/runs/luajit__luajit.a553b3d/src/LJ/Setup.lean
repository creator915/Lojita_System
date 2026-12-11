import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LJ.Types
import LJ.Options
import LJ.Numeric
import LJ.Parse
import LJ.Foreign
import LJ.Strings
import LJ.Core
import LJ.Ops
import LJ.Eval
import LJ.SystemIO
import LJ.Tables
import LJ.Runner
import LJ.Inspect
import LJ.Env
namespace LJ.Setup
open LojitaCtx.Posix LJ.Types LJ.Core LJ.Ops LJ.Eval LJ.SystemIO

def baseNames := ["assert","collectgarbage","dofile","error","gcinfo","getfenv","getmetatable",
  "ipairs","load","loadfile","loadstring","module","newproxy","next","pairs","pcall","print",
  "rawequal","rawget","rawset","require","select","setfenv","setmetatable","tonumber","tostring",
  "type","unpack","xpcall"]

def qualify (mod : String) (ns : List String) := ns.map (mod ++ "." ++ ·)

def libraryNames :=
  LJ.Numeric.names ++ LJ.Strings.names ++ LJ.Env.names ++ LJ.Inspect.names ++ LJ.Foreign.names ++
  ["string.dump","jit.opt.start","ffi.typeinfo"] ++
  qualify "string.buffer" ["new","encode","decode"] ++
  qualify "table" ["concat","foreach","foreachi","getn","insert","maxn","move","remove","sort"] ++
  qualify "coroutine" ["create","resume","running","status","wrap","yield","isyieldable"] ++
  qualify "io" ["close","flush","input","lines","open","output","popen","read","tmpfile","type","write"] ++
  qualify "package" ["loadlib","searchpath","seeall"] ++
  qualify "jit" ["attach","flush","off","on","security","status"]

def luaPath := "./?.lua;/usr/local/share/luajit-2.1/?.lua;/usr/local/share/lua/5.1/?.lua;/usr/local/share/lua/5.1/?/init.lua"
def cPath := "./?.so;/usr/local/lib/lua/5.1/?.so;/usr/local/lib/lua/5.1/loadall.so"

def configPath (env : List (String × String)) (key d : String) :=
  ((env.lookup key).getD d).replace ";;" (";" ++ d ++ ";")

def moduleTable (mod : String) : M V := do
  let t ← newTable
  for name in libraryNames do
    let tag := mod ++ "."
    if name.startsWith tag then
      let key := (name.drop tag.length).toString
      if !key.contains '.' then storeField t key (.builtin name)
  if mod == "ffi" || mod == "jit" then
    storeField t "arch" (.str "x64")
    storeField t "os" (.str "Linux")
  if mod == "ffi" then storeField t "C" (arg (← foreignOp "ffi.C" []))
  return t

def standard (mod : String) : M V := do
  let t ← moduleTable mod
  storeField (← get).loaded mod t
  if !mod.contains '.' then global mod t
  return t

def preloadModule (mod : String) : M V := do
  if mod == "table.new" || mod == "table.clear" then
    let fn := V.builtin mod
    storeField (← glob "table") (mod.drop 6).toString fn
    return fn
  moduleTable mod

def setup (args : List String) (idx : Nat) (ignoreEnv : Bool) : M Unit := do
  global "_G" (.tbl 0)
  global "_VERSION" (.str "Lua 5.1")
  let a ← newTable
  for (s,i) in args.zipIdx do put a (.int ((Int.ofNat i)-idx)) (.str s)
  global "arg" a
  for name in baseNames do global name (.builtin name)
  let loaded ← newTable
  let preload ← newTable
  modify fun s => {s with loaded,preload}
  storeField loaded "_G" (.tbl 0)
  for name in ["ffi","jit.profile","jit.util","string.buffer","table.clear","table.new"] do
    storeField preload name (.builtin ("open:" ++ name))
  let p ← standard "package"
  storeField p "loaded" loaded
  storeField p "preload" preload
  storeField p "loaders" (← arrayTable ([1,2,3,4].map fun i => .builtin ("loader:" ++ toString i)))
  storeField p "config" (.str "/\n;\n?\n!\n-\n")
  let environ := (← get).environ
  let env := if ignoreEnv then [] else environ
  storeField p "path" (.str (configPath env "LUA_PATH" luaPath))
  storeField p "cpath" (.str (configPath env "LUA_CPATH" cPath))
  let strlib ← standard "string"
  let mt ← newTable
  storeField mt "__index" strlib
  modify fun s => {s with strs := strlib, strMeta := mt}
  let mathlib ← standard "math"
  storeField mathlib "pi" (.num 3.141592653589793)
  storeField mathlib "huge" (.num LJ.Numeric.infinity)
  let io ← standard "io"
  for (n,i) in ["stdin","stdout","stderr"].zipIdx do storeField io n (fileVal i)
  let jit ← standard "jit"
  storeField jit "version" (.str LJ.Options.versionName)
  storeField jit "version_num" (.nat 20199)
  storeField jit "opt" (← standard "jit.opt")
  for name in ["table","os","coroutine","debug","bit"] do
    let _ ← standard name

def asStr (v : V) (d := "") := match v with | .str s => s | _ => d

def jitControl (kind cmd : String) : M (Option String) := do
  match LJ.Options.control (← get).jit kind cmd with
  | .error e => return some e
  | .ok j =>
    modify fun s => {s with jit := j, traceCount := if cmd == "flush" then 0 else s.traceCount}
    return none

def jitLib (call : Call) (name : String) (args : Vs) : M Vs := do
  let a := arg args
  let b := arg args 1
  match name with
  | "jit.attach" =>
    if a.ty != "function" then
      let ty := if args.isEmpty then "no value" else a.ty
      err ("bad argument #1 to 'attach' (function expected, got " ++ ty ++ ")") "attach"
    if b == .nil then modify fun s => {s with hooks := s.hooks.filter (·.2 != a)}
    else
      let event := asStr b
      modify fun s => {s with hooks := (event,a)::s.hooks.filter (·.1 != event)}
    return []
  | "jit.status" => return LJ.Options.status (← get).jit
  | "jit.opt.start" =>
    let opts ← args.mapM showV
    for opt in (if opts.isEmpty then [""] else opts) do
      if let some e ← jitControl "O" opt then err e "start"
    return []
  | "jit.security" =>
    let k := asStr a
    if ["prng","strid","strhash","mcode"].contains k then return [.nat 1]
    err ("bad argument #1 to 'security' (invalid option '" ++ k ++ "')") "security"
  | "jit.on" | "jit.off" | "jit.flush" =>
    if a == .nil then
      let _ ← jitControl "j" (name.drop 4).toString
      if name == "jit.flush" then
        if let some f := (← get).hooks.lookup "trace" then
          let _ ← call f [.str "flush"] "?"
    else if (a matches .func _) || a == .bool true then
      let current := (← get).frame.fn
      let fn := if a == .bool true then current else a
      if name == "jit.off" then modify fun s => {s with excluded := fn::s.excluded}
      if name == "jit.on" then modify fun s => {s with excluded := s.excluded.filter (· != fn)}
    else if name != "jit.flush" || (number a).isNone then
      let n := (name.drop 4).toString
      err ("bad argument #1 to '" ++ n ++ "' (function expected, got " ++ a.ty ++ ")") n
    return []
  | _ => return []

end LJ.Setup
