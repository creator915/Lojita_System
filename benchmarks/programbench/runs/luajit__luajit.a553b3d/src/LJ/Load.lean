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
import LJ.Setup
import LJ.Buffer
import LJ.Dump
namespace LJ.Load
open LojitaCtx.Posix LJ.Types LJ.Core LJ.Ops LJ.Eval LJ.SystemIO LJ.Setup

def stripHead (src : String) : String :=
  let s := if (bytes (src.take 3).toString) == [239,187,191] then (src.drop 3).toString else src
  if s.startsWith "#" then (s.dropWhile (· != '\n')).toString else s

def compileChunk (source src : String) (_fromFile := false) (mode := "bt") (env : V := .tbl 0) :
    M (Except String V) := do
  let content := stripHead src
  let binary := content.startsWith "\x1b"
  if !mode.contains (if binary then 'b' else 't') then
    return .error ("attempt to load chunk with wrong mode")
  if binary then
    if let some v := (← get).dumps.lookup content then return .ok v
    if let some c := LJ.Dump.undump content then return .ok (← allocFn {c with env})
    let name := if source.startsWith "\x1b" then "(binary)"
      else if source.startsWith "=" || source.startsWith "@" then shortName source else source
    return .error (name ++ ": cannot load incompatible bytecode")
  match LJ.Parse.parse LJ.Numeric.parseNum content with
  | .error (line,e) => return .error (shortName source ++ ":" ++ toString line ++ ": " ++ e)
  | .ok body =>
    let last := (content.splitOn "\n").length
    return .ok (← allocFn ⟨source,0,last,[],true,body,[],env,content⟩)

def readChunk (path : V) (mode := "bt") (env : V := .tbl 0) : M (Except String V) := do
  if path == .nil then return ← compileChunk "=stdin" (← readStdin) true mode env
  let file ← showV path
  match ← readFile (if file == "-" then "./-" else file) with
  | .error e => return .error (if file == "-" then e.replace "./-" "-" else e)
  | .ok data => compileChunk ("@" ++ file) data true mode env

def resultOf (res : Except String V) : Vs :=
  match res with
  | .error e => [.nil,.str e]
  | .ok f => [f]

def loadLib (call : Call) (name : String) (args : Vs) : M Vs := do
  let a := arg args
  let b := arg args 1
  if name == "string.dump" then
    let .func i := a | err "unable to dump given function" "dump"
    let c := (← get).funcs[i]!
    let data := LJ.Dump.dump c (b == .bool true || (asStr b).contains 's')
    modify fun s => {s with dumps := (data,a)::s.dumps}
    return [.str data]
  if name == "dofile" || name == "loadfile" then
    let res ← readChunk a (asStr b "bt") (args[2]?.getD (.tbl 0))
    if name == "loadfile" then return resultOf res
    match res with
    | .error msg => err msg "dofile" 0
    | .ok f => call f [] "dofile"
  else
    let mut src := ""
    if a.ty == "function" then
      for _ in [:100000] do
        let v := arg (← call a [] "?")
        if v == .nil || v == .str "" then break
        if v.ty != "string" && v.ty != "number" then return [.nil,.str "reader function must return a string"]
        src := src ++ (← showV v)
    else src ← showV a
    let chunkname := asStr b (if a.ty == "function" then "=(load)" else src)
    return resultOf (← compileChunk chunkname src false (asStr (arg args 2) "bt") (args[3]?.getD (.tbl 0)))

def search (name path : String) (sep := ".") (rep := "/") : M (Except String (String × String)) := do
  let file := if sep == "" then name else name.replace sep rep
  let mut msg := ""
  for pat in path.splitOn ";" do
    if pat.isEmpty then continue
    let p := pat.replace "?" file
    if let .ok s ← readFile p then return .ok (p,s)
    msg := msg ++ "\n\tno file '" ++ p ++ "'"
  return .error msg

def resolveModule (name : String) : M V := do
  let p ← glob "package"
  let pre ← field (← get).preload name
  if pre != .nil then return pre
  let path := asStr (← field p "path")
  let cp := asStr (← field p "cpath")
  match ← search name path with
  | .ok (file,src) =>
    match ← compileChunk ("@" ++ file) src true with
    | .ok fn => return fn
    | .error e => err ("error loading module '" ++ name ++ "' from file '" ++ file ++ "':\n\t" ++ e) "require"
  | .error info =>
    let mut msg := "module '" ++ name ++ "' not found:\n\tno field package.preload['" ++ name ++ "']" ++ info
    for base in (if name.contains '.' then [name,(name.splitOn ".").headD ""] else [name]) do
      match ← search base cp with
      | .error extra => msg := msg ++ extra
      | .ok (file,_) => err ("error loading module '" ++ name ++ "' from file '" ++ file ++ "'") "require"
    err msg "require"

def busy := V.builtin "loading"

def requireLib (call : Call) (name : String) : M V := do
  let cache := (← get).loaded
  let val ← field cache name
  if val == busy then err ("loop or previous error loading module '" ++ name ++ "'") "require"
  if val.truth then return val
  let loader ← resolveModule name
  storeField cache name busy
  let v := arg (← call loader [.str name] name)
  if v != .nil then storeField cache name v
  if (← field cache name) == busy then storeField cache name (.bool true)
  field cache name

def packageLib (call : Call) (name : String) (args : Vs) : M Vs := do
  let a := arg args
  let b := arg args 1
  if name.startsWith "open:" then return [← preloadModule (name.drop 5).toString]
  match name with
  | "require" => return [← requireLib call (← showV a)]
  | "package.searchpath" =>
    match ← search (← showV a) (asStr b) (asStr (arg args 2) ".") (asStr (arg args 3) "/") with
    | .ok (file,_) => return [.str file]
    | .error msg => return [.nil,.str msg]
  | "package.seeall" =>
    let mt ← newTable
    storeField mt "__index" (.tbl 0)
    changeTab a fun t => {t with mt}
    return []
  | "module" =>
    let mod ← showV a
    let mut t := V.tbl 0
    for part in mod.splitOn "." do
      let v ← field t part
      if v == .nil then
        let tab ← newTable
        storeField t part tab
        t := tab
      else t := v
    storeField (← get).loaded mod t
    storeField t "_M" t
    storeField t "_NAME" a
    let pkg := String.intercalate "." (mod.splitOn ".").dropLast
    storeField t "_PACKAGE" (.str (if pkg == "" then "" else pkg ++ "."))
    modify fun s => {s with frame := {s.frame with env := t}}
    for fn in args.drop 1 do
      let _ ← call fn [t] "?"
    return []
  | _ => return [.nil,.str "dynamic libraries not enabled",.str "open"]

end LJ.Load
