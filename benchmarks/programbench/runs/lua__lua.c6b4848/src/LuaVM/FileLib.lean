import LuaVM.Types
import LuaVM.FileArgs
import LuaVM.FileStore
import LuaVM.FileRead
import LuaVM.FileTime
namespace LuaVM.FileLib
open LuaVM.Types LuaVM.FileArgs LuaVM.FileStore LuaVM.FileRead

private def openFile (args : List Val) : M (List Val) := do
  let path := cName (← textArg "io.open" 1 args[0]?)
  let mode := cName (← optText "io.open" 2 args[1]? "r")
  if !validMode mode then return ← badArg "io.open" 2 "invalid mode"
  let some i ← openPath path mode |
    if path != "" && (mode.startsWith "w" || mode.startsWith "a") then
      if let some (err,n) ← writeError path then return osError (path ++ ": " ++ err) (Int.ofNat n)
    return absent path
  return [.file i]

private def pickFile (name : String) (input : Bool) (v : Option Val) : M Nat := do
  if let some path := v.bind text? then
    let path := cName path
    let some i ← openPath path (if input then "r" else "w") | openError name path
    return i
  return (← active name v).1

private def defaultFile (name : String) (input : Bool) (args : List Val) : M (List Val) := do
  if missing args[0]? then
    let s ← get
    return [if input then s.input else s.output]
  let v := Val.file (← pickFile name input args[0]?)
  if input then modify fun s => {s with input := v}
  else modify fun s => {s with output := v}
  return [v]

private def ioLines (args : List Val) : M (List Val) := do
  if missing args[0]? then
    let (i,_) ← defaultHandle "io.lines" true
    makeIter "io.lines" i false (args.drop 1)
  else
    let path := cName (← textArg "io.lines" 1 args[0]?)
    let some i ← openPath path "r" | openError "io.lines" path
    makeIter "io.lines" i true (args.drop 1)

private def fileType (args : List Val) : M (List Val) := do
  let some v := args.head? | badArg "io.type" 1 "value expected"
  let .file i := v | return [.nil]
  let some h := (← get).handles[i]? | return [.nil]
  return [.str (if h.closed then "closed file" else "file")]

private def setBuffer (args : List Val) : M (List Val) := do
  let mode ← textArg "file.setvbuf" 1 args[0]?
  if !(["no","full","line"].contains mode) then
    return ← badArg "file.setvbuf" 1 ("invalid option '" ++ mode ++ "'")
  let _ ← optInt "file.setvbuf" 2 args[1]? 0
  -- Virtual writes are synchronous; a buffer-size hint has no observable drain step.
  return [.bool true]

private def methodCall (name : String) (args : List Val) : M (List Val) := do
  let (i,h) ← active name args[0]?
  let tail := args.drop 1
  match name with
  | "file.close" => closeHandle i h
  | "file.flush" => return [.bool true]
  | "file.lines" => makeIter name i false tail
  | "file.read" => readArgs name i h tail
  | "file.seek" => seek name i h tail
  | "file.setvbuf" => setBuffer tail
  | "file.write" => writeArgs name i tail
  | _ => nativeError name ("unknown file method '" ++ name ++ "'")

private def closeMeta (args : List Val) : M (List Val) := do
  if let some (Val.file i) := args[0]? then
    if let some h := (← get).handles[i]? then
      if !h.closed && i >= 3 then
        let _ ← closeHandle i h
  return []

private def showFile (args : List Val) : M (List Val) := do
  let some (Val.file i) := args[0]? |
    badArg "file.__tostring" 1 ("FILE* expected, got " ++ kindOf args[0]?)
  if ((← get).handles[i]?.map Handle.closed).getD true then return [.str "file (closed)"]
  return [.str ("file (0x" ++ String.ofList (Nat.toDigits 16 (i+1)) ++ ")")]

private def locale (args : List Val) : M (List Val) := do
  let old := (← get).localeName
  let loc ← optText "os.setlocale" 1 args[0]? old
  let category ← optText "os.setlocale" 2 args[1]? "all"
  if !(["all","collate","ctype","monetary","numeric","time"].contains category) then
    return ← badArg "os.setlocale" 2 ("invalid option '" ++ category ++ "'")
  let env := (← get).environ
  let want := if loc == "" then ((env.lookup "LC_ALL").orElse fun _ => env.lookup "LANG").getD "C" else loc
  let want := if want == "POSIX" || want == "" then "C" else want
  if ["C","C.UTF-8","C.utf8"].contains want then
    modify fun s => {s with localeName := want}
    return [.str want]
  return [.nil]

private def terminateVM (args : List Val) : M (List Val) := do
  let code ← match args[0]? with
    | some (Val.bool b) => pure (if b then (0 : Int) else 1)
    | v => optInt "os.exit" 1 v 0
  throw (.quit (UInt32.ofNat (code % 4294967296).toNat))

private def noPipe (args : List Val) : M (List Val) := do
  let _ ← textArg "io.popen" 1 args[0]?
  let mode ← optText "io.popen" 2 args[1]? "r"
  if mode != "r" && mode != "w" then return ← badArg "io.popen" 2 "invalid mode"
  return osError "popen is not supported" 38

def run (_invoke : Invoke) (name : String) (args : List Val) : M (List Val) := do
  if let some tid := iterId? name then
    return ← callIter (if name.startsWith "io." then "io.lines" else "file.lines") tid
  match name with
  | "io.open" => openFile args
  | "io.input" => defaultFile name true args
  | "io.output" => defaultFile name false args
  | "io.type" => fileType args
  | "io.tmpfile" => tmpfile
  | "io.lines" => ioLines args
  | "io.read" =>
    let (i,h) ← defaultHandle name true
    readArgs name i h args
  | "io.write" =>
    let (i,_) ← defaultHandle name false
    writeArgs name i args
  | "io.close" =>
    let v := args.head?.getD (← get).output
    let (i,h) ← active name (some v)
    closeHandle i h
  | "io.flush" =>
    let _ ← defaultHandle name false
    return [.bool true]
  | "io.popen" => noPipe args
  | "file.__gc" | "file.__close" => closeMeta args
  | "file.__tostring" => showFile args
  | "file.close" | "file.flush" | "file.lines" | "file.read" | "file.seek" | "file.setvbuf"
  | "file.write" => methodCall name args
  | "os.clock" => return [.float 0.0]
  | "os.date" => LuaVM.FileTime.date args
  | "os.difftime" => LuaVM.FileTime.difftime args
  | "os.time" => LuaVM.FileTime.time args
  | "os.setlocale" => locale args
  | "os.getenv" =>
    let k := cName (← textArg name 1 args[0]?)
    let entry := (← get).environ.find? fun e => e.1 == k
    return [(entry.map fun e => Val.str e.2).getD .nil]
  | "os.exit" => terminateVM args
  | "os.remove" => removePath (cName (← textArg name 1 args[0]?))
  | "os.rename" =>
    let fromPath := cName (← textArg name 1 args[0]?)
    let toPath := cName (← textArg name 2 args[1]?)
    renamePath fromPath toPath
  | "os.tmpname" => tmpname
  | "os.execute" =>
    if missing args[0]? then return [.bool true]
    let _ ← textArg name 1 args[0]?
    return [.nil,.str "exit",.int 127]
  | _ => nativeError name ("unknown file/OS function '" ++ name ++ "'")

end LuaVM.FileLib
