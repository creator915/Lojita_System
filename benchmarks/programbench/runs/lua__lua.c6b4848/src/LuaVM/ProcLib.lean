import LuaVM.Types
import LuaVM.FileArgs
import LuaVM.FileStore
import LuaVM.ProcCmd
namespace LuaVM.ProcLib
open LuaVM.Types LuaVM.FileArgs LuaVM.FileStore

def procRequest (rq : ProcReq) : M ProcResult := do
  let s ← get
  let some r := s.procResults[s.procIdx]? | throw (.needProc rq)
  set {s with procIdx := s.procIdx + 1, writes := [], edits := [], files := s.files.filter (fun x => isPrivate x.1)}
  return r

def status (r : ProcResult) : List Val :=
  [if r.signal || r.code != 0 then .nil else .bool true,
   .str (if r.signal then "signal" else "exit"), .int (Int.ofNat r.code)]

-- The host flushes named writes before executing. A prior staged write to an
-- explicitly redirected destination must not shadow the host result on replay.
private def response (rq : ProcReq) : M ProcResult := do
  let r ← procRequest rq
  if let .ok p := LuaVM.ProcCmd.plan rq.cmd (← get).environ then
    let destinations := LuaVM.ProcCmd.writtenPaths p
    if !destinations.isEmpty then
      modify fun s => {s with writes := s.writes.filter (fun e => !destinations.contains e.1)}
  return r

private def forward (r : ProcResult) (stdout : Bool) : M Unit :=
  modify fun s => {s with out := if stdout then s.out ++ r.out else s.out, err := s.err ++ r.err}

private def readTag := "\x00proc:r:"
private def writeTag := "\x00proc:w:"
def pipeHandle (h : Handle) : Bool := h.path.startsWith readTag || h.path.startsWith writeTag

private def popen (args : List Val) : M (List Val) := do
  let cmd ← textArg "io.popen" 1 args[0]?
  let mode ← optText "io.popen" 2 args[1]? "r"
  if mode == "r" then
    let slot := (← get).procIdx
    let r ← response {cmd}
    forward r false
    let p := readTag ++ toString slot
    remember p (some r.out)
    return [.file (← allocHandle p "r")]
  if mode == "w" then
    let p := writeTag ++ toString (← get).handles.size ++ ":" ++ cmd
    remember p (some "")
    return [.file (← allocHandle p "w")]
  badArg "io.popen" 2 "invalid mode"

private def closeStream (i : Nat) (h : Handle) : M (List Val) := do
  if h.path.startsWith readTag then
    let slot := (h.path.drop readTag.length).toString.toNat?
    let cache := (← get).procResults
    let _ ← closeHandle i h
    let some r := slot.bind (fun n => cache[n]?) | nativeError "file.close" "lost process status"
    return status r
  if h.path.startsWith writeTag then
    let cmd := (((h.path.drop writeTag.length).dropWhile (fun (c : Char) => c != ':')).drop 1).toString
    let data ← readVirtual h.path
    let r ← response {cmd, input := some (data.getD "")}
    forward r true
    let _ ← closeHandle i h
    return status r
  closeHandle i h

private def closeMeta (args : List Val) : M (List Val) := do
  if let some (Val.file i) := args[0]? then
    if let some h := (← get).handles[i]? then
      if i >= 3 && !h.closed then
        let _ ← closeStream i h
  return []

def run (invoke : Invoke) (name : String) (args : List Val) : M (List Val) := do
  let _ := invoke
  match name with
  | "os.execute" =>
    if missing args[0]? then return [.bool true]
    let cmd ← textArg name 1 args[0]?
    let r ← response {cmd}
    forward r true
    return status r
  | "io.popen" => popen args
  | "io.close" | "file.close" =>
    let output := (← get).output
    let v := if name == "io.close" && args.isEmpty then some output else args[0]?
    let (i,h) ← active name v
    closeStream i h
  | "file.__close" | "file.__gc" => closeMeta args
  | "file.seek" =>
    let (i,h) ← active name args[0]?
    -- Pipes are nonseekable, like the three standard streams. FileStore.seek
    -- checks the whence/offset first and returns ESPIPE without moving a cursor.
    seek name (if pipeHandle h then 0 else i) h (args.drop 1)
  | _ => nativeError name ("unknown process operation '" ++ name ++ "'")

end LuaVM.ProcLib
