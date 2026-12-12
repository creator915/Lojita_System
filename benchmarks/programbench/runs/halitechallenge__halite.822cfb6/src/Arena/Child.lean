import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Oracle.PosixFunctor
import Arena.Types
import Arena.Sys
namespace Arena.Child
open Arena.Types Arena.Sys LojitaCtx.Posix LojitaCtx.Oracle

-- Split a bot launch argument into an executable and its argv. Quotes are
-- local to the launch string. No evaluation, expansion or shell process.
def tokenize (s : String) : List String := Id.run do
  let mut q := none
  let mut escape := false
  let mut active := false
  let mut word := ""
  let mut words := []
  for c in s.toList do
    if escape then
      if q == some '"' && !['"','\\','$','\x60'].contains c then word := word.push '\\'
      word := word.push c
      escape := false
    else if q == some c then q := none
    else if c == '\\' && q != some '\'' then
      active := true
      escape := true
    else if q.isNone && (c == '"' || c == '\'') then
      active := true
      q := some c
    else if q.isNone && c.isWhitespace then
      if active then words := word :: words
      active := false
      word := ""
    else
      active := true
      word := word.push c
  if active then words := word :: words
  return words.reverse

def searchPath : Action (List String) := do
  let result : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let path := match result with
    | .ok env => (env.lookup (bytes "PATH")).map stringOf
    | _ => none
  return (path.getD "/usr/local/bin:/usr/bin:/bin").splitOn ":"

def findCommand (name : String) (paths : List String) : Action (Option String) := do
  let files := if name.contains '/' then [name] else
    paths.map fun path => if path == "" then name else path ++ "/" ++ name
  for f in files do
    let r ← FreeSys.call (PolyOp.getAttr (.access none (bytes f) 1 false)).toSys hFs
    if let .ok _ := r then return some f
  return none

structure Handles where
  child : Fd
  rx : Fd
  tx : Fd
  deriving Inhabited

structure Channel where
  handles : Option Handles := none
  pending : Bytes := []
  unsent : ByteArray := ByteArray.empty
  eof : Bool := false
  deriving Inhabited

def finish (ch : Channel) : Action Unit := do
  let some h := ch.handles | return ()
  let _ ← FreeSys.call (PolyOp.mutate (.signalChild h.child 9 true)).toSys hProc
  close h.tx
  close h.rx
  let _ ← FreeSys.call (PolyOp.observe (.childReap h.child false)).toSys hProc
  close h.child

def failure (msg : String) : Channel :=
  {pending := bytes (msg ++ "\n"), eof := true}

def spawn (program : String) (argv : List String) : Action Channel := do
  let .ok (input, tx) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | return {eof := true}
  let .ok (rx, output) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | close input
      close tx
      return {eof := true}
  let _ ← FreeSys.call (PolyOp.setAttr (.nonblock tx true)).toSys hIo
  let _ ← FreeSys.call (PolyOp.setAttr (.nonblock rx true)).toSys hIo
  let spec : SpawnSpec := {
    program := bytes program
    argv := argv.map bytes
    fdMap := [(input,0), (output,1), (output,2)]
    newProcessGroup := true }
  let r ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  close input
  close output
  match r with
  | .ok h => return {handles := some ⟨h,rx,tx⟩}
  | _ =>
    close rx
    close tx
    return failure ("sh: 1: " ++ argv.headD program ++ ": not found")

-- Some escapes supported by the external printf are literal in a
-- launch-string format. Preserve these backslashes in its format argument.
def formatArg (fmt : String) : String := Id.run do
  let mut esc := false
  let mut s := ""
  for c in fmt.toList do
    if esc then
      if c == '"' || c == 'x' || c == 'u' || c == 'U' then s := s.push '\\'
      esc := false
    else if c == '\\' then esc := true
    s := s.push c
  return s

def launch (cmd : String) (paths : List String) : Action Channel := do
  let ws := tokenize cmd
  let name :: rest := ws | return {eof := true}
  if name.startsWith "--" then return failure "sh: 0: Illegal option --"
  if name.startsWith "-" && name.length >= 2 then
    return failure ("sh: 0: Illegal option " ++ (name.take 2).toString)
  if name == "echo" then
    let noNewline := rest.head? == some "-n"
    let body := String.intercalate " " (if noNewline then rest.drop 1 else rest)
    if let some print ← findCommand "printf" paths then
      return ← spawn print ["printf", if noNewline then "%b" else "%b\\n", body]
  let some prog ← findCommand name paths
    | let stat ← FreeSys.call (PolyOp.getAttr (.access none (bytes name) 0 false)).toSys hFs
      if let .ok _ := stat then
        if name.contains '/' then return failure ("sh: 1: " ++ name ++ ": Permission denied")
      return failure ("sh: 1: " ++ name ++ ": not found")
  let argv := if name == "printf" then
      match rest with
      | "--" :: f :: xs => [name,"--",formatArg f] ++ xs
      | f :: xs => name :: formatArg f :: xs
      | [] => ws
    else ws
  spawn prog argv

-- The two ends in this process are nonblocking. A slow reader cannot
-- monopolize a turn while other children are preparing their replies.
def flush (ch : Channel) : Action Channel := do
  let some h := ch.handles | return ch
  if ch.unsent.size == 0 then return ch
  let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream h.tx ch.unsent none)).toSys hIo
  match r with
  | .ok n => return {ch with unsent := ch.unsent.extract n ch.unsent.size}
  | .wouldBlock _ | .err .EINTR => return ch
  | _ => return {ch with unsent := ByteArray.empty}

def post (ch : Channel) (line : ByteArray) : Action Channel := do
  if ch.eof then return ch
  flush {ch with unsent := if ch.unsent.size == 0 then line else ch.unsent ++ line}

def readSome (ch : Channel) (h : Handles) : Action Channel := do
  let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream h.rx 16384 none)).toSys hIo
  match r with
  | .ok chunk =>
    if chunk.size == 0 then return {ch with eof := true}
    return {ch with pending := ch.pending ++ chunk.data.toList}
  | .wouldBlock _ | .err .EINTR => return ch
  | _ => return {ch with eof := true}

def requests (ch : Channel) : List PollReq :=
  match ch.handles with
  | none => []
  | some h =>
    if ch.eof then [] else
    [{ fd := h.rx, events := 1 }] ++ (if ch.unsent.size == 0 then [] else [{fd := h.tx, events := 4}])

def service (ch : Channel) (flags : List Nat) : Action Channel := do
  let some h := ch.handles | return ch
  let ch ← if flags[1]?.getD 0 != 0 && ch.unsent.size != 0 then flush ch else pure ch
  if flags.headD 0 != 0 then readSome ch h else return ch

def popLine (ch : Channel) : Option (String × Channel) := do
  let n := ch.pending.idxOf 10
  if n == ch.pending.length then none
  let line := stringOf (ch.pending.take n)
  let line := if line.endsWith "\r" then (line.dropEnd 1).toString else line
  return (line, {ch with pending := ch.pending.drop (n+1)})

end Arena.Child
