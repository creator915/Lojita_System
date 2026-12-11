import LuaVM.Types
import LuaVM.FileArgs
namespace LuaVM.FileStore
open LuaVM.Types LuaVM.FileArgs

def validMode (s : String) : Bool :=
  match s.toList with
  | op :: tail =>
    (op == 'r' || op == 'w' || op == 'a') &&
      (match tail with | '+' :: rest => rest | rest => rest).all (· == 'b')
  | [] => false

def readable (mode : String) := mode.startsWith "r" || mode.toList.contains '+'
def writable (mode : String) := mode.startsWith "w" || mode.startsWith "a" || mode.toList.contains '+'

def allocHandle (path mode : String) (pos : Nat := 0) : M Nat := do
  let s ← get
  set {s with handles := s.handles.push {path, mode, pos}}
  return s.handles.size

-- A read or append open needs the old contents. A truncating open never does.
def openPath (p mode : String) : M (Option Nat) := do
  if p == "" then return none
  if mode.startsWith "w" || mode.startsWith "a" then
    if (← writeError p).isSome then return none
  if mode.startsWith "w" then
    writeVirtual p ""
    return some (← allocHandle p mode)
  let old ← readVirtual p
  if mode.startsWith "a" then
    if old.isNone then writeVirtual p ""
    let start := if readable mode then 0 else (old.getD "").length
    return some (← allocHandle p mode start)
  if old.isSome then return some (← allocHandle p mode)
  return none

def active (name : String) (v : Option Val) : M (Nat × Handle) := do
  let some (.file i) := v | badArg name 1 ("FILE* expected, got " ++ kindOf v)
  let some h := (← get).handles[i]? | nativeError name "attempt to use a closed file"
  if h.closed then nativeError name "attempt to use a closed file"
  else return (i,h)

def defaultHandle (name : String) (input : Bool) : M (Nat × Handle) := do
  let s ← get
  let v := if input then s.input else s.output
  let msg := if input then "standard input file is closed" else "standard output file is closed"
  let .file i := v | nativeError name msg
  let some h := s.handles[i]? | nativeError name msg
  if h.closed then nativeError name msg else return (i,h)

def cursor (s : VM) (id : Nat) (h : Handle) := if id == 0 then s.inPos else h.pos

def moveTo (id pos : Nat) : M Unit := do
  let s ← get
  if let some h := s.handles[id]? then
    set {s with handles := s.handles.setIfInBounds id {h with pos},
                inPos := if id == 0 then pos else s.inPos}

def contents (id : Nat) (h : Handle) : M (Option String) := do
  if id == 0 then
    let some data := (← get).stdin | throw .needInput
    return some data
  if id == 1 then return some (← get).out
  if id == 2 then return some (← get).err
  readVirtual h.path

-- Private backing keys have a NUL prefix, which a user-supplied C filename cannot have.
-- Anonymous and unlinked contents belong to the VM cache, not its named write set.
def isPrivate (p : String) := p.startsWith "\x00"

def remember (p : String) (v : Option String) : M Unit :=
  modify fun s => {s with files := (p,v) :: s.files.filter (fun e => e.1 != p)}

def storeData (p data : String) : M Unit :=
  if isPrivate p then remember p (some data) else writeVirtual p data

private def freshLoop (busy : List String) (stem : String) : Nat → Nat → String
  | 0, n => stem ++ toString n
  | fuel+1, n =>
    let candidate := stem ++ toString n
    if busy.contains candidate then freshLoop busy stem fuel (n+1) else candidate

def freshName (stem : String) : M String := do
  let s ← get
  let busy := s.files.map Prod.fst ++ s.writes.map Prod.fst ++ s.handles.toList.map Handle.path
  return freshLoop busy stem (busy.length + 1) busy.length

def tmpfile : M (List Val) := do
  let p ← freshName "\x00stream"
  remember p (some "")
  return [.file (← allocHandle p "w+b")]

def tmpname : M (List Val) := do
  let p ← freshName "/tmp/lua_"
  writeVirtual p ""
  return [.str p]

private def openNamed (s : VM) (p : String) : Bool :=
  (s.handles.toList.drop 3).any fun h => !h.closed && h.path == p

private def relink (old newName : String) : M Unit :=
  modify fun s => {s with handles := (s.handles.toList.zipIdx.map fun (h,i) =>
    if i >= 3 && !h.closed && h.path == old then {h with path := newName} else h).toArray}

private def detach (p data : String) : M Unit := do
  if openNamed (← get) p then
    let saved ← freshName "\x00unlinked"
    remember saved (some data)
    relink p saved

private def unlinkName (p : String) : M Unit :=
  modify fun s => {s with writes := s.writes.filter (fun e => e.1 != p),
                          files := (p,none) :: s.files.filter (fun e => e.1 != p)}

def removePath (p : String) : M (List Val) := do
  if p == "" then return absent p
  let some data ← readVirtual p | return absent p
  detach p data
  unlinkName p
  modify fun s => {s with edits := (p,none)::s.edits}
  return [.bool true]

def renamePath (src dst : String) : M (List Val) := do
  let notFound := osError "No such file or directory" 2
  if src == "" || dst == "" then return notFound
  let some data ← readVirtual src | return notFound
  if src != dst then
    if openNamed (← get) dst then
      if let some old ← readVirtual dst then detach dst old
    unlinkName src
    writeVirtual dst data
    relink src dst
    modify fun s => {s with edits := (src,some dst)::s.edits}
  return [.bool true]

def closeHandle (id : Nat) (h : Handle) : M (List Val) := do
  if id < 3 then return [.nil, .str "cannot close standard file"]
  modify fun s => {s with handles := s.handles.setIfInBounds id {h with closed := true}}
  if isPrivate h.path && !openNamed (← get) h.path then
    modify fun s => {s with files := s.files.filter (fun e => e.1 != h.path)}
  return [.bool true]

def badFD : List Val := osError "Bad file descriptor" 9

-- Positions count Lua bytes, i.e. characters of Types.byteText, not UTF-8 storage bytes.
def writePart (id : Nat) (h : Handle) (piece : String) : M (Option (List Val)) := do
  if !writable h.mode then return some badFD
  if piece.isEmpty then return none
  if id == 1 || id == 2 then
    let s ← get
    if id == 1 then
      set {s with out := s.out ++ piece}
      moveTo id (s.out.length + piece.length)
    else
      set {s with err := s.err ++ piece}
      moveTo id (s.err.length + piece.length)
    return none
  let some old ← contents id h | return some badFD
  let len := old.length
  let start := if h.mode.startsWith "a" then len else h.pos
  let gap := start - len
  -- Do not materialize an unbounded sparse hole as a dense Lean String.
  if gap > 16777216 then return some (osError "File too large" 27)
  let next := start + piece.length
  let data := if start == len then old ++ piece else if start > len then
      old ++ String.ofList (List.replicate gap '\x00') ++ piece
    else
      let chars := old.toList
      String.ofList (chars.take start) ++ piece ++ String.ofList (chars.drop next)
  storeData h.path data
  moveTo id next
  return none

def writeArgs (name : String) (id : Nat) (args : List Val) : M (List Val) :=
  let rec loop (n : Nat) : List Val → M (List Val)
    | [] => pure [.file id]
    | v :: more => do
      let piece ← textArg name n (some v)
      let some h := (← get).handles[id]? | return badFD
      if let some err ← writePart id h piece then return err
      loop (n+1) more
  loop 1 args

def seek (name : String) (id : Nat) (h : Handle) (args : List Val) : M (List Val) := do
  let whence ← optText name 1 args[0]? "cur"
  if !(["set","cur","end"].contains whence) then
    badArg name 1 ("invalid option '" ++ whence ++ "'")
  else
    let offset ← optInt name 2 args[1]? 0
    if id < 3 then return osError "Illegal seek" 29
    let base ← if whence == "end" then
        (contents id h).map fun data => (data.getD "").length
      else pure (if whence == "set" then 0 else h.pos)
    let atPos := Int.ofNat base + offset
    if atPos < 0 || atPos > 9223372036854775807 then return osError "Invalid argument" 22
    moveTo id atPos.toNat
    return [.int atPos]

end LuaVM.FileStore
