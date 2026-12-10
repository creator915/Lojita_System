import Surgeon.Engine
import Surgeon.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
namespace Surgeon.Runtime
open LojitaCtx.Posix LojitaCtx.Io Surgeon.Types Surgeon.Engine

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def decode (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

def closeOpt (fd : Option Fd) : FreeSys CoreCaps Unit := do
  if let some f := fd then
    let _ ← FreeSys.call (PolyOp.release (.fd f)).toSys hIo
  return ()

def nowNs : FreeSys CoreCaps Nat := do
  match ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock with
  | .ok n => return n
  | _ => return 0

def twoDigits (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n
def timing (startNs endNs : Nat) : String :=
  let s := (endNs-startNs)/1000000000
  "[*] Time elapsed: " ++ twoDigits (s/3600) ++ "h:" ++
    twoDigits (s/60%60) ++ "m:" ++ twoDigits (s%60) ++ "s\n"

def stdinNotice := "[*] Reading standard input. If you meant to analyze a file use 'ds -f <FILE>' (ctrl+c to exit)\n"

def trimEol (s : String) : String :=
  if s.endsWith "\r\n" then (s.dropEnd 2).toString
  else if s.endsWith "\n" then (s.dropEnd 1).toString
  else s

abbrev Row := Nat × String × String

-- Invalid UTF-8 input records are skipped before assigning line numbers.
def batch (p : Plan) (mask : String → String) (first : Nat) (ls : List Bytes) : Nat × List Row :=
  let (n,rev) := ls.foldl (fun (st : Nat × List Row) bs =>
    match String.fromUTF8? bs.toByteArray with
    | none => st
    | some s =>
      let hits := lineHits p (mask (trimEol s))
      (st.1+1, hits.foldl (fun acc h => (st.1,h) :: acc) st.2)) (first,[])
  (n,rev.reverse)

def formatChunk (p : Plan) (name : String) : List Row → String → String × List Row
  | [], out => (out,[])
  | (n,tag,value) :: tail, out =>
    let out := out ++ formatItem p name n tag value
    if out.utf8ByteSize ≥ 32768 then (out,tail) else formatChunk p name tail out

inductive Work where
  | path (name : String) (root explicitFile : Bool)
  | entries (fd : Fd) (dir : String) (revPaths : List String)
  | readChunk (fd : Fd) (name : String) (lineNo : Nat) (carryRev : Bytes)
  | records (name : String) (rows : List Row)
  | emit (name : String) (data : Bytes)
  | send (name : String) (writer : BufWriter) (forOutput : Bool)

structure Cursor where
  todo : List Work
  inputFd : Option Fd := none
  outputFd : Option Fd := none
  dirs : List (Nat × Nat) := []

abbrev Round := FreeSys CoreCaps (Sum Cursor Surgeon.Types.Answer)

def done (cur : Cursor) (a : Surgeon.Types.Answer) : Round := do
  closeOpt cur.inputFd
  closeOpt cur.outputFd
  return .inr a

def err (c : Config) (msg : String) : Surgeon.Types.Answer :=
  {status := 1, stdout := if c.on "ignore" then "" else msg ++ "\n"}

def go (cur : Cursor) (todo : List Work) : Round := pure (.inl {cur with todo})

def pushEmit (name out : String) (rest : List Work) : List Work :=
  if out.isEmpty then rest else .emit name (bytes out) :: rest

def schedule (name : String) (rows : List Row) (rest : List Work) : List Work :=
  if rows.isEmpty then rest else .records name rows :: rest

def childPath (dir child : String) : String :=
  if dir.endsWith "/" then dir ++ child else dir ++ "/" ++ child

def sameOutput (c : Config) (st : StatObs) : FreeSys CoreCaps Bool := do
  if c.output.isEmpty then return false
  let r ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes c.output) true))).toSys hFs
  match r with
  | .ok os => return st.ino == os.ino && st.dev == os.dev
  | _ => return false

def pathStep (c : Config) (cur : Cursor) (path : String) (root explicitFile : Bool) (rest : List Work) : Round := do
  let bs := bytes path
  let failOpen := if explicitFile then done cur (err c ("[-] File not found: " ++ path)) else go cur rest
  let .ok st ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none bs root))).toSys hFs
    | failOpen
  if st.kind == .directory then
    if explicitFile then failOpen else
      let key := (st.dev, st.ino)
      if cur.dirs.contains key then go cur rest else
        let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none bs
            {directory := true, cloexec := true, nofollow := !root} 0)).toSys hFs | go cur rest
        return .inl {cur with todo := .entries fd path [] :: rest, dirs := key :: cur.dirs, inputFd := some fd}
  else if !explicitFile && st.kind != .regular then go cur rest
  else if ← sameOutput c st then go cur rest
  else
    let .ok fd ← FreeSys.call (PolyOp.acquire (.openFile none bs {cloexec := true, nofollow := !root} 0)).toSys hFs | failOpen
    return .inl {cur with todo := .readChunk fd path 1 [] :: rest, inputFd := some fd}

def dirStep (cur : Cursor) (fd : Fd) (path : String) (paths : List String) (rest : List Work) : Round := do
  match ← FreeSys.call (PolyOp.observe (.dirEntries fd 256)).toSys hFs with
  | .ok (e :: es) =>
    let more := (e :: es).foldl (fun acc de =>
      if de.name == [46] || de.name == [46,46] then acc else
      match String.fromUTF8? de.name.toByteArray with
      | some s => childPath path s :: acc
      | none => acc) paths
    go cur (.entries fd path more :: rest)
  | .err .EINTR => go cur (.entries fd path paths :: rest)
  | _ =>
    closeOpt cur.inputFd
    let todo := paths.foldl (fun acc s => Work.path s false false :: acc) rest
    return .inl {cur with inputFd := none, todo}

def chunkStep (p : Plan) (mask : String → String) (cur : Cursor) (fd : Fd) (path : String) (n : Nat)
    (carry : Bytes) (rest : List Work) : Round := do
  match ← FreeSys.call (PolyOp.observe (.stream fd 32768 none)).toSys hIo with
  | .err .EINTR => go cur (.readChunk fd path n carry :: rest)
  | .ok data =>
    if data.isEmpty then
      closeOpt cur.inputFd
      let rows := if carry.isEmpty then [] else (batch p mask n [carry.reverse]).2
      return .inl {cur with todo := schedule path rows rest, inputFd := none}
    else
      let fr := (Framing.mk [] carry).chunk data.data.toList
      let (next,rows) := batch p mask n fr.completeRev.reverse
      go cur (schedule path rows (.readChunk fd path next fr.tailRev :: rest))
  | _ =>
    closeOpt cur.inputFd
    return .inl {cur with inputFd := none, todo := rest}

def emitStep (c : Config) (cur : Cursor) (name : String) (data : Bytes) (rest : List Work) : Round := do
  let mkSend (f : Fd) := Work.send name {fd := f, remaining := data} (!c.output.isEmpty)
  if c.output.isEmpty then go cur (mkSend 1 :: rest)
  else if let some f := cur.outputFd then go cur (mkSend f :: rest)
  else
    let r ← FreeSys.call (PolyOp.acquire (.openFile none (bytes c.output)
      {access := .writeOnly, create := true, append := true, cloexec := true} 0o666)).toSys hFs
    match r with
    | .ok f => return .inl {cur with outputFd := some f, todo := mkSend f :: rest}
    | .err .EINTR => go cur (.emit name data :: rest)
    | _ => done cur (err c ("[-] Failed to open output file: " ++ name))

def errText (e : Errno) : String :=
  let msg := match e.code with
    | 28 => "No space left on device" | 32 => "Broken pipe" | 9 => "Bad file descriptor"
    | 5 => "Input/output error" | 13 => "Permission denied" | _ => "Write error"
  msg ++ " (os error " ++ toString e.code ++ ")"

def sendStep (_c : Config) (cur : Cursor) (name : String) (w : BufWriter) (toFile : Bool) (rest : List Work) : Round := do
  let reply ← FreeSys.call (PolyOp.mutate (.stream w.fd w.remaining.toByteArray none)).toSys hIo
  match w.receive reply with
  | .ready w' => go cur (if w'.remaining.isEmpty then rest else .send name w' toFile :: rest)
  | .stopped (.err e,_) =>
    if !toFile then done cur {status := 1} else
      let msg := "Failed to write to output file: " ++ name ++ " error: " ++ errText e ++ "\n"
      let reports := String.join (List.replicate (max 1 (w.remaining.count 10)) msg)
      go cur (.send name {fd := 1, remaining := bytes reports} false :: rest)
  | .stopped _ => done cur {status := 1}

def run (c : Config) (p : Plan) (mask : String → String) (start : Nat) : PosixMachine CoreCaps Cursor Surgeon.Types.Answer :=
  let work : List Work := if !c.file.isEmpty then [.path c.file true true]
    else if !c.directory.isEmpty then [.path c.directory true false] else
      let source := Work.readChunk 0 "" 1 []
      if c.on "S" then [source] else [.send "" {fd := 1, remaining := bytes stdinNotice} false, source]
  let init := if p.csv then Work.emit c.file (bytes (csvHeader p)) :: work else work
  ⟨{todo := init}, fun cur => match cur.todo with
    | [] => do
      let msg ← if c.on "t" then (timing start <$> nowNs) else pure ""
      done cur {stdout := msg}
    | .path name root file :: rest => pathStep c cur name root file rest
    | .entries fd dir paths :: rest => dirStep cur fd dir paths rest
    | .readChunk fd name n carry :: rest => chunkStep p mask cur fd name n carry rest
    | .records name rows :: rest =>
      let (out,tail) := formatChunk p name rows ""
      go cur (pushEmit name out (schedule name tail rest))
    | .emit name data :: rest => emitStep c cur name data rest
    | .send name w toFile :: rest => sendStep c cur name w toFile rest⟩

def printAnswer (a : Surgeon.Types.Answer) :=
  (writeAll hIo {fd := 1, remaining := bytes a.stdout}).andThen
  ((writeAll hIo {fd := 2, remaining := bytes a.stderr}).map fun _ => a.status)

end Surgeon.Runtime
