import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import B3sum.Types
import B3sum.Platform
namespace B3sum.Driver

open LojitaCtx.Posix LojitaCtx.Io B3sum.Types B3sum.Platform

/-- The file driver works against an incremental hash, not an in-memory file. -/
structure Algorithm where
  Params : Type
  Hasher : Type
  Output : Type
  normal : Params
  keyed : ByteArray → Params
  deriveKey : String → Params
  init : Params → Hasher
  update : Nat → Hasher → ByteArray → Hasher
  finish : Hasher → Output
  xof : Output → Nat → Nat → Bytes

structure Cursor (P : Type) where
  opts : Options
  params : P
  pending : List Operand
  failed : Nat := 0

def Cursor.bump {P : Type} (c : Cursor P) : Cursor P := { c with failed := c.failed + 1 }

structure Sheet (P : Type) where
  cursor : Cursor P
  src : Input
  reader : BufReader

inductive Target (P : Type) where
  | file (cursor : Cursor P) (path : Operand)
  | record (sheet : Sheet P) (entry : CheckEntry)

def Target.path {P} : Target P → Operand
  | .file _ name => name
  | .record _ recd => Operand.fromText recd.path

def Target.cursor {P} : Target P → Cursor P
  | .file c _ => c
  | .record m _ => m.cursor

/-- A sheet stays open across reads of its listed files. Normal data inputs
    close at EOF, before formatting the XOF stream. -/
inductive Stage (a : Algorithm) where
  | key (opts : Options) (soFar : ByteArray)
  | choose (cursor : Cursor a.Params)
  | sheet (m : Sheet a.Params)
  | openData (target : Target a.Params)
  | readData (target : Target a.Params) (src : Input) (hash : a.Hasher)
  | output (cursor : Cursor a.Params) (digest : a.Output) (pos todo : Nat) (tailBytes : Bytes)
  | write (fd : Fd) (data : ByteArray) (next : Stage a)
  | exit (code : UInt32)

def message {a} (fd : Fd) (s : String) (next : Stage a) : Stage a :=
  if s.isEmpty then next else .write fd s.toUTF8 next

def fatal {a} (s : String) : Stage a := message 2 ("Error: " ++ s ++ "\n") (.exit 1)

def select {a : Algorithm} (opts : Options) (p : a.Params) : Stage a :=
  .choose ⟨{opts with files := []}, p, if opts.files.isEmpty then [Operand.fromText "-"] else opts.files, 0⟩

def start (a : Algorithm) (opts : Options) : Stage a :=
  if opts.raw && opts.files.length > 1 then fatal "Only one filename can be provided when using --raw"
  else if opts.keyed then .key opts ByteArray.empty
  else select opts (match opts.deriveKey with | none => a.normal | some s => a.deriveKey s)

def fileError {a} (c : Cursor a.Params) (name detail : String) : Stage a :=
  message 2 ("b3sum: " ++ name ++ ": " ++ detail ++ "\n") (.choose c.bump)

def recordResult {a} (m : Sheet a.Params) (entry : CheckEntry) (problem : Option String) : Stage a :=
  match problem with
  | none =>
    if m.cursor.opts.quiet then .sheet m
    else message 1 (entry.display ++ ": OK\n") (.sheet m)
  | some why =>
    let explain := if why.isEmpty then "" else " (" ++ why ++ ")"
    message 1 (entry.display ++ ": FAILED" ++ explain ++ "\n")
      (.sheet { m with cursor := m.cursor.bump })

def sourceError {a} (target : Target a.Params) (detail : String) : Stage a :=
  match target with
  | .file c name => fileError c name.text detail
  | .record m e => recordResult m e (some detail)

/-- Delimiters on either side of the output stream. Byte count and seek are
    applied to raw XOF bytes, not their hexadecimal representation. -/
def delimiters (opts : Options) (path : String) : String × String :=
  if opts.raw then ("", "")
  else if opts.noNames then ("", "\n")
  else
    let name := escaped path
    let mark := if name == path then "" else "\\"
    if opts.tag then (mark ++ "BLAKE3 (" ++ name ++ ") = ", "\n")
    else (mark, "  " ++ name ++ "\n")

def sourceDone (a : Algorithm) (target : Target a.Params) (o : a.Output) : Stage a :=
  match target with
  | .file c name =>
    let (pre, tailStr) := delimiters c.opts name.text
    message 1 pre (.output c o c.opts.seek c.opts.length (bytes tailStr))
  | .record m e =>
    let got := a.xof o m.cursor.opts.seek e.digest.length
    recordResult m e (if got == e.digest then none else some "")

def summary {a} (c : Cursor a.Params) : Stage a :=
  if c.failed == 0 then .exit 0
  else if c.opts.check then
    let noun := if c.failed == 1 then " checksum" else " checksums"
    message 2 ("b3sum: WARNING: " ++ toString c.failed ++ " computed" ++ noun ++ " did NOT match\n") (.exit 1)
  else .exit 1

def targetRelease {P} : Target P → Calls Unit
  | .file _ _ => pure ()
  | .record m _ => closeInput m.src

def releaseHeld {a : Algorithm} : Stage a → Calls Unit
  | .sheet m => closeInput m.src
  | .openData t => targetRelease t
  | .readData t src _ => do closeInput src; targetRelease t
  | .write _ _ n => releaseHeld n
  | _ => pure ()

def withoutLF (line : Bytes) : Bytes :=
  if line.getLast? == some 10 then line.dropLast else line

abbrev Parser := Bytes → Except String (Option CheckEntry)

def sheetLine {a} (parse : Parser) (m : Sheet a.Params) (bs : Bytes) : Calls (Stage a) :=
  match parse (withoutLF bs) with
  | .ok none => pure (.sheet m)
  | .ok (some e) => pure (.openData (.record m e))
  | .error msg =>
    if msg == "stream did not contain valid UTF-8" then do
      closeInput m.src
      return fatal msg
    else pure (message 2 ("b3sum: " ++ msg ++ "\n") (.sheet { m with cursor := m.cursor.bump }))

def sheetRound {a} (parse : Parser) (m : Sheet a.Params) : Calls (Stage a) := do
  match m.reader.inspect .line with
  | some (.ok (some line), rdr) => sheetLine parse { m with reader := rdr } line
  | some (.ok none, _) => closeInput m.src; return .choose m.cursor
  | some (.err e, _) => closeInput m.src; return fatal (osMessage e)
  | some (.wouldBlock _, _) => closeInput m.src; return fatal (osMessage .EAGAIN)
  | none =>
    match ← pull m.src.fd 8192 with
    | .ok bs =>
      let rdr := if bs.isEmpty then { m.reader with eof := true } else m.reader.ingest bs.data.toList
      return .sheet {m with reader := rdr}
    | .err .EINTR => return .sheet m
    | .err e => closeInput m.src; return fatal (osMessage e)
    | .wouldBlock _ => closeInput m.src; return fatal (osMessage .EAGAIN)

def chooseRound {a} (c : Cursor a.Params) : Calls (Stage a) :=
  match c.pending with
  | [] => pure (summary c)
  | path :: tail =>
    let rest := {c with pending := tail}
    if c.opts.check then do
      match ← openInput path with
      | .ok src => return .sheet ⟨rest, src, { fd := src.fd }⟩
      | .err .EINTR => return .choose c
      | .err e => return fatal (osMessage e)
      | .wouldBlock _ => return fatal (osMessage .EAGAIN)
    else pure (.openData (.file rest path))

def keyRound (a : Algorithm) (opts : Options) (acc : ByteArray) : Calls (Stage a) := do
  match ← pull 0 (33 - acc.size) with
  | .ok b =>
    if b.isEmpty then
      if acc.size == 32 then return select opts (a.keyed acc)
      else return fatal ("expected 32 key bytes from stdin, found " ++ toString acc.size)
    if acc.size + b.size > 32 then return fatal "read more than 32 key bytes from stdin"
    return .key opts (acc ++ b)
  | .err .EINTR => return .key opts acc
  | .err e => return fatal (osMessage e)
  | .wouldBlock _ => return fatal (osMessage .EAGAIN)

def openRound (a : Algorithm) (t : Target a.Params) : Calls (Stage a) := do
  if t.cursor.opts.keyed && t.path.isStdin then return sourceError t "Cannot open `-` in keyed mode"
  match ← openInput t.path with
  | .ok src => return .readData t src (a.init t.cursor.params)
  | .err .EINTR => return .openData t
  | .err e => return sourceError t (osMessage e)
  | .wouldBlock _ => return sourceError t (osMessage .EAGAIN)

def readRound (a : Algorithm) (t : Target a.Params) (src : Input) (s : a.Hasher) : Calls (Stage a) := do
  let lanes := if src.borrowed || t.cursor.opts.noMmap then 1 else t.cursor.opts.numThreads
  match ← pull src.fd (if lanes > 1 then 262144 else 65536) with
  | .ok b =>
    if b.isEmpty then
      closeInput src
      return sourceDone a t (a.finish s)
    return .readData t src (a.update lanes s b)
  | .err .EINTR => return .readData t src s
  | .err e => closeInput src; return sourceError t (osMessage e)
  | .wouldBlock _ => closeInput src; return sourceError t (osMessage .EAGAIN)

def outRound (a : Algorithm) (c : Cursor a.Params) (o : a.Output)
    (pos todo : Nat) (tailBytes : Bytes) : Stage a :=
  let n := min 4096 todo
  let raw := a.xof o pos n
  let bs := if c.opts.raw then raw else hex raw
  if todo == n then .write 1 (bs ++ tailBytes).toByteArray (.choose c)
  else .write 1 bs.toByteArray (.output c o (pos+n) (todo-n) tailBytes)

def writeRound {a} (fd : Fd) (data : ByteArray) (next : Stage a) : Calls (Stage a) := do
  if data.isEmpty then return next
  match ← push fd data with
  | .ok n =>
    if n == data.size then return next
    else if n > 0 && n < data.size then return .write fd (data.extract n data.size) next
    else
      releaseHeld next
      return (if fd == 2 then .exit 1 else fatal (osMessage .EIO))
  | .err .EINTR => return .write fd data next
  | .err e => releaseHeld next; return (if fd == 2 then .exit 1 else fatal (osMessage e))
  | .wouldBlock _ => releaseHeld next; return (if fd == 2 then .exit 1 else fatal (osMessage .EAGAIN))

def step (a : Algorithm) (parse : Parser) (state : Stage a) : Calls (Sum (Stage a) UInt32) := do
  match state with
  | .exit code => return .inr code
  | .key opts acc => return .inl (← keyRound a opts acc)
  | .choose c => return .inl (← chooseRound c)
  | .sheet m => return .inl (← sheetRound parse m)
  | .openData t => return .inl (← openRound a t)
  | .readData t src h => return .inl (← readRound a t src h)
  | .output c o p n tl => return .inl (outRound a c o p n tl)
  | .write fd bs next => return .inl (← writeRound fd bs next)

end B3sum.Driver
