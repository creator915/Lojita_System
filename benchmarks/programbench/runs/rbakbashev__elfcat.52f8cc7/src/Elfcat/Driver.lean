import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import Elfcat.Cli
import Elfcat.Types
namespace Elfcat.Driver
open LojitaCtx.Posix Elfcat.Types

/-- The effectful driver knows only this pure interface. Report rows are
    requested on demand, rather than retaining an HTML string for the file. -/
structure Format where
  parseFile : ByteArray → Except String ElfFile
  startPage : String → ElfFile → String
  hexRows : ElfFile → Nat → Nat → String
  finishPage : String

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

inductive Part where
  | intro
  | rows (offset : Nat)
  | finished

structure Document where
  fd : Fd
  sourceName : String
  elf : ElfFile

inductive Sink where
  | console (fd : Fd) (status : UInt32)
  | report (doc : Document) (after : Part)

def Sink.fd : Sink → Fd
  | .console fd _ => fd
  | .report doc _ => doc.fd

inductive State where
  | args
  | openInput (path : Bytes)
  | reading (path : Bytes) (fd : Fd) (revChunks : List ByteArray) (total : Nat)
  | openReport (path dest : Bytes) (elf : ElfFile)
  | emit (doc : Document) (part : Part)
  | drain (sink : Sink) (buffer : ByteArray) (written : Nat)

private abbrev Round := FreeSys CoreCaps (State ⊕ UInt32)

def console (fd : Fd) (msg : String) (code : UInt32) : State :=
  .drain (.console fd code) msg.toUTF8 0

private def closeFd (fd : Fd) :=
  FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

private def writeFailed (sink : Sink) (e : Errno) : Round := do
  match sink with
  | .console _ _ => return .inr 1
  | .report d _ =>
    let _ ← closeFd d.fd
    return .inl (console 2 (Cli.writeError e) 1)

private def writtenTo : Sink → State ⊕ UInt32
  | .console _ code => .inr code
  | .report doc after => .inl (.emit doc after)

private def reportReadError (path : Bytes) (fd : Fd) (e : Errno) : Round := do
  let _ ← closeFd fd
  return .inl (console 2 (Cli.readError path e) 1)

private def onEof (fmt : Format) (path : Bytes) (fd : Fd) (chunks : List ByteArray) (total : Nat) : Round := do
  match ← closeFd fd with
  | .err e => return .inl (console 2 (Cli.readError path e) 1)
  | .wouldBlock _ => return .inl (console 2 (Cli.readError path .EAGAIN) 1)
  | .ok () =>
    let b := match chunks with
      | [one] => one
      | _ => chunks.reverse.foldl (fun out c => out ++ c) (ByteArray.emptyWithCapacity total)
    match fmt.parseFile b with
    | .error why => return .inl (console 2 (Cli.parseError why) 1)
    | .ok file => return .inl (.openReport path (Cli.reportName path) file)

private def emitPart (fmt : Format) (doc : Document) : Part → Round
  | .intro => pure <| .inl <| .drain (.report doc (.rows 0))
      (fmt.startPage doc.sourceName doc.elf).toUTF8 0
  | .rows offset =>
    if offset < doc.elf.data.size then
      let stop := min (offset + 8192) doc.elf.data.size
      pure <| .inl <| .drain (.report doc (.rows stop)) (fmt.hexRows doc.elf offset stop).toUTF8 0
    else pure <| .inl <| .drain (.report doc .finished) fmt.finishPage.toUTF8 0
  | .finished => do
    match ← closeFd doc.fd with
    | .ok () => return .inr 0
    | .err e => return .inl (console 2 (Cli.writeError e) 1)
    | .wouldBlock _ => return .inl (console 2 (Cli.writeError .EAGAIN) 1)

/-- Each round performs at most a bounded number of syscalls. In particular,
    an interrupted read/write leaves the same buffer and byte cursor live. -/
def step (fmt : Format) : State → Round
  | .args => do
    match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
    | .ok argv =>
      match Cli.parseArgs argv with
      | .showText msg code => return .inl (console 1 msg code)
      | .inspectFile path => return .inl (.openInput path)
    | _ => return .inl (console 1 Cli.usage 1)
  | .openInput path => do
    match ← FreeSys.call (PolyOp.acquire (.openFile none path {cloexec := true} 0)).toSys hFs with
    | .ok fd => return .inl (.reading path fd [] 0)
    | .err .EINTR => return .inl (.openInput path)
    | .err e => return .inl (console 2 (Cli.readError path e) 1)
    | .wouldBlock _ => return .inl (console 2 (Cli.readError path .EAGAIN) 1)
  | .reading path fd chunks total => do
    match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
    | .ok b =>
      if b.isEmpty then onEof fmt path fd chunks total
      else return .inl (.reading path fd (b :: chunks) (total+b.size))
    | .err .EINTR => return .inl (.reading path fd chunks total)
    | .err e => reportReadError path fd e
    | .wouldBlock _ => reportReadError path fd .EAGAIN
  | .openReport path dest elf => do
    match ← FreeSys.call (PolyOp.acquire (.openFile none dest
        {access := .writeOnly, create := true, trunc := true, cloexec := true} 0o666)).toSys hFs with
    | .ok fd => return .inl (.emit ⟨fd, Cli.displayPath path, elf⟩ .intro)
    | .err .EINTR => return .inl (.openReport path dest elf)
    | .err e => return .inl (console 2 (Cli.writeError e) 1)
    | .wouldBlock _ => return .inl (console 2 (Cli.writeError .EAGAIN) 1)
  | .emit doc part => emitPart fmt doc part
  | .drain sink buf pos => do
    if pos >= buf.size then return writtenTo sink
    let rest := if pos == 0 then buf else buf.extract pos buf.size
    let result : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream sink.fd rest none)).toSys hIo
    match result with
    | .ok n =>
      if n == 0 || n > rest.size then writeFailed sink .EIO
      else if pos + n == buf.size then return writtenTo sink
      else return .inl (.drain sink buf (pos + n))
    | .err .EINTR => return .inl (.drain sink buf pos)
    | .err e => writeFailed sink e
    | .wouldBlock _ => writeFailed sink .EAGAIN

def run (fmt : Format) : PosixMachine CoreCaps State UInt32 := ⟨.args, step fmt⟩

end Elfcat.Driver
