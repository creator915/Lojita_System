import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Jq.Types
import Jq.Core
import Jq.Ops
import Jq.Json
import Jq.Paths
import Jq.Regex
import Jq.Strings
import Jq.Builtin
import Jq.Higher
import Jq.Eval
import Jq.Parser
import Jq.Cli
import Jq.Debug
import Jq.TestRunner
import Jq.Driver
namespace Jq.Main
open Jq.Types Jq.Core

open Jq.Driver LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) := Jq.Strings.decoded b.toByteArray

def isTrue : Ret Bool → Bool
  | .ok v => v
  | _ => false

def config : FreeSys CoreCaps (Except Result Launch) := do
  let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv | return .error (err 2 "")
  let envR ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let env := match envR with
    | .ok values => J.obj (values.map fun (k,v) => (str k,.str (str v)))
    | _ => J.obj []
  let ti ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys hTty
  let to' ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let dir ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let time ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  let cwd := match dir with | .ok b => str b | _ => "."
  let now := match time with
    | .ok ns => Jq.Ops.ofFloat (Jq.Ops.toFloat (jnat ns) / 1000000000.0)
    | _ => jnat 0
  let color := isTrue to' && (env.get "NO_COLOR").asStr.isEmpty
  match Jq.Cli.parse Jq.Json.fromJson (args.map str) (isTrue ti) color with
  | .error e => return .error e
  | .ok o =>
    let print := {o.print with colors := (env.get "JQ_COLORS").asStr}
    return .ok {options := {o with print, unbuffered := o.unbuffered || isTrue ti},env,cwd,now}

def message : Errno → String
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .EISDIR => "Is a directory"
  | .ENAMETOOLONG => "File name too long"
  | .ENOTDIR => "Not a directory"
  | .ELOOP => "Too many levels of symbolic links"
  | _ => "Input/output error"

def decode : Ret Bytes → Except String String
  | .ok b => .ok (str b)
  | .err e => .error (message e)
  | _ => .error "Resource temporarily unavailable"

structure Reader where
  todo : List String
  collected : FileData := []
  progress : Option (Fd × ReadProgress) := none

def batch (paths : List String) (stdin : Bool := false)
    (discover : String → String → List String := fun _ _ => []) : PosixMachine CoreCaps Reader FileData :=
  ⟨{todo := paths},fun s => do
    match s.todo with
    | [] => return .inr s.collected.reverse
    | name::tail =>
      let finish := fun r =>
        let content := decode r
        let done := (name,content)::s.collected
        let extra := match content with
          | .ok text => (discover name text).eraseDups.filter fun p =>
            !tail.contains p && !(done.any fun kv => kv.1 == p)
          | _ => []
        Sum.inl ({todo := extra ++ tail, collected := done} : Reader)
      if name == "-" && stdin then
        let rd := readAll hIo {fd := 0}
        let p := (s.progress.map Prod.snd).getD rd.init
        match ← rd.step p with
        | .inl u => return .inl {s with progress := some (0,u)}
        | .inr (r,_) => return finish r
      else
        match ← (FsLib.readFileAll hIo hFs (bytes name)).step s.progress with
        | .inl u => return .inl {s with progress := u}
        | .inr r => return finish r⟩

def launch (cfg : Except Result Launch) :=
  let paths := match cfg with | .ok l => argFiles l.options | _ => []
  (batch paths).map fun fs => cfg >>= fun l => prepare l fs

def libraries (job : Except Result Job) :=
  let paths := match job with | .ok j => requests j | _ => []
  let discover := match job with | .ok j => moreRequests j | _ => fun _ _ => []
  (batch paths false discover).map fun fs => (job,fs)

-- The line-driven path does not wait for EOF before emitting results.
-- Only activate it when the filter cannot itself consume subsequent inputs.
structure Pump where
  expr : F
  context : Context
  opts : Jq.Cli.Options
  readState : ReadProgress := .ready {fd := 0}
  parseState : Jq.Json.Feed := {}
  queue : List Input := []
  writes : List WriteProgress := []
  line : Nat := 0
  eof : Bool := false
  stop : Option Result := none
  last : Nat := 4
  code : Nat := 0

def Pump.queueLine (p : Pump) (bs : Option Bytes) (r : BufReader) : Pump :=
  let text := str (bs.getD [])
  let ended := text.endsWith "\n"
  let line := if ended then p.line+1 else p.line
  let q := {p with eof := bs.isNone, readState := .ready r, line}
  if p.opts.rawInput then
    let value := if ended then (text.dropEnd 1).toString else text
    {q with queue := if bs.isNone then [] else [{val := .str value,line}]}
  else
    let (parser,events) := Jq.Json.feed p.parseState text bs.isNone p.opts.stream p.opts.streamErrors
    {q with parseState := parser, queue := events}

def Pump.process (p : Pump) (item : Input) : Pump := Id.run do
  if !item.err.isEmpty then
    return {p with stop := some (err 5 ("jq: parse error: " ++ item.err ++ "\n"))}
  let w := {file := item.file, line := p.line : World}
  let (vs,s) := Jq.Eval.eval 1024 p.context p.expr item.val w
  let mut writes := []
  let mut log := s.log
  let mut last := p.last
  let mut code := 0
  for v in vs do
    match output p.opts v with
    | .error m =>
      log := log ++ runtimeError s (.str m)
      code := 5
      break
    | .ok text =>
      last := if v.truth then 0 else 1
      writes := WriteProgress.ready {fd := 1, remaining := bytes text} :: writes
  if let some e := s.err then
    log := log ++ runtimeError s e
    code := 5
  let stderr := if log == "" then [] else [WriteProgress.ready {fd := 2, remaining := bytes log}]
  return { p with writes := stderr ++ writes.reverse, last, code, stop := s.halt.map fun n => (n,"","") }

def pumpStep (p : Pump) : FreeSys CoreCaps (Pump ⊕ Result) := do
  if let w::ws := p.writes then
    let writer := writeAll hIo {fd := 1,remaining := []}
    match ← writer.step w with
    | .inl u => return .inl {p with writes := u::ws}
    | .inr _ => return .inl {p with writes := ws}
  if let some result := p.stop then return .inr result
  if let x::xs := p.queue then
    return .inl (Pump.process {p with queue := xs} x)
  if p.eof then
    let code := if p.code == 0 && p.opts.exitStatus then p.last else p.code
    return .inr (code,"","")
  match ← (readLine hIo {fd := 0}).step p.readState with
  | .inl u => return .inl {p with readState := u}
  | .inr (.ok bs,r) => return .inl (p.queueLine bs r)
  | .inr _ => return .inr (2,"","")

def choose (p : Except Result Job × FileData) (init : Reader) : Reader ⊕ Pump := Id.run do
  let .ok job := p.1 | return .inl init
  let o := job.opts
  if !o.unbuffered || o.slurp || o.seqMode || o.nullInput || o.runTests || o.debugDisasm ||
     o.debugTrace || job.names != ["-"] || !job.imports.isEmpty then return .inl init
  let source := (job.program.replace "input_line_number" "").replace "input_filename" ""
  if source.contains "input" then return .inl init
  match compile job p.2 with
  | .ok (c,f) => return .inr {expr := f,context := c,opts := o}
  | .error _ => return .inl init

def compute (p : Except Result Job × FileData) : PosixMachine CoreCaps (Reader ⊕ Pump) Result :=
  let paths := match p.1 with | .ok j => j.names | _ => []
  let io := batch paths true
  ⟨choose p io.init,fun
    | .inr s => do
      match ← pumpStep s with
      | .inl s' => return .inl (.inr s')
      | .inr result => return .inr result
    | .inl s => do
      match ← io.step s with
      | .inl s' => return .inl (.inl s')
      | .inr files => match p.1 with
        | .error e => return .inr e
        | .ok job => return .inr (run job p.2 files)⟩

def finish (result : Result) :=
  let (rc,out,log) := result
  (writeAll hIo {fd := 1,remaining := bytes out}).andThen
    ((writeAll hIo {fd := 2,remaining := bytes log}).map fun _ => UInt32.ofNat rc)

def app := ((((PosixMachine.ofFree config).bind launch).bind libraries).bind compute).bind finish

end Jq.Main
