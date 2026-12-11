import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LuaVM.Types
import LuaVM.Cli
import LuaVM.Init
namespace LuaVM.Driver
open LojitaCtx.Posix LojitaCtx.Io LuaVM.Types LuaVM.Cli

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

inductive Mode where
  | boot (args : List String)
  | finalizing
  | line (text pending : String)

structure Work where
  mode : Mode
  vm : VM
  tty : Bool

structure Continuation where
  next : After
  vm : VM
  tty : Bool

  runAfter : Option (Work × ProcReq) := none

inductive Sink where
  | stream (fd : Fd) (data : String)
  | file (p data : String)
  | change (p : String) (dest : Option String)

abbrev Launcher (S : Type) := ProcReq → List (String × String) → PosixMachine CoreCaps S ProcResult

inductive Phase (S : Type) where
  | process (work : Work) (rq : ProcReq) (state : S)
  | writeProbe (work : Work) (idx : Nat) (p : String)
  | boot
  | compute (w : Work)
  | loadFile (w : Work) (idx : Nat) (path : String) (st : Option (Fd × ReadProgress))
  | loadInput (w : Work) (st : ReadProgress)
  | flush (k : Continuation) (xs : List Sink)
  | writeStream (k : Continuation) (xs : List Sink) (s : WriteProgress)
  | writeFile (k : Continuation) (xs : List Sink) (p data : String) (s : Option (Fd × WriteProgress))
  | readline (k : Continuation) (r : ReadProgress)


def bracket (w : VM) (tty : Bool) := tty && w.environ.lookup "TERM" != some "dumb"

def doneStep {S : Type} (v : VM) (next : After) (tty : Bool) : Phase S := Id.run do
  let prompt := match (promptText next) v with
    | .ok st _ => if st != "" && bracket v tty then "\x1b[?2004h" ++ st else st
    | .error .. => ""
  let events := [Sink.stream 1 v.out, Sink.stream 2 v.err] ++
    v.edits.reverse.map (fun (p,d) => Sink.change p d) ++
    v.writes.reverse.map (fun (p,d) => Sink.file p d) ++ [Sink.stream 1 prompt]
  let files := v.writes.map (fun (p,d) => (p,some d)) ++ v.files
  return .flush ⟨next, {v with files, out := "", err := "", writes := [], edits := []}, tty, none⟩ events

def startWithFinalizers (lang : Language) (args : List String) (tty : Bool) : M After := fun vm =>
  match start lang args tty vm with
  | .ok a v =>
    match a with
    | .exitWith _ => (do lang.finalize; return a) v
    | _ => .ok a v
  | .error (.lua val trace) v =>
    (do lang.finalize; return After.exitWith 1)
      {v with err := v.err ++ LuaVM.Init.prog ++ ": " ++ errText val trace}
  | .error e v => .error e v

def compute {S : Type} (lang : Language) (w : Work) : Phase S :=
  let action := match w.mode with
    | .boot args => startWithFinalizers lang args w.tty
    | .finalizing => do lang.finalize; return .exitWith 0
    | .line txt pend => repl lang txt pend
  match action w.vm with
  | .ok next v => doneStep v next w.tty
  | .error (.quit code) v => doneStep v (.exitWith code) w.tty
  | .error (.lua val trace) v =>
    let (pre,next) := match w.mode with
      | .boot _ | .finalizing => (LuaVM.Init.prog ++ ": ", After.exitWith 1)
      | .line .. => ("", After.prompt "" "")
    doneStep {v with err := v.err ++ pre ++ errText val trace} next w.tty
  | .error (.needFile p) v => .loadFile w v.procIdx p none
  | .error (.needWritable p) v => .writeProbe w v.procIdx p
  | .error (.needProc req) v =>
    let events := v.edits.reverse.map (fun (p,d) => Sink.change p d) ++
      v.writes.reverse.map (fun (p,d) => Sink.file p d)
    .flush ⟨.exitWith 0,w.vm,w.tty,some (w,req)⟩ events
  | .error .needInput _ => .loadInput w (.ready {fd := 0})

def lineResult {S : Type} (k : Continuation) (txt : Option Bytes) : Phase S := Id.run do
  let .prompt pend eofMsg := k.next | return .flush k []
  let closePrompt := if bracket k.vm k.tty then "\x1b[?2004l\r" else ""
  if let some bs := txt then
    let txt := byteText (bs.takeWhile (· != 10))
    let echo := if k.tty then closePrompt else txt ++ "\n"
    return .compute ⟨.line txt pend, {k.vm with out := echo}, k.tty⟩
  let tailStr := if bracket k.vm k.tty then "\n\n" else "\n"
  if pend != "" then
    return doneStep {k.vm with err := eofMsg ++ "\n", out := closePrompt} (.prompt "" "") k.tty
  return .compute ⟨.finalizing,{k.vm with out := closePrompt ++ tailStr},k.tty⟩

def whyErr : Errno → String
  | .ENOENT => "No such file or directory"
  | .EACCES => "Permission denied"
  | .ENOTDIR => "Not a directory"
  | .EISDIR => "Is a directory"
  | .EROFS => "Read-only file system"
  | .ELOOP => "Too many levels of symbolic links"
  | .ENAMETOOLONG => "File name too long"
  | _ => "Input/output error"

def step {S : Type} (lang : Language) (host : Launcher S) : Phase S → FreeSys CoreCaps (Phase S ⊕ UInt32)
  | .boot => do
    let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    let e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let t ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty
    let args := match a with | .ok xs => xs.map byteText | _ => []
    let env := match e with | .ok xs => xs.map (fun (k,v) => (byteText k,byteText v)) | _ => []
    let tty := match t with | .ok _ => true | _ => false
    let tm ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
    let ns := match tm with | .ok n => n | _ => 0
    return .inl (.compute ⟨.boot args, {environ := env,epoch := ns/1000000000,rng := ns}, tty⟩)
  | .compute w => pure (.inl (compute lang w))
  | .writeProbe w idx p => do
    let r ← FreeSys.call (PolyOp.acquire (.openFile none (textBytes p) {access := .writeOnly, create := true, cloexec := true} 0o666)).toSys hFs
    let reason ← match r with
      | .ok fd => do
        let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
        pure none
      | .err err => pure (some (whyErr err,err.code))
      | _ => pure (some ("Resource temporarily unavailable",11))
    let v := w.vm
    return .inl (.compute {w with vm := {v with writeChecks := ((idx,p),reason)::v.writeChecks}})
  | .process w rq st => do
    match ← (host rq w.vm.environ).step st with
    | .inl st' => return .inl (.process w rq st')
    | .inr res =>
      let v := w.vm
      return .inl (.compute {w with vm := {v with procResults := v.procResults.push res}})
  | .loadFile w idx p st => do
    match ← (FsLib.readFileAll hIo hFs (textBytes p)).step st with
    | .inl st' => return .inl (.loadFile w idx p st')
    | .inr r =>
      let value := match r with | .ok bs => some (byteText bs) | _ => none
      let v := w.vm
      let msg := match r with
        | .err .EISDIR => "cannot read " ++ p
        | .err .EACCES => "cannot open " ++ p ++ ": Permission denied"
        | .err .ENOTDIR => "cannot open " ++ p ++ ": Not a directory"
        | _ => "cannot open " ++ p ++ ": No such file or directory"
      let errs := if value.isNone then (p,msg)::v.fileErrors else v.fileErrors
      return .inl (.compute {w with vm := {v with diskReads := ((idx,p),value) :: v.diskReads,fileErrors := errs}})
  | .loadInput w st => do
    match ← (readAll hIo {fd := 0}).step st with
    | .inl st' => return .inl (.loadInput w st')
    | .inr (r,_) =>
      let v := w.vm
      let s := match r with | .ok bs => byteText bs | _ => ""
      return .inl (.compute {w with vm := {v with stdin := some s}})
  | .flush k [] => do
    if let some (w,rq) := k.runAfter then return .inl (.process w rq (host rq w.vm.environ).init)
    match k.next with
    | .exitWith code => pure (.inr code)
    | .prompt _ _ => pure (.inl (.readline k (.ready {fd := 0, chunkSize := 1})))
  | .flush k (.stream fd s :: xs) =>
    if s == "" then pure (.inl (.flush k xs)) else
    pure (.inl (.writeStream k xs (.ready {fd,remaining := textBytes s})))
  | .flush k (.change p d :: xs) => do
    match d with
    | some dst =>
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.rename none (textBytes p) none (textBytes dst) false false))).toSys hFs
      return .inl (.flush k xs)
    | none =>
      let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (textBytes p) false))).toSys hFs
      return .inl (.flush k xs)
  | .flush k (.file p d :: xs) => pure (.inl (.writeFile k xs p d none))
  | .writeStream k xs st => do
    match ← (writeAll hIo {fd := 1,remaining := []}).step st with
    | .inl st' => return .inl (.writeStream k xs st')
    | .inr _ => return .inl (.flush k xs)
  | .writeFile k xs p d st => do
    match ← (FsLib.writeFileTrunc hIo hFs (textBytes p) (textBytes d)).step st with
    | .inl st' => return .inl (.writeFile k xs p d st')
    | .inr _ => return .inl (.flush k xs)
  | .readline k r => do
    match ← (readLine hIo {fd := 0,chunkSize := 1}).step r with
    | .inl st => return .inl (.readline k st)
    | .inr (.ok s,_) => return .inl (lineResult k s)
    | .inr _ => return .inl (lineResult k none)

def app {S : Type} (lang : Language) (host : Launcher S) : PosixMachine CoreCaps (Phase S) UInt32 := ⟨.boot, step lang host⟩

end LuaVM.Driver
