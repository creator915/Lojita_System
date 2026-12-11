import Md.Types
import Md.CliArgs
import Md.CliGlob
import Md.CliFiles
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Utf8
namespace Md.Cli
open LojitaCtx.Posix LojitaCtx.Io Md.Types Md.CliArgs Md.CliFiles

structure DirWork where
  rel : String
  active : List Nat

structure Walk where
  f : Flags
  root : String
  pat : CliGlob.NFA
  sortTail : Nat
  todo : List DirWork
  hits : List String := []

inductive AfterWrite where
  | exit (rc : UInt32)
  | file (f : Flags) (path : String) (rest : List Job)

inductive State where
  | boot
  | start (f : Flags)
  | walk (w : Walk)
  | listDir (w : Walk) (d : DirWork) (st : Option (Fd × List DirEntry))
  | prepare (f : Flags) (entries : List (Option String × String))
  | batch (f : Flags) (jobs : List Job)
  | reading (f : Flags) (j : Job) (rest : List Job) (fd : Fd) (chunksRev : List ByteArray)
  | writing (w : BufWriter) (next : AfterWrite)
  | report (issue : Issue)

abbrev Round := Sys (Sum State UInt32)
private def go (s : State) : Round := pure (.inl s)

private def say (fd : Fd) (s : String) (rc : UInt32) : State :=
  .writing { fd, remaining := bytes s } (.exit rc)

private def statDirSpecial (s : String) :=
  (s.splitOn "/").all (fun x => x.isEmpty || x == "." || x == "..")

private def startFiles (f : Flags) : Round := do
  if f.input.isEmpty then
    if let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys hTty then
      return .inl (.report ⟨"the html input should be piped into the cli",basicHint⟩)
    return .inl (.prepare f [(none,"output")])
  match CliGlob.plan f.input with
  | none => go (.report ⟨"syntax error in pattern",""⟩)
  | some (.scan r g tailSize) => go (.walk ⟨f,r,g,tailSize,[⟨"",g.closure [0]⟩],[]⟩)
  | some (.literal path) =>
    if let .ok st ← pathStat path then
      if st.kind != .directory || statDirSpecial path then
        return .inl (.prepare f [(some path,CliGlob.baseName path)])
    return .inl (.report (← noMatches f.input))

private def addEntry (g : CliGlob.NFA) (here : DirWork) (acc : List DirWork × List String) (entry : DirEntry) :=
  let name := decode entry.name
  let live := g.advance here.active name
  if live.isEmpty then acc else
    let rel := if here.rel.isEmpty then name else CliGlob.join here.rel name
    if entry.kind == .directory then
      let inside := g.step live '/'
      if inside.isEmpty then acc else (⟨rel,inside⟩ :: acc.1,acc.2)
    else if live.contains g.accept then (acc.1,rel :: acc.2) else acc

private def walkRound (w : Walk) : Round := do
  match w.todo with
  | [] =>
    if w.hits.isEmpty then return .inl (.report (← noMatches w.f.input))
    let sorted := CliGlob.orderHits w.sortTail w.hits
    let entries := sorted.map fun rel => (some (CliGlob.join w.root rel),rel)
    go (.prepare w.f entries)
  | d :: ds => go (.listDir {w with todo := ds} d none)

private def listRound (w : Walk) (d : DirWork) (st : Option (Fd × List DirEntry)) : Round := do
  let ls := FsLib.readDir hIo hFs (bytes (CliGlob.join w.root d.rel))
  match ← ls.step st with
  | .inl next => go (.listDir w d next)
  | .inr (.ok entries) =>
    let (dirs,hits) := entries.foldl (addEntry w.pat d) (w.todo,w.hits)
    go (.walk {w with todo := dirs, hits := hits})
  | .inr _ => go (.walk w)

private def closeFd (fd : Fd) : Sys (Ret Unit) :=
  FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

private def pollFd (fd : Fd) (mask : Nat) : Sys Unit := do
  let _ ← FreeSys.call (PolyOp.await (.poll [{fd, events := mask}] none false)).toSys hIo
  return ()

private def openRead (f : Flags) (j : Job) (rest : List Job) : Round := do
  match j.src with
  | none => return .inl (.reading f j rest 0 [])
  | some path =>
    match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {cloexec := true} 0)).toSys hFs with
    | .ok fd => go (.reading f j rest fd [])
    | .err .EINTR => go (.batch f (j :: rest))
    | .err e => go (.report (pathError "open" path e))
    | .wouldBlock _ => go (.report (pathError "open" path .EAGAIN))

private def storeMarkdown (f : Flags) (j : Job) (rest : List Job) (out : Bytes) : Round := do
  match j.dst with
  | none => go (.writing {fd := 1, remaining := out ++ [10]} (.exit 0))
  | some path =>
    let mode : OpenFlags := { access := .writeOnly, create := true, trunc := true, excl := !f.overwrite, cloexec := true }
    match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes path) mode 0o644)).toSys hFs with
    | .ok fd => go (.writing {fd, remaining := out} (.file f path rest))
    | .err e => go (.report (fileWriteError f "open" path e))
    | .wouldBlock _ => go (.report (fileWriteError f "open" path .EAGAIN))

private def finishRead (convert : Convert) (f : Flags) (j : Job) (rest : List Job) (chunksRev : List ByteArray) : Round := do
  match buildOptions f.opt with
  | .error issue => go (.report issue)
  | .ok opt =>
    let data := chunksRev.reverse.foldl (fun a b => a ++ b) ByteArray.empty
    let (input,tagged) := documentText data
    match convert opt input with
    | .error msg => go (.report ⟨msg,""⟩)
    | .ok out => storeMarkdown f j rest (markdownBytes tagged out input)

private def readRound (convert : Convert) (f : Flags) (j : Job) (rest : List Job) (fd : Fd) (chunks : List ByteArray) : Round := do
  let same := State.reading f j rest fd chunks
  match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
  | .ok ba =>
    if !ba.isEmpty then return .inl (.reading f j rest fd (ba :: chunks))
    if j.src.isSome then let _ ← closeFd fd
    finishRead convert f j rest chunks
  | .err .EINTR => go same
  | .wouldBlock _ | .err .EAGAIN =>
    pollFd fd 1
    go same
  | .err e =>
    if j.src.isSome then let _ ← closeFd fd
    go (.report (pathError "read" (j.src.getD "/dev/stdin") e))

private def endWrite (fd : Fd) (why : AfterWrite) (result : Ret Unit) : Round := do
  match why with
  | .exit rc =>
    match result with
    | .ok _ => return .inr rc
    | _ => return .inr 1
  | .file f path jobs =>
    let closed ← closeFd fd
    match result,closed with
    | .err e,_ => go (.report (fileWriteError f "write" path e))
    | _,.err e => go (.report (fileWriteError f "close" path e))
    | .ok _,.ok _ => go (.batch f jobs)
    | _,_ => go (.report (fileWriteError f "write" path .EAGAIN))

private def writeRound (w : BufWriter) (why : AfterWrite) : Round := do
  if w.remaining.isEmpty then return ← endWrite w.fd why (.ok ())
  let r ← FreeSys.call (PolyOp.mutate (.stream w.fd w.remaining.toByteArray none)).toSys hIo
  match r with
  | .wouldBlock _ | .err .EAGAIN =>
    pollFd w.fd 4
    go (.writing w why)
  | _ =>
    match w.receive r with
    | .ready next => go (.writing next why)
    | .stopped (result,_) => endWrite w.fd why result

def step (convert : Convert) : State → Round
  | .boot => do
    let .ok args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
      | return .inl (.report ⟨"could not read arguments",""⟩)
    match parse convert (args.map decode) with
    | .failed issue => go (.report issue)
    | .banner s => go (say 1 s 0)
    | .convert f => go (.start f)
  | .start f => startFiles f
  | .walk w => walkRound w
  | .listDir w d st => listRound w d st
  | .prepare f entries => do
    match ← prepareJobs f entries with
    | .ok jobs => go (.batch f jobs)
    | .error issue => go (.report issue)
  | .batch _ [] => return .inr 0
  | .batch f (j :: jobs) => openRead f j jobs
  | .reading f j jobs fd chunks => readRound convert f j jobs fd chunks
  | .writing w why => writeRound w why
  | .report issue => do
    let nc ← noColor
    go (say 2 (showIssue issue (!nc)) 1)

def run (convert : Convert) : PosixMachine CoreCaps State UInt32 :=
  ⟨.boot,step convert⟩

end Md.Cli
