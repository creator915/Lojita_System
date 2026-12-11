import Rg.Types
import Rg.InputRules
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Rg.InputProcess
open LojitaCtx.Posix Rg.Types Rg.InputRules

private def procCap : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def unix {α : Type} : Ret α → Except Errno α
  | .ok x => .ok x
  | .err e => .error e
  | .wouldBlock _ => .error .EAGAIN

private def releaseFd (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

private def releaseOpt : Option Fd → FreeSys CoreCaps Unit
  | none => pure ()
  | some fd => releaseFd fd

private def fileDiag (p msg : String) : String := "rg: " ++ p ++ ": " ++ msg ++ "\n"

private def commandInfo (f : Filter) : String :=
  (if f.pre then "preprocessor" else "decompressor") ++ " command"

private def shown (f : Filter) : String :=
  "'" ++ String.intercalate " " ((f.program :: f.args).map (fun s => reprStr s)) ++ "'"

private def startError (path : String) (f : Filter) (e : Errno) : String :=
  fileDiag path (commandInfo f ++ " could not start: " ++ shown f ++ ": " ++ errText e)

private def usable (program : Bytes) : FreeSys CoreCaps (Except Errno Unit) := do
  match unix (← FreeSys.call (PolyOp.getAttr (.access none program 1 true)).toSys hFs) with
  | .error e => return .error e
  | .ok _ =>
    match unix (← FreeSys.call (PolyOp.getAttr (.stat (.atPath none program true))).toSys hFs) with
    | .ok st => return if st.kind == .regular then .ok () else .error .EACCES
    | .error e => return .error e

private def findProgram (miss : Errno) : List Bytes → FreeSys CoreCaps (Except Errno Bytes)
  | [] => pure (.error miss)
  | p :: ps => do
    match ← usable p with
    | .ok _ => return .ok p
    | .error .EACCES => findProgram .EACCES ps
    | .error .ENOENT | .error .ENOTDIR => findProgram miss ps
    | .error e => return .error e

private def forbidden (cmd : String) : Bool :=
  let name := (cmd.splitOn "/").getLast?.getD ""
  ["sh","ash","dash","bash","ksh","mksh","zsh","csh","tcsh","fish",
   "rg","ripgrep","grep","egrep","fgrep","rgrep","ugrep","ag","ack"].contains name

private def resolve (f : Filter) : FreeSys CoreCaps (Except Errno Bytes) := do
  let name := b f.program
  if name.isEmpty || name.contains 0 || f.args.any (fun s => (b s).contains 0) then return .error .EINVAL
  if forbidden f.program then return .error .EACCES
  if name.contains 47 then findProgram .ENOENT [name] else
    let env : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
    let dirs : Bytes := match env with
      | .ok es => ((es.find? (fun kv => kv.1 == b "PATH")).map Prod.snd).getD (b "/bin:/usr/bin")
      | _ => b "/bin:/usr/bin"
    let paths := (dirs.splitOn 58).map (fun d => (if d.isEmpty then b "./" else d ++ [47]) ++ name)
    findProgram .ENOENT paths

structure Channel where
  fd : Option Fd
  chunks : List ByteArray := []

structure Live where
  pidFd : Fd
  out : Channel
  err : Channel

-- Scoped pipe allocation: the child-facing writer is always closed by the
-- parent. Ownership of the reader transfers only if everything inside succeeds.
private def pipeFor {α : Type} (use : Fd → FreeSys CoreCaps (Except Errno α)) :
    FreeSys CoreCaps (Except Errno (Fd × α)) := do
  match unix (← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo) with
  | .error e => return .error e
  | .ok (rd,wr) =>
    let r ← use wr
    releaseFd wr
    match r with
    | .ok a => return .ok (rd,a)
    | .error e => releaseFd rd; return .error e

-- No command-line parser, interpolation, shell fallback or delegation to a
-- search engine. The executable, argv entries and input descriptor are distinct.
private def launch (path : String) (f : Filter) (program : Bytes) :
    FreeSys CoreCaps (Except String Live) := do
  match unix (← FreeSys.call (PolyOp.acquire (.openFile none (b path) {cloexec := true} 0)).toSys hFs) with
  | .error e => return .error (fileDiag path (errText e))
  | .ok src =>
    let child ← pipeFor fun outW => pipeFor fun errW => do
      let spec : SpawnSpec := {
        program := program, argv := (f.program :: f.args).map b
        fdMap := [(src,0),(outW,1),(errW,2)], newProcessGroup := true }
      return unix (← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys procCap)
    releaseFd src
    match child with
    | .ok (out,err,pidFd) => return .ok ⟨pidFd,⟨some out,[]⟩,⟨some err,[]⟩⟩
    | .error e => return .error (startError path f e)

private def chunkBytes (cs : List ByteArray) : Bytes :=
  cs.foldl (fun acc chunk => chunk.data.foldr List.cons acc) []

private def readReady (ch : Channel) (ready : Bool) : FreeSys CoreCaps (Except Errno Channel) := do
  if !ready then return .ok ch
  let some fd := ch.fd | return .ok ch
  match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
  | .ok data =>
    if data.isEmpty then
      releaseFd fd
      return .ok {ch with fd := none}
    else return .ok {ch with chunks := data :: ch.chunks}
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return .ok ch
  | .err e => return .error e

abbrev Collected := Except String (List ByteArray × List ByteArray)

inductive State where
  | start
  | drain (live : Live)
  | waitChild (pidFd : Fd) (r : Collected)

private abbrev Progress := Sum State (Except String (Bytes × String))

private def abortChild (l : Live) (failure : String) : FreeSys CoreCaps Progress := do
  let _ ← FreeSys.call (PolyOp.mutate (.signalChild l.pidFd 9 true)).toSys procCap
  releaseOpt l.out.fd
  releaseOpt l.err.fd
  return .inl (.waitChild l.pidFd (.error failure))

private def drain (path : String) (l : Live) : FreeSys CoreCaps Progress := do
  let fds := l.out.fd.toList ++ l.err.fd.toList
  if fds.isEmpty then return .inl (.waitChild l.pidFd (.ok (l.out.chunks,l.err.chunks)))
  let reqs : List PollReq := fds.map fun fd => ⟨fd,1⟩
  match ← FreeSys.call (PolyOp.await (.poll reqs none false)).toSys hIo with
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return .inl (.drain l)
  | .err e => abortChild l (fileDiag path (errText e))
  | .ok masks =>
    if masks.length != fds.length then abortChild l (fileDiag path (errText .EIO))
    else
      let outReady := l.out.fd.isSome && masks.head? != some 0
      let errReady := l.err.fd.isSome && masks.getLast? != some 0
      match ← readReady l.out outReady with
      | .error e => abortChild l (fileDiag path (errText e))
      | .ok out =>
        match ← readReady l.err errReady with
        | .error e => abortChild {l with out := out} (fileDiag path (errText e))
        | .ok err => return .inl (.drain {l with out := out, err := err})

private def failureMessage (path : String) (f : Filter) (cs : List ByteArray) : String :=
  let err := (str (chunkBytes cs)).trimAscii.toString
  let sep := "-------------------------------------------------------------------------------"
  let detail := if err.isEmpty then "<stderr is empty>\n" else "\n" ++ sep ++ "\n" ++ err ++ "\n" ++ sep ++ "\n"
  let cmd := if f.pre then commandInfo f ++ " failed: " ++ shown f ++ ": " else ""
  "rg: " ++ path ++ ": " ++ cmd ++ detail

private def reap (path : String) (f : Filter) (pidFd : Fd) (r : Collected) : FreeSys CoreCaps Progress := do
  match ← FreeSys.call (PolyOp.observe (.childReap pidFd false)).toSys procCap with
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ | .ok none => return .inl (.waitChild pidFd r)
  | .err e =>
    releaseFd pidFd
    return .inr (.error (match r with | .error earlier => earlier | _ => fileDiag path (errText e)))
  | .ok (some info) =>
    releaseFd pidFd
    return .inr (match r with
      | .error e => .error e
      | .ok (out,err) => match info.status with
        | .exited 0 => .ok (chunkBytes out,"")
        | _ => .ok (chunkBytes out,failureMessage path f err))

def runBoth (path : String) (f : Filter) : PosixMachine CoreCaps State (Except String (Bytes × String)) :=
  ⟨.start,fun
    | .start => do
      match ← resolve f with
      | .error e => return .inr (.error (startError path f e))
      | .ok program =>
        match ← launch path f program with
        | .error msg => return .inr (.error msg)
        | .ok l => return .inl (.drain l)
    | .drain l => drain path l
    | .waitChild fd r => reap path f fd r⟩

def run (path : String) (f : Filter) : PosixMachine CoreCaps State (Except String Bytes) :=
  (runBoth path f).map fun
    | .ok (bs,e) => if e.isEmpty then .ok bs else .error e
    | .error e => .error e

end Rg.InputProcess
