import Hck.Types
import Hck.Runtime
import Hck.Inflate
import LojitaCtx.Io.FsLib
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Hck.Codec

open Hck.Types LojitaCtx.Posix

private def ioCap : .fdIoCap ∈ CoreCaps := .head _
private def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def procCap : .procCap ∈ CoreCaps :=
  .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

private def osError := Hck.Runtime.errnoText

private inductive Decoder where
  | tgz | xz | bz2 | zst

private def decoder? (path : String) : Option Decoder :=
  if path.endsWith ".tgz" || path.endsWith ".Z" then some .tgz
  else if path.endsWith ".xz" || path.endsWith ".txz" || path.endsWith ".lzma" then some .xz
  else if path.endsWith ".bz2" || path.endsWith ".tbz2" then some .bz2
  else if path.endsWith ".zst" || path.endsWith ".zstd" then some .zst
  else none

private def Decoder.tool : Decoder → String
  | .tgz => "gzip"
  | .xz => "xz"
  | .bz2 => "bzip2"
  | .zst => "zstd"

/-- Owned descriptors in a running external decompression process. -/
structure Transfer where
  child : Fd
  stdoutPipe : Option Fd := none
  stderrPipe : Option Fd := none
  stdoutRev : List ByteArray := []
  stderrRev : List ByteArray := []

inductive CodecState where
  | start
  | transfer (s : Transfer)
  | reap (s : Transfer) (failure : Option String)

private abbrev Action := FreeSys CoreCaps

private def checked {α : Type} : Ret α → Except Errno α
  | .ok a => .ok a
  | .err e => .error e
  | .wouldBlock _ => .error .EAGAIN

-- Linux close releases the fd even on EINTR; never retry it by number.
private def closeFd (fd : Fd) : Action Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys ioCap
  pure ()

private def withSource {α : Type} (path : String) (k : Fd → Action (Except Errno α)) : Action (Except Errno α) := do
  match checked (← FreeSys.call
      (PolyOp.acquire (.openFile none (bytes path) { access := .readOnly, cloexec := true } 0)).toSys fsCap) with
  | .error e => return .error e
  | .ok fd =>
    let r ← k fd
    closeFd fd
    return r

/-- Keep the host end only after a successful spawn; close the guest end in
    the parent on both branches. Only the host end is made non-blocking. -/
private def withPipe {α : Type} (k : Fd → Fd → Action (Except Errno α)) : Action (Except Errno α) := do
  match checked (← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys ioCap) with
  | .error e => return .error e
  | .ok (rd, wr) =>
    let (host, guest) := (rd, wr)
    let flags ← FreeSys.call (PolyOp.setAttr (.nonblock host true)).toSys ioCap
    let r ← match checked flags with
      | .error e => pure (.error e)
      | .ok () => k host guest
    closeFd guest
    match r with
    | .error _ => closeFd host
    | .ok _ => pure ()
    return r

private def launch (program name path : String) (src dst host : Fd) : Action (Except Errno Transfer) :=
  withPipe fun diag childDiag => do
    let spec : SpawnSpec := {
      program := bytes program
      argv := [name, "-d", "-c", "--", path].map bytes
      fdMap := [(src, 0), (dst, 1), (childDiag, 2)]
      newProcessGroup := true
    }
    let child ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys procCap
    return (checked child).map fun c =>
      { child := c, stdoutPipe := some host, stderrPipe := some diag }

private def prepare (program name path : String) : Action (Except Errno Transfer) :=
  withSource "/dev/null" fun src => withPipe fun host childOut =>
    launch program name path src childOut host

private inductive Lane where
  | output | diag

private def interests (s : Transfer) : List (Lane × PollReq) :=
  (s.stderrPipe.toList.map fun fd => (.diag, { fd, events := 1 })) ++
  (s.stdoutPipe.toList.map fun fd => (.output, { fd, events := 1 }))

private def readyLane : List (Lane × PollReq) → List Nat → Option (Lane × Fd × Nat)
  | (k, req) :: ks, m :: ms =>
    if m == 0 then readyLane ks ms else some (k, req.fd, m)
  | _, _ => none

private def receive (s : Transfer) (fd : Fd) (isDiag : Bool) : Action (Except Errno Transfer) := do
  let readRes : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys ioCap
  match readRes with
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return .ok s
  | .err e => return .error e
  | .ok chunk =>
    if chunk.size == 0 then
      closeFd fd
      return .ok (if isDiag then {s with stderrPipe := none} else {s with stdoutPipe := none})
    else
      return .ok (if isDiag then {s with stderrRev := chunk :: s.stderrRev}
                  else {s with stdoutRev := chunk :: s.stdoutRev})

-- Advance only a ready pipe. HUP on a reader does not imply an empty pipe:
-- keep reading until the kernel returns zero bytes.
private def pump (s : Transfer) (reqs : List (Lane × PollReq)) : Action (Except Errno Transfer) := do
  let polled : Ret (List Nat) ← FreeSys.call (PolyOp.await (.poll (reqs.map Prod.snd) none false)).toSys ioCap
  match polled with
  | .err .EINTR | .err .EAGAIN | .wouldBlock _ => return .ok s
  | .err e => return .error e
  | .ok masks =>
    if masks.length != reqs.length then return .error .EIO
    match readyLane reqs masks with
    | none => return .ok s
    | some (k, fd, mask) =>
      if mask &&& 32 != 0 then return .error .EBADF
      match k with
      | .output => receive s fd false
      | .diag => receive s fd true

private def collect (revChunks : List ByteArray) : Bytes :=
  revChunks.reverse.flatMap (fun c => c.data.toList)

private def diagnostic (s : Transfer) (fallback : String) : String :=
  let raw := (String.fromUTF8? (collect s.stderrRev).toByteArray).getD ""
  let msg := raw.trimAscii.toString
  if msg.isEmpty then fallback
  else
    let bar := "-------------------------------------------------------------------------------"
    "\n" ++ bar ++ "\n" ++ msg ++ "\n" ++ bar

private def childResult (name : String) (s : Transfer) : ExitStatus → Except String Bytes
  | .exited 0 => .ok (collect s.stdoutRev)
  | .exited code => .error (diagnostic s (name ++ " exited with status " ++ toString code))
  | .signaled sig => .error (diagnostic s (name ++ " terminated by signal " ++ toString sig))

private abbrev Round := Action (Sum CodecState (Except String Bytes))

private def abortTransfer (s : Transfer) (e : Errno) : Round := do
  for (_, req) in interests s do closeFd req.fd
  let _ ← FreeSys.call (PolyOp.mutate (.signalChild s.child 9 true)).toSys procCap
  return .inl (.reap {s with stdoutPipe := none, stderrPipe := none} (some (osError e)))

private def transferRound (s : Transfer) : Round := do
  let reqs := interests s
  if reqs.isEmpty then return .inl (.reap s none)
  match ← pump s reqs with
  | .ok t => return .inl (.transfer t)
  | .error e => abortTransfer s e

private def runJob (program name path : String) : PosixMachine CoreCaps CodecState (Except String Bytes) :=
  ⟨.start, fun
    | .start => do
      match ← prepare program name path with
      | .error .EINTR => return .inl .start
      | .error e => return .inr (.error (osError e))
      | .ok s => return .inl (.transfer s)
    | .transfer s => transferRound s
    | .reap s failure => do
      let r : Ret (Option ChildReap) ← FreeSys.call (PolyOp.observe (.childReap s.child false)).toSys procCap
      match r with
      | .err .EINTR | .err .EAGAIN | .wouldBlock _ | .ok none => return .inl (.reap s failure)
      | .err e =>
        closeFd s.child
        return .inr (.error (failure.getD (osError e)))
      | .ok (some reaped) =>
        closeFd s.child
        return .inr (match failure with
          | some e => .error e
          | none => childResult name s reaped.status)⟩

private def findPath (name : String) : List String → Action (Option String)
  | [] => pure none
  | dir :: rest => do
    let path := (if dir.isEmpty then "." else dir) ++ "/" ++ name
    match ← FreeSys.call (PolyOp.getAttr (.access none (bytes path) 1 false)).toSys fsCap with
    | .ok _ => return some path
    | _ => findPath name rest

private def findProgram (name : String) : Action (Option String) := do
  let r : Ret (List (Bytes × Bytes)) ← FreeSys.call (PolyOp.getAttr .environ).toSys Hck.Runtime.hEnv
  let env := match r with | .ok vs => vs | _ => []
  let paths := ((env.find? (·.1 == bytes "PATH")).bind (fun entry =>
      String.fromUTF8? entry.2.toByteArray)).getD "/usr/bin:/bin"
  findPath name (paths.splitOn ":")

private def readPacked (fd : Fd) : PosixMachine CoreCaps (List ByteArray) (Ret Bytes) :=
  ⟨[], fun chunks => do
    let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys ioCap
    match r with
    | .ok block => if block.size == 0 then return .inr (.ok (collect chunks))
                   else return .inl (block :: chunks)
    | .err .EINTR => return .inl chunks
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)⟩

def rawFile (path : String) :=
  let acq := FreeSys.call (PolyOp.acquire (.openFile none (bytes path) {cloexec := true} 0)).toSys fsCap
  (LojitaCtx.Io.FsLib.withFd ioCap acq readPacked).map Hck.Runtime.convert

private def external (d : Decoder) (path : String) :=
  Hck.Runtime.follow (PosixMachine.ofFree (findProgram d.tool)) fun p =>
    Hck.Runtime.choice <| match p with
    | none => .inl (rawFile path)
    | some program => .inr (runJob program d.tool path)

def readCompressed (cfg : Opts) (path : String) :=
  if !cfg.decompress then none
  else if path.endsWith ".gz" then
    some (Hck.Runtime.choice (.inl ((rawFile path).map fun r => r.bind Hck.Inflate.gunzip)))
  else (decoder? path).map fun d => Hck.Runtime.choice (.inr (external d path))

end Hck.Codec
