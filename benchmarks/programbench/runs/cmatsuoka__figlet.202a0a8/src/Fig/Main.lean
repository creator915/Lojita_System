import Fig.Types
import Fig.Runtime
import Fig.Archive
import Fig.Cli
import Fig.FontParse
import Fig.Control
import Fig.Flow
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
namespace Fig.Main
open Fig.Types Fig.Runtime LojitaCtx.Posix LojitaCtx.Io

structure Loaded where
  ctrl : Fig.Control.State := Fig.Control.initial
  font : Font := default

def install (acc : Loaded) (r : Resource) (path : String) (raw : Bytes) : Except String Loaded := do
  -- Deflated local members are compressed FIGlet resources. Other
  -- formats follow the ordinary text-reader path.
  let data := if raw.take 4 == [80,75,3,4] && raw.getD 8 0 == 8 && raw.getD 9 0 == 0 then
      (Fig.Archive.unpack raw).toOption.getD raw
    else raw
  match r.kind with
  | .font =>
    let f ← Fig.FontParse.parseAs (path.endsWith ".tlf") data
    return { acc with font := f }
  | .control =>
    let c ← Fig.Control.load acc.ctrl data
    return { acc with ctrl := c }

inductive Phase where
  | acquire
  | loading (name : String) (cfg : Config) (msg : Option Bytes) (s : LoadState Loaded)
  | reading (stream : Fig.Flow.Stream)
  | writing (io : WriteProgress) (next : Phase)
  | exitCode (rc : UInt32)

def emit (fd : Fd) (bs : Bytes) (next : Phase) : Phase :=
  if bs.isEmpty then next else .writing (.ready {fd, remaining := bs}) next

def beginDrawing (cfg : Config) (acc : Loaded) (msg : Option Bytes) : Phase :=
  let stream := Fig.Flow.start cfg acc.font acc.ctrl
  match msg with
  | some input => emit 1 (Fig.Flow.message stream input) (.exitCode 0)
  | none => .reading stream

private def waitFd (fd mask : Nat) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.await (.poll [{fd, events := mask}] none false)).toSys hIo
  return ()

def step : Phase → FreeSys CoreCaps (Phase ⊕ UInt32)
  | .acquire => do
    let inv ← invocation
    let args := (inv.envDir.toList.flatMap fun d => ["-d", d]) ++ inv.args
    let result := Fig.Cli.parseViews inv.prog args inv.columns inv.strictOptions
    match result.immediate with
    | some (rc,out,err) => return .inl (emit 1 (argBytes out) (emit 2 (argBytes err) (.exitCode rc)))
    | none =>
      let c := result.cfg
      return .inl (.loading inv.prog c result.msg (.next {} (resources c)))
  | .loading prog c msg s => do
    match ← (loadFiles c.directory [] {} install).step s with
    | .inl t => return .inl (.loading prog c msg t)
    | .inr (.error e) => return .inl (emit 2 (argBytes (diagnostic prog e)) (.exitCode 1))
    | .inr (.ok acc) => return .inl (beginDrawing c acc msg)
  | .reading stream => do
    match ← FreeSys.call (PolyOp.observe (.stream 0 16384 none)).toSys hIo with
    | .ok chunk =>
      if chunk.isEmpty then return .inl (emit 1 (Fig.Flow.finish stream) (.exitCode 0))
      let (next,out) := Fig.Flow.feed stream chunk.data.toList
      return .inl (emit 1 out (.reading next))
    | .err .EINTR => return .inl (.reading stream)
    | .err .EAGAIN | .wouldBlock _ =>
      waitFd 0 1
      return .inl (.reading stream)
    | .err _ => return .inr 1
  | .writing s next => do
    match ← (send 1 []).step s with
    | .inl t => return .inl (.writing t next)
    | .inr (.ok (),_) => return .inl next
    | .inr (.err .EAGAIN,w) | .inr (.wouldBlock _,w) =>
      waitFd w.fd 4
      return .inl (.writing (.ready w) next)
    | .inr _ => return .inr 1
  | .exitCode rc => pure (.inr rc)

def app : PosixMachine CoreCaps Phase UInt32 := ⟨.acquire, step⟩

end Fig.Main
