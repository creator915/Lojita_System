import Argc.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
namespace Argc.Process

open LojitaCtx.Posix LojitaCtx.Io Argc.Types

private def ioC : .fdIoCap ∈ CoreCaps := .head _
private def fsC : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
private def clockC : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
private def procC : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
private def bs (s : String) := s.toUTF8.data.toList

structure Command where
  exe : String
  args : List String
  env : Env
  cwd : String
  input : Option Bytes := none

structure Output where
  outData : Bytes := []
  errData : Bytes := []
  status : UInt32 := 0

private def close (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys ioC
  pure ()

-- Unlink exclusive scratch streams before handing them to either endpoint.
-- This keeps independent stdout and stderr drains from deadlocking on pipe
-- capacity, including when the caller is itself feeding standard input.
private def anonymousFile : FreeSys CoreCaps (Option Fd) := do
  let .ok key ← FreeSys.call (PolyOp.observe (.entropy 16)).toSys clockC | return none
  let name := bs ("/tmp/argc-stream-" ++ String.intercalate "-" (key.data.toList.map toString))
  let r ← FreeSys.call (PolyOp.acquire (.openFile none name {access := .readWrite, create := true, excl := true, nofollow := true, cloexec := true} 0o600)).toSys fsC
  let .ok fd := r | return none
  let .ok () ← FreeSys.call (PolyOp.mutate (.graph (.unlink none name false))).toSys fsC
    | close fd; return none
  return some fd

private def rewind (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.setAttr (.seek fd 0 .set)).toSys ioC
  pure ()

private def writer (fd : Fd) (data : Bytes) := writeAll ioC {fd,remaining := data}
private def reader (fd : Fd) := readAll ioC {fd}

inductive Phase where
  | start
  | writing (fd : Fd) (st : WriteProgress)
  | spawn (inputFd : Option Fd)
  | waitExit (child out err : Fd)
  | stdoutRead (out err : Fd) (st : ReadProgress) (rc : UInt32)
  | stderrRead (err : Fd) (st : ReadProgress) (result : Output)

private def failed (e : String) : Output := {status := 126,errData := bs (e ++ "\n")}

def invoke (spec : Command) : PosixMachine CoreCaps Phase Output :=
  ⟨.start, fun
    | .start => do
      if let some data := spec.input then
        let some fd ← anonymousFile | return .inr (failed "Cannot allocate input stream")
        return .inl (.writing fd (writer fd data).init)
      return .inl (.spawn none)
    | .writing fd state => do
      match ← (writer fd []).step state with
      | .inl next => return .inl (.writing fd next)
      | .inr (.ok _, _) => rewind fd; return .inl (.spawn (some fd))
      | .inr _ => close fd; return .inr (failed "Cannot write input stream")
    | .spawn inp => do
      let closeIn := inp.elim (pure ()) close
      let some out ← anonymousFile | closeIn; return .inr (failed "Cannot allocate output stream")
      let some err ← anonymousFile | close out; closeIn; return .inr (failed "Cannot allocate error stream")
      let sp : SpawnSpec := {
        program := bs spec.exe, argv := spec.args.map bs, cwd := some (bs spec.cwd)
        envOverride := some (spec.env.map (fun (k,v) => (bs k,bs v)))
        fdMap := [(inp.getD 0,0),(out,1),(err,2)]
      }
      let r ← FreeSys.call (PolyOp.acquire (.spawnChild sp)).toSys procC
      closeIn
      match r with
      | .ok ch => return .inl (.waitExit ch out err)
      | _ => close out; close err; return .inr (failed ("Cannot execute " ++ spec.exe))
    | .waitExit ch out err => do
      let r ← FreeSys.call (PolyOp.observe (.childReap ch true)).toSys procC
      match r with
      | .ok none | .err .EINTR =>
        let _ ← FreeSys.call (PolyOp.await (.poll [{fd := ch, events := 1}] (some 2) false)).toSys ioC
        return .inl (.waitExit ch out err)
      | .ok (some res) =>
        close ch; rewind out; rewind err
        let rc := match res.status with | .exited c => c | .signaled n => 128+n
        return .inl (.stdoutRead out err (reader out).init rc.toUInt32)
      | _ =>
        close ch; close out; close err
        return .inr (failed "Cannot wait for child")
    | .stdoutRead out err st rc => do
      match ← (reader out).step st with
      | .inl next => return .inl (.stdoutRead out err next rc)
      | .inr (r,_) =>
        close out
        return .inl (.stderrRead err (reader err).init {status := rc,outData := match r with | .ok val => val | _ => []})
    | .stderrRead err st result => do
      match ← (reader err).step st with
      | .inl next => return .inl (.stderrRead err next result)
      | .inr (r,_) =>
        close err
        return .inr {result with errData := match r with | .ok val => val | _ => []}⟩

end Argc.Process
