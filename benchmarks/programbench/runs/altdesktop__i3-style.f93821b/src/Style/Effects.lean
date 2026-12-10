import Style.Platform
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Style.Effects
open LojitaCtx.Posix LojitaCtx.Io Style.Platform

private inductive TempState where
  | create
  | writing (path : String) (fd : Fd) (s : WriteProgress)

private def temporary (dir : String) (data : Bytes) : PosixMachine CoreCaps TempState (Ret String) :=
  ⟨.create, fun
    | .create => do
      match ← FreeSys.call (PolyOp.observe (.entropy 12)).toSys hClock with
      | .ok id =>
        let name := dir ++ "/i3-style-" ++ String.intercalate "-" (id.data.toList.map (fun b => toString b.toNat))
        let flags : OpenFlags := {access := .writeOnly, create := true, excl := true, cloexec := true}
        match ← FreeSys.call (PolyOp.acquire (.openFile none (bytes name) flags 0o600)).toSys hFs with
        | .ok fd => return .inl (.writing name fd (.ready {fd := fd, remaining := data}))
        | .err .EEXIST => return .inl .create
        | r => return .inr (r.map (fun _ => name))
      | .err e => return .inr (.err e)
      | .wouldBlock w => return .inr (.wouldBlock w)
    | .writing name fd s => do
      match ← (writeAll hIo {fd := fd, remaining := []}).step s with
      | .inl next => return .inl (.writing name fd next)
      | .inr (r,_) =>
        let closed ← closeFd fd
        let res := FsLib.afterClose r closed
        match res with
        | .ok () => return .inr (.ok name)
        | err =>
          let _ ← FreeSys.call (PolyOp.mutate (.graph (.unlink none (bytes name) false))).toSys hFs
          return .inr (err.map fun _ => name)⟩

inductive Effect where
  | inputs
  | existsPath (path : String)
  | readFile (path : String)
  | writeFile (path : String) (data : Bytes)
  | writeFd (fd : Fd) (data : Bytes)
  | runCmd (ds : List String) (cmd : String) (args : List String)
  | tempFile (dir : String) (data : Bytes)
  | unlink (path : String)

abbrev Effect.Result : Effect → Type
  | .inputs => Inputs
  | .existsPath _ => Bool
  | .readFile _ => Ret Bytes
  | .writeFile .. | .writeFd .. | .unlink .. => Ret Unit
  | .runCmd .. => Ret ProcessOutput
  | .tempFile .. => Ret String

private def Effect.State : Effect → Type
  | .inputs | .existsPath _ | .unlink _ => Unit
  | .readFile _ => Option (Fd × ReadProgress)
  | .writeFile .. => Option (Fd × WriteProgress)
  | .writeFd .. => WriteProgress
  | .runCmd .. => Platform.ProcState
  | .tempFile .. => TempState

private def Effect.machine (e : Effect) : PosixMachine CoreCaps e.State e.Result :=
  match e with
  | .inputs => PosixMachine.ofFree Platform.inputs
  | .existsPath p => PosixMachine.ofFree (pathExists p)
  | .readFile p => FsLib.readFileAll hIo hFs (bytes p)
  | .writeFile p bs => FsLib.writeFileTrunc hIo hFs (bytes p) bs
  | .writeFd fd bs => (writeAll hIo {fd, remaining := bs}).map Prod.fst
  | .runCmd ds cmd args => process ds cmd args
  | .tempFile dir bs => temporary dir bs
  | .unlink p => PosixMachine.ofFree (FreeSys.call (PolyOp.mutate (.graph (.unlink none (bytes p) false))).toSys hFs)

inductive Script (α : Type) where
  | ret (x : α)
  | act (e : Effect) (next : e.Result → Script α)

def Script.bind (s : Script α) (thenDo : α → Script β) : Script β :=
  match s with
  | .ret x => thenDo x
  | .act e k => .act e fun r => (k r).bind thenDo

def perform (e : Effect) : Script e.Result := .act e .ret

inductive DriverState (α : Type) where
  | select (s : Script α)
  | advance (e : Effect) (s : e.State) (k : e.Result → Script α)

def interpret (s : Script α) : PosixMachine CoreCaps (DriverState α) α :=
  ⟨.select s, fun
    | .select (.ret x) => pure (.inr x)
    | .select (.act e k) => pure (.inl (.advance e e.machine.init k))
    | .advance e st k => do
      match ← e.machine.step st with
      | .inl n => return .inl (.advance e n k)
      | .inr r => return .inl (.select (k r))⟩

end Style.Effects
