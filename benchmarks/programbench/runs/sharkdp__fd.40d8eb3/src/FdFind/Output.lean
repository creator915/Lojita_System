import FdFind.Types
import FdFind.OutRender
import FdFind.OutCommand
import FdFind.OutWriter
import FdFind.OutExec
import LojitaCtx.Io.Buf
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Errno
namespace FdFind.Output

open FdFind.Types FdFind.OutRender FdFind.OutCommand FdFind.OutWriter
open LojitaCtx.Io LojitaCtx.Posix

inductive State where
  | done (code : UInt32)
  | diagnostic (code : UInt32) (w : WriteProgress)
  | records (r : Renderer) (todo : List Entry)
  | flush (r : Renderer) (rest : List Entry) (w : WriteProgress)
  | execute (s : FdFind.OutExec.State)

private def initial (cfg : Config) (rt : RunEnv) (entries : List Entry) : State :=
  if cfg.listDetails || !cfg.cmd.isEmpty then
    let plan := if cfg.listDetails then .ok (lsCommand (useColor cfg rt) (useLink cfg rt))
                else parseCommand cfg.cmd cfg.batch
    match plan with
    | .error msg => .diagnostic 2 (writer 2 (bytes msg))
    | .ok cmd =>
      if cfg.quiet then .done (if entries.isEmpty then 1 else 0) else
        .execute (.initial (jobs cmd cfg.separator cfg.batchSize rt entries))
  else if cfg.quiet then .done (if entries.isEmpty then 1 else 0)
  else .records (renderer cfg rt) entries

private def collect (r : Renderer) (acc : String) : List Entry → String × List Entry
  | [] => (acc, [])
  | e :: es =>
    let b := acc ++ r.record e
    if b.utf8ByteSize >= 65536 then (b, es) else collect r b es

def advance (cfg : Config) (rt : RunEnv) : State → FreeSys CoreCaps (State ⊕ UInt32)
  | .done code => pure (.inr code)
  | .diagnostic code w => do
    match ← pump w with
    | .inl w' => return .inl (.diagnostic code w')
    | .inr _ => return .inr code
  | .records _ [] => pure (.inr 0)
  | .records r es =>
    let (chunk,rest) := collect r "" es
    pure (.inl (.flush r rest (writer 1 (bytes chunk))))
  | .flush r rest w => do
    match ← pump w with
    | .inl w' => return .inl (.flush r rest w')
    | .inr (.ok _) => return .inl (.records r rest)
    | .inr (.err .EPIPE) => return .inr 0
    | .inr _ => return .inr 1
  | .execute s => do
    match ← FdFind.OutExec.step cfg rt s with
    | .inr rc => return .inr rc
    | .inl s' => return .inl (.execute s')

/-- Consume already selected, prefixed entries. The process current directory is
    the traversal base directory. No matches is success except in quiet mode. -/
def output (cfg : Config) (rt : RunEnv) (entries : List Entry) : PosixMachine CoreCaps State UInt32 :=
  {init := initial cfg rt entries, step := advance cfg rt}

end FdFind.Output
