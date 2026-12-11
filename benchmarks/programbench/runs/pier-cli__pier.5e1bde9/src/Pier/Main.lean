import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
import Pier.Types
import Pier.Args
import Pier.Host
import Pier.Catalog
import Pier.Run
namespace Pier.Main
open LojitaCtx.Posix LojitaCtx.Oracle Pier.Types Pier.Host

def branch {A S T : Type} (p : PosixMachine CoreCaps S A ⊕ PosixMachine CoreCaps T A) :
    PosixMachine CoreCaps (S ⊕ T) A :=
  match p with
  | .inl m => ⟨.inl m.init, fun state => do
      let s := match state with | .inl x => x | _ => m.init
      match ← m.step s with
      | .inl next => return .inl (.inl next)
      | .inr a => return .inr a⟩
  | .inr m => ⟨.inr m.init, fun state => do
      let s := match state with | .inr x => x | _ => m.init
      match ← m.step s with
      | .inl next => return .inl (.inr next)
      | .inr a => return .inr a⟩

def dispatch (env : Env) (opts : Options) :=
  (Catalog.load env opts).bind fun result =>
    PosixMachine.doneOr <| match result with
    | .error err => .inl err
    | .ok (path,cfg) =>
      .inr <| branch <| match Catalog.plan cfg opts.action with
        | .run sc args => .inl (Run.execute env cfg sc args opts.verbose)
        | p => .inr (Catalog.update env path cfg p)

def app :=
  let program := (PosixMachine.ofFree inputs).bind fun (argv,env,term) =>
    PosixMachine.doneOr <| match Args.parse argv (env.lookup "PIER_CONFIG_PATH") term with
      | .error report => .inl report
      | .ok opts => .inr (dispatch env opts)
  program.bind finish

end Pier.Main
