import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
import Tex.Types
import Tex.Runtime
import Tex.Settings
import Tex.Service
import Tex.Docs
namespace Tex.Dispatch

open LojitaCtx.Posix LojitaCtx.Oracle Tex.Types Tex.Runtime

def program {S : Type}
    (parse : List String → Except Reply Opts)
    (applyConfig : Opts → String → Except String Opts)
    (paths : Opts → Mach S (List String × Bool))
    (valid : String → Bool) (showOpts : Opts → String) (fmt : Tex.Service.Format) :=
  let start : Action (List String × Nat) := do
    let args ← getArgs
    let pid ← getPid
    return (args, pid)
  let dispatch (args : List String) (pid : Nat) :=
    PosixMachine.doneOr (A := Reply) <| match parse args with
    | .error r => .inl r
    | .ok o =>
      if let some shell := o.completion then .inl {out := Tex.Docs.completion shell}
      else if o.man then .inl {out := Tex.Docs.man}
      else .inr <| next (Tex.Settings.resolve applyConfig o pid) fun c =>
        PosixMachine.doneOr (A := Reply) <| match c with
        | .error r => .inl r
        | .ok opts => .inr <| next (paths opts) fun (files, hasDir) =>
          Tex.Service.payload fmt valid showOpts {opts with files := files} hasDir pid
  next (next (PosixMachine.ofFree start) (fun (args, pid) => dispatch args pid)) emit

end Tex.Dispatch
