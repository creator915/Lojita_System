import Clog.Platform
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Clog.Effects
open Clog.Platform LojitaCtx.Posix LojitaCtx.Io

inductive Cmd where
  | args
  | clock (realtime : Bool)
  | pid
  | git (argv : List String)
  | read (path : String)
  | writeFile (path contents : String)
  | writeFd (fd : Fd) (contents : String)

def Cmd.Value : Cmd → Type
  | .args => List String
  | .clock _ | .pid => Nat
  | .git _ | .read _ => Option String
  | .writeFd .. | .writeFile .. => Bool

def Cmd.lower (c : Cmd) : (S : Type) × PosixMachine CoreCaps S c.Value :=
  match c with
  | .args => ⟨_, PosixMachine.ofFree arguments⟩
  | .clock false => ⟨_, PosixMachine.ofFree (A := Nat) do
      let .ok n ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock | return 0
      return n⟩
  | .clock true => ⟨_, PosixMachine.ofFree (A := Nat) do
      let .ok n ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock | return 0
      return n⟩
  | .pid => ⟨_, PosixMachine.ofFree (A := Nat) do
      let .ok info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv | return 0
      return info.pid⟩
  | .git argv => ⟨_, Platform.git argv⟩
  | .read path => ⟨_, readText path⟩
  | .writeFile path contents =>
      ⟨_, (FsLib.writeFileTrunc hIo hFs (bytes path) (bytes contents)).map fun
        | .ok () => true | _ => false⟩
  | .writeFd fd contents => ⟨_, (writeAll hIo {fd, remaining := bytes contents}).map fun
      | (.ok (), _) => true | _ => false⟩

inductive Script (A : Type) where
  | done (value : A)
  | ask (cmd : Cmd) (next : cmd.Value → Script A)

def Script.bind {A B} (p : Script A) (f : A → Script B) : Script B :=
  match p with
  | .done a => f a
  | .ask cmd next => .ask cmd fun v => (next v).bind f

def scriptMonad : Monad Script where
  pure := .done
  bind := Script.bind

def call (cmd : Cmd) : Script cmd.Value := .ask cmd .done

inductive State (A : Type) where
  | ready (p : Script A)
  | running (cmd : Cmd) (s : cmd.lower.1) (next : cmd.Value → Script A)

def machine {A : Type} (p : Script A) : PosixMachine CoreCaps (State A) A where
  init := .ready p
  step
    | .ready (.done a) => pure (.inr a)
    | .ready (.ask cmd k) => pure (.inl (.running cmd cmd.lower.2.init k))
    | .running cmd s k => (cmd.lower.2.step s).bind fun
      | .inl s' => pure (.inl (.running cmd s' k))
      | .inr v => pure (.inl (.ready (k v)))

end Clog.Effects
