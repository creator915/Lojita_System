import Dutree.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Io.Buf
namespace Dutree.Runtime
open LojitaCtx.Posix LojitaCtx.Io Dutree.Types

structure Invocation where
  prog : String
  args : List String
  cwd : String
  cols : Nat
  lsColors : String
  pid : Nat

def given {α : Type} (r : Ret α) (fallback : α) : α :=
  match r with
  | .ok x => x
  | _ => fallback

def invocation : FreeSys CoreCaps Invocation := do
  let prog ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let pwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let info ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let width ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  let cols := match width with | .ok w => if w.cols > 0 then w.cols else 80 | _ => 80
  let cs := (given env []).lookup (b "LS_COLORS")
  return { prog := fromB (given prog (b "dutree")), args := (given args []).map fromB,
           cwd := fromB (given pwd (b ".")), lsColors := fromB (cs.getD []), cols, pid := (given info {}).pid }

/-- Cache the continuation machine when changing phases. In particular, writing in
    several pieces must not repeatedly format or traverse the filesystem tree. -/
def nextPhase {S T A B : Type} (p : PosixMachine CoreCaps S A)
    (f : A → PosixMachine CoreCaps T B) :
    PosixMachine CoreCaps (S ⊕ ((T → FreeSys CoreCaps (T ⊕ B)) × T)) B :=
  { init := .inl p.init
    step := fun
      | .inl s => do
        match ← p.step s with
        | .inl n => return .inl (.inl n)
        | .inr a =>
          let next := f a
          return .inl (.inr (next.step, next.init))
      | .inr (step, t) => do
        match ← step t with
        | .inl n => return .inl (.inr (step, n))
        | .inr b' => return .inr b' }

private def writePart (fd : Nat) (s : String) :=
  (writeAll hIo {fd, remaining := b s}).map fun (r, _) =>
    match r with | .ok () => true | _ => false

def emit (msg : Output) :=
  nextPhase (writePart 2 msg.leadingErr) fun lead =>
    nextPhase (writePart 1 msg.out) fun normal =>
      nextPhase (writePart 2 msg.err) fun diagnostic =>
        (writePart 1 msg.trailingOut).map fun tailOk =>
          if lead && normal && diagnostic && tailOk then msg.code
          else if msg.code == 0 then (1 : UInt32) else msg.code

end Dutree.Runtime
