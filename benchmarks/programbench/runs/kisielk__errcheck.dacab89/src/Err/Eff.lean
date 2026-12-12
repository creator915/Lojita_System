import LojitaCtx.Posix.Types
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Err.Types
namespace Err.Eff
open LojitaCtx.Posix LojitaCtx.Io Err.Types

def hIo   : .fdIoCap   ∈ CoreCaps := .head _
def hFs   : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hNet  : .netCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hEnv  : .envCap    ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap   ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

abbrev Machine := PosixMachine CoreCaps

-- Retain the continuation machine across steps, including its precomputed input.
def seqM {S T A B : Type} (m : Machine S A) (f : A → Machine T B) :
    Machine (S ⊕ Machine T B) B :=
  ⟨.inl m.init, fun
    | .inl s => (m.step s).bind fun
      | .inl t => .pure (.inl (.inl t))
      | .inr a => .pure (.inl (.inr (f a)))
    | .inr n => (n.step n.init).bind fun
      | .inl t => .pure (.inl (.inr {n with init := t}))
      | .inr a => .pure (.inr a)⟩

def branch {S A : Type} (v : A ⊕ Machine S A) : Machine (A ⊕ Machine S A) A :=
  ⟨v, fun
    | .inl a => .pure (.inr a)
    | .inr m => (m.step m.init).bind fun
      | .inl s => .pure (.inl (.inr {m with init := s}))
      | .inr a => .pure (.inr a)⟩

def foldMch {S A B : Type} (xs : List A) (init : B) (f : B → A → Machine S B) :
    Machine (List A × (B ⊕ Machine S B)) B :=
  ⟨(xs,.inl init), fun
    | ([],.inl acc) => .pure (.inr acc)
    | (a :: rest,.inl acc) => .pure (.inl (rest,.inr (f acc a)))
    | (rest,.inr m) => (m.step m.init).bind fun
      | .inl s => .pure (.inl (rest,.inr {m with init := s}))
      | .inr x => .pure (.inl (rest,.inl x))⟩

def setup : FreeSys CoreCaps (List String × String) := do
  let ar ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let wd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let args := match ar with | .ok a => a.map str | _ => []
  let cwd := match wd with | .ok d => str d | _ => "."
  return (args,cwd)

def closeFd (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo
  return ()

def spawn (program : String) (args : List String) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  let .ok (p, c) ← FreeSys.call (PolyOp.acquire (.socketPair false false true)).toSys hNet
    | return none
  let .ok nullFd ← FreeSys.call
      (PolyOp.acquire (.openFile none (b "/dev/null") { access := .readOnly, cloexec := true } 0)).toSys hFs
    | closeFd p
      closeFd c
      return none
  let spec : SpawnSpec := {
    program := b program
    argv := (program :: args).map b
    fdMap := [(nullFd, 0), (c, 1), (c, 2)]
    newProcessGroup := true
  }
  let res ← FreeSys.call (PolyOp.acquire (.spawnChild spec)).toSys hProc
  closeFd nullFd
  closeFd c
  match res with
  | .ok fd => return some (fd,p)
  | _ =>
    closeFd p
    return none

def capture (prog : String) (args : List String) :=
  seqM (PosixMachine.ofFree (spawn prog args)) fun opt =>
    branch <| match opt with
    | none => .inl (127, "cannot execute " ++ prog ++ "\n")
    | some (cfd,p) => .inr <|
      seqM (readAll hIo {fd := p, chunkSize := 65536}) fun (r,_) =>
        PosixMachine.ofFree do
          closeFd p
          let reap ← FreeSys.call (PolyOp.observe (.childReap cfd false)).toSys hProc
          closeFd cfd
          let rc := match reap with
            | .ok (some {status := .exited code, ..}) => code
            | _ => 1
          return (rc, match r with | .ok bytes => str bytes | _ => "")

def go (args : List String) := capture "/usr/local/go/bin/go" args

def readSource (path : String) :=
  (FsLib.readFileAll hIo hFs (b path)).map fun
    | .ok bytes => str bytes
    | _ => ""

def emit (o : Output) :=
  (writeAll hIo { fd := 1, remaining := b o.out }).andThen
    ((writeAll hIo { fd := 2, remaining := b o.err }).map fun _ => o.code)

end Err.Eff
