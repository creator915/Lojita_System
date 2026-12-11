import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Fetch.SystemIO
open LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) := (String.fromUTF8? bs.toByteArray).getD ""

def val {A : Type} (r : Ret A) (fallback : A) : A :=
  match r with
  | .ok a => a
  | _ => fallback

structure Context where
  args : List String
  now : Nat
  env : List (String × String)
  cwd : String
  tty : Bool
  width : Nat

def start : FreeSys CoreCaps Context := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let t ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  let cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let tty ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let size ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  let env := (val e []).map (fun (k,v) => (str k, str v))
  let w := match size with
    | .ok sz => sz.cols
    | _ => ((env.lookup "COLUMNS").bind String.toNat?).getD 100
  return ⟨(val a []).map str, (val t (0 : Nat) : Nat) / 1000000000, env, str (val cwd []), val tty false, w⟩

def stat (path : String) (follow : Bool := true) : FreeSys CoreCaps (Option StatObs) := do
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) follow))).toSys hFs with
  | .ok v => return some v
  | _ => return none

def send (code : UInt32) (s : String) :=
  (writeAll hIo {fd := if code == 0 then 1 else 2, remaining := b s}).map fun _ => code

def close (fd : Fd) : FreeSys CoreCaps Unit := do
  let _ ← FreeSys.call (PolyOp.release (.fd fd)).toSys hIo

-- Read-only plumbing, fixed binary and argv, no shell. Never open an
-- interactive pager; pipe only stdout to our side of the boundary.
def spawnGit (dir : String) (args : List String) : FreeSys CoreCaps (Option (Fd × Fd)) := do
  let .ok (rd,wr) ← FreeSys.call (PolyOp.acquire (.pipe false true)).toSys hIo
    | return none
  let .ok sink ← FreeSys.call
      (PolyOp.acquire (.openFile none (b "/dev/null") {access := .readWrite, cloexec := true} 0)).toSys hFs
    | close rd
      close wr
      return none
  let flags := ["git", "--no-optional-locks", "--no-pager", "-c", "core.fsmonitor=false",
    "-c", "core.hooksPath=/dev/null", "-C", dir]
  let child ← FreeSys.call (PolyOp.acquire (.spawnChild {
    program := b "/usr/bin/git", argv := (flags ++ args).map b,
    fdMap := [(sink,0), (wr,1), (sink,2)], newProcessGroup := true })).toSys hProc
  close sink
  close wr
  match child with
  | .ok pid => return some (pid,rd)
  | _ =>
    close rd
    return none

def git (dir : String) (args : List String) :=
  (PosixMachine.ofFree (spawnGit dir args)).bind fun handles =>
    PosixMachine.doneOr <| match handles with
    | none => .inl ""
    | some (pid,rd) =>
      .inr <| (readAll hIo {fd := rd, chunkSize := 65536}).bind fun (data,_) =>
        PosixMachine.ofFree (A := String) do
          close rd
          let reap ← FreeSys.call (PolyOp.observe (.childReap pid false)).toSys hProc
          close pid
          match reap with
          | .ok (some {status := .exited 0, ..}) => return str (val data [])
          | _ => return ""

-- Sequential traversal stores only one active submachine. The next file
-- or Git command is not opened until its predecessor releases all handles.
structure Batch (A B S : Type) where
  todo : List A
  acc : List B
  active : Option (PosixMachine CoreCaps S B × S)

def collect {A B S : Type} (xs : List A) (f : A → PosixMachine CoreCaps S B) :
    PosixMachine CoreCaps (Batch A B S) (List B) where
  init := ⟨xs, [], none⟩
  step := fun t =>
    match t.active with
    | none =>
      match t.todo with
      | [] => .pure (.inr t.acc.reverse)
      | x::rest =>
        let m := f x
        .pure (.inl ⟨rest, t.acc, some (m,m.init)⟩)
    | some (m,s) =>
      (m.step s).bind fun
      | .inl next => .pure (.inl {t with active := some (m,next)})
      | .inr y => .pure (.inl ⟨t.todo,y::t.acc,none⟩)

def source (root name : String) :=
  let path := root ++ "/" ++ name
  (PosixMachine.ofFree (stat path false)).bind fun st =>
    PosixMachine.doneOr <| match st with
    | some {kind := .regular, ..} => .inr <|
      (FsLib.readFileAll hIo hFs (b path)).map fun data => (name, str (val data []))
    | _ => .inl (name, "")

-- Cache the continuation machine, so construction work such as parsing
-- history or discovering a large file list only happens once.
def advance {A B S T : Type} (m : PosixMachine CoreCaps S A)
    (f : A → PosixMachine CoreCaps T B) :
    PosixMachine CoreCaps (S ⊕ (PosixMachine CoreCaps T B × T)) B where
  init := .inl m.init
  step := fun
    | .inl s => (m.step s).bind fun
      | .inl s' => .pure (.inl (.inl s'))
      | .inr x =>
        let out := f x
        .pure (.inl (.inr (out, out.init)))
    | .inr (out,t) => (out.step t).bind fun
      | .inl t' => .pure (.inl (.inr (out,t')))
      | .inr y => .pure (.inr y)

end Fetch.SystemIO
