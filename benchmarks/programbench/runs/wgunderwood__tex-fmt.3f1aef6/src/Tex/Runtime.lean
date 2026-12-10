import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
import Tex.Types
namespace Tex.Runtime

open LojitaCtx.Posix LojitaCtx.Io Tex.Types

abbrev Mach := PosixMachine CoreCaps
abbrev Action := FreeSys CoreCaps

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def b (s : String) : Bytes := s.toUTF8.data.toList
def str (xs : Bytes) : String := (String.fromUTF8? xs.toByteArray).getD "�"

/-- Install a continuation just once. This matters when it builds the
    formatted text from a large input, then streams it in several rounds. -/
def next {S T A B : Type} (p : Mach S A) (k : A → Mach T B) :
    Mach (S ⊕ (T × (T → Action (T ⊕ B)))) B where
  init := .inl p.init
  step
    | .inl s => (p.step s).bind fun
      | .inl s' => return .inl (.inl s')
      | .inr a =>
        let q := k a
        return .inl (.inr (q.init, q.step))
    | .inr (t, step) => (step t).bind fun
      | .inl t' => return .inl (.inr (t', step))
      | .inr v => return .inr v

def repeatM {S A B : Type} (a : A) (body : A → Mach S (A ⊕ B)) :
    Mach (S × (S → Action (S ⊕ (A ⊕ B)))) B where
  init := ((body a).init, (body a).step)
  step := fun (s, step) => (step s).bind fun
    | .inl t => return .inl (t, step)
    | .inr (.inr r) => return .inr r
    | .inr (.inl a') => let q := body a'; return .inl (q.init, q.step)

def readFd (fd : Fd) : Mach ByteArray (Ret ByteArray) where
  init := ByteArray.empty
  step := fun acc => do
    let r : Ret ByteArray ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo
    match r with
    | .ok chunk =>
      if chunk.isEmpty then return .inr (.ok acc)
      else return .inl (acc ++ chunk)
    | .err .EINTR => return .inl acc
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)

def readPath (path : String) :=
  FsLib.withFd hIo (FreeSys.call (PolyOp.acquire (.openFile none (b path) {cloexec := true} 0)).toSys hFs) readFd

def writeFd (fd : Fd) (data : ByteArray) : Mach Nat (Ret Unit) where
  init := 0
  step := fun off => do
    if off >= data.size then return .inr (.ok ())
    let chunk := if off == 0 then data else data.extract off data.size
    let r : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo
    match r with
    | .ok n =>
      if n == 0 then return .inr (.err .EIO)
      else return .inl (off + n)
    | .err .EINTR => return .inl off
    | .err e => return .inr (.err e)
    | .wouldBlock w => return .inr (.wouldBlock w)

def writePath (path data : String) :=
  FsLib.withFd hIo (FreeSys.call (PolyOp.acquire (.openFile none (b path)
    {cloexec := true, access := .writeOnly, trunc := true, create := true} 0o666)).toSys hFs)
    (fun fd => writeFd fd data.toUTF8)

def emit (r : Reply) :=
  next (writeFd 1 r.out.toUTF8) fun x =>
    (writeFd 2 r.err.toUTF8).map fun y =>
      match x, y with
      | .ok (), .ok () => r.code
      | _, _ => max 1 r.code

def stat (path : String) :=
  FreeSys.call (Δ := CoreCaps) (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys hFs

def getArgs : Action (List String) := do
  match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
  | .ok args => return args.map str
  | _ => return []

def getPid : Action Nat := do
  match ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv with
  | .ok info => return info.pid
  | _ => return 1

def panicReply (pid : Nat) (where_ explanation : String) : Reply := {
  code := 101
  err := "\nthread 'main' (" ++ toString pid ++ ") panicked at " ++ where_ ++ ":\n" ++ explanation ++
    "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n" }

def diag (o : Opts) (path msg : String) : Reply :=
  { err := logLine o "ERROR" path (msg ++ " "), code := 1 }

end Tex.Runtime
