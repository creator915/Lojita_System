import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import Pastel.Args
import Pastel.PickTool
namespace Pastel.Runtime
open LojitaCtx.Posix LojitaCtx.Io Pastel.Args

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def string (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""

structure Context where
  argv : List String := []
  env : List (String × String) := []
  seed : Nat := 42
  inTTY : Bool := false
  outTTY : Bool := false
  errTTY : Bool := false
  deriving Inhabited

def context : FreeSys CoreCaps Context := do
  let ar ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let argv := match ar with | .ok xs => xs.map string | _ => []
  let en ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let env := match en with | .ok xs => xs.map (fun (k,v) => (string k,string v)) | _ => []
  let a ← FreeSys.call (PolyOp.getAttr (.isatty 0)).toSys hTty
  let b ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let c ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty
  let seed ← if argv.any (fun s => s == "random" || s == "distinct" || s.endsWith "=random" || s == "-srandom") then do
    let e ← FreeSys.call (PolyOp.observe (.entropy 8)).toSys hClock
    pure <| match e with | .ok data => data.data.foldl (fun n x => n*256 + x.toNat) 0 | _ => 42
    else pure 42
  pure { argv, env, seed,
         inTTY := match a with | .ok x => x | _ => false
         outTTY := match b with | .ok x => x | _ => false
         errTTY := match c with | .ok x => x | _ => false }

inductive Action (σ : Type) where
  | finish (result : Output)
  | send (result : Output) (next : σ)
  | pick (options : List Pastel.PickTool.Candidate) (next : Option String → σ)
  | readOne (next : Option String → σ)
  | readBody (next : String → σ)
  | again (next : σ)

inductive Stage (σ : Type) where
  | run (s : σ)
  | picker (k : Option String → σ) (state : Pastel.PickTool.Stage)
  | input (k : Option String → σ) (mode : ReadMode) (atRead : ReadProgress)
  | output (later : String) (tail : Sum UInt32 σ) (atWrite : WriteProgress)

def writer (fd : Fd) (s : String) : WriteProgress :=
  .ready {fd, remaining := bytes s}

def sending (r : BufReader) (o : Output) (tail : UInt32 ⊕ σ) :
    FreeSys CoreCaps ((BufReader × Stage σ) ⊕ UInt32) :=
  pure <| .inl (r, .output o.err tail (writer 1 o.out))

def round (step : σ → Action σ) :
    BufReader × Stage σ → FreeSys CoreCaps ((BufReader × Stage σ) ⊕ UInt32)
  | (r, .run s) => match step s with
    | .finish result => sending r result (.inl result.rc)
    | .send result next => sending r result (.inr next)
    | .again next => pure (.inl (r,.run next))
    | .pick opts k => pure (.inl (r,.picker k (.search opts)))
    | .readOne k => pure (.inl (r,.input k .line (.ready r)))
    | .readBody k => pure (.inl (r,.input (fun s => k (s.getD "")) .all (.ready r)))
  | (r, .picker k state) => (Pastel.PickTool.advance state).bind fun
    | .inl s => pure (.inl (r,.picker k s))
    | .inr v => pure (.inl (r,.run (k v)))
  | (r, .input k mode rd) => match readStep hIo mode rd with
    | .ask op cap cont => .step op cap (fun val => pure (.inl (r,.input k mode (cont val))))
    | .done (.ok none,r') => pure (.inl (r',.run (k none)))
    | .done (.ok (some bs),r') => match String.fromUTF8? bs.toByteArray with
      | some v => pure (.inl (r',.run (k (some v))))
      | none => sending r' (fatal "Could not read valid UTF-8 from standard input") (.inl 1)
    | .done _ => sending r (fatal "Could not read color from standard input") (.inl 1)
  | (r, .output err tail w) => match writeStep hIo w with
    | .ask op cap cont => .step op cap (fun val => pure (.inl (r,.output err tail (cont val))))
    | .done (.ok (), _) =>
      if err.isEmpty then pure (match tail with | .inl n => .inr n | .inr s => .inl (r,.run s))
      else pure (.inl (r,.output "" tail (writer 2 err)))
    | .done _ => pure (.inr 1)

def drive (step : σ → Action σ) (start : σ) : PosixMachine CoreCaps (BufReader × Stage σ) UInt32 :=
  ⟨({ fd := 0 },.run start), round step⟩

end Pastel.Runtime
