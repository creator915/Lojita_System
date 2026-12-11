import Ag.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.FsLib
namespace Ag.Runtime
open Ag.Types LojitaCtx.Posix LojitaCtx.Io

structure Platform where
  args : List String
  prog : String
  cwd : String
  xdg : String
  home : String
  pipeIn : Bool
  dumb : Bool
  ttyOut : Bool
  startNs : Nat

def now : FreeSys CoreCaps Nat := do
  let .ok n ← FreeSys.call (PolyOp.getAttr (.clock false)).toSys hClock | return 0
  return n

def platform : FreeSys CoreCaps Platform := do
  let args ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let prog ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let env ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let st ← FreeSys.call (PolyOp.getAttr (.stat (.fd 0))).toSys hIo
  let tt ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let cwd ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let startNs ← now
  let home := match env with
    | .ok list => str (((list.find? (fun p => p.1 == bs "HOME")).map Prod.snd).getD [])
    | _ => ""
  let xdg := match env with
    | .ok list => str (((list.find? (fun p => p.1 == bs "XDG_CONFIG_HOME")).map Prod.snd).getD [])
    | _ => ""
  return {
    cwd := match cwd with | .ok b => str b | _ => "."
    xdg := if xdg.isEmpty then home ++ "/.config" else xdg
    args := match args with | .ok as => as.map str | _ => []
    prog := match prog with | .ok p => str p | _ => "ag"
    pipeIn := match st with | .ok v => v.kind == .fifo || v.kind == .regular | _ => false
    dumb := match env with | .ok es => es.any (fun kv => kv.1 == bs "TERM" && kv.2 == bs "dumb") | _ => false
    ttyOut := match tt with | .ok true => true | _ => false
    home, startNs }

abbrev Machine := PosixMachine CoreCaps

/-- Retain the continuation's transition function along with its state.
A large data-dependent rendering or compiled pattern is computed once. -/
def seqM {S T A B : Type} (m : Machine S A) (f : A → Machine T B) :
    Machine (S ⊕ ((T → FreeSys CoreCaps (T ⊕ B)) × T)) B where
  init := .inl m.init
  step
    | .inl s => (m.step s).bind fun
      | .inl s' => pure (.inl (.inl s'))
      | .inr a =>
        let n := f a
        pure (.inl (.inr (n.step, n.init)))
    | .inr (step,t) => (step t).bind fun
      | .inl t' => pure (.inl (.inr (step,t')))
      | .inr b => pure (.inr b)

def choice {S T A : Type} : Machine S A ⊕ Machine T A → Machine (S ⊕ T) A
  | .inl m => ⟨.inl m.init, fun
    | .inl s => (m.step s).bind fun
      | .inl s' => pure (.inl (.inl s'))
      | .inr x => pure (.inr x)
    | .inr _ => pure (.inl (.inl m.init))⟩
  | .inr m => ⟨.inr m.init, fun
    | .inr s => (m.step s).bind fun
      | .inl s' => pure (.inl (.inr s'))
      | .inr x => pure (.inr x)
    | .inl _ => pure (.inl (.inr m.init))⟩

def readFD (fd : Fd) : Machine ByteArray (Ret ByteArray) := ⟨ByteArray.empty, fun buf => do
  match ← FreeSys.call (PolyOp.observe (.stream fd 65536 none)).toSys hIo with
  | .ok chunk => if chunk.size == 0 then return .inr (.ok buf)
                 else return .inl (buf.append chunk)
  | .err .EINTR => return .inl buf
  | .err .EAGAIN | .wouldBlock _ =>
    match ← FreeSys.call (PolyOp.await (.poll [{fd, events := 1}] none false)).toSys hIo with
    | .err .EINTR | .ok _ => return .inl buf
    | _ => return .inr (.err .EIO)
  | .err e => return .inr (.err e)⟩

def readPath (p : String) := FsLib.withFd hIo
  (FreeSys.call (PolyOp.acquire (.openFile none (bs p) {cloexec := true} 0)).toSys hFs) readFD

def send (fd : Fd) (payload : ByteArray) : Machine Nat Bool := ⟨0, fun pos => do
  if pos >= payload.size then return .inr true
  let chunk := payload.extract pos (min payload.size (pos + 65536))
  let ans : Ret Nat ← FreeSys.call (PolyOp.mutate (.stream fd chunk none)).toSys hIo
  match ans with
  | .ok n => if n == 0 then return .inr false else return .inl (pos+n)
  | .err .EINTR => return .inl pos
  | .err .EAGAIN | .wouldBlock _ =>
    match ← FreeSys.call (PolyOp.await (.poll [{fd, events := 4}] none false)).toSys hIo with
    | .err .EINTR | .ok _ => return .inl pos
    | _ => return .inr false
  | _ => return .inr false⟩

def ioPair (out : Bytes) (err : String) (v : α) :=
  (send 2 err.toUTF8).andThen ((send 1 out.toByteArray).map (fun _ => v))

def readAllCandidates {S A : Type} (items : List Candidate) (init : A)
    (visit : A → Candidate → Machine S A) :
    Machine ((List Candidate × A) ⊕ (List Candidate × (S → FreeSys CoreCaps (S ⊕ A)) × S)) A where
  init := .inl (items,init)
  step
    | .inl ([],a) => pure (.inr a)
    | .inl (c::cs,a) =>
      let m := visit a c
      pure (.inl (.inr (cs,m.step,m.init)))
    | .inr (cs,f,s) => (f s).bind fun
      | .inl s' => pure (.inl (.inr (cs,f,s')))
      | .inr a => pure (.inl (.inl (cs,a)))

def isBinary (d : ByteArray) : Bool := Id.run do
  if d.size >= 3 && d[0]! == 239 && d[1]! == 187 && d[2]! == 191 then return false
  if d.extract 0 5 == "%PDF-".toUTF8 then return true
  let len := min d.size 512
  let mut bad := 0
  let mut skip := 0
  for i in [:len] do
    if skip > 0 then skip := skip - 1
    else
      let x := d[i]!.toNat
      if x == 0 then return true
      if x < 7 || (x > 14 && x < 32) || x > 127 then
        let cont := fun (j : Nat) => j < len && (d[j]!.toNat &&& 192) == 128
        if x >= 194 && x < 224 && cont (i+1) then skip := 1
        else if x >= 224 && x < 240 && cont (i+1) && cont (i+2) then skip := 2
        else bad := bad + 1
  return bad * 100 / (max 1 len) > 10

def ranges (d : ByteArray) : List (Nat × Nat) := Id.run do
  let mut start := 0
  let mut rev := []
  for i in [:d.size] do
    if d[i]! == 10 then
      rev := (start,i+1) :: rev
      start := i+1
  if start < d.size then rev := (start,d.size) :: rev
  return rev.reverse

structure Counts where
  hits : Nat := 0
  found : Nat := 0
  files : Nat := 0
  bytes : Nat := 0
  success : Bool := false
  hadOutput : Bool := false
  deriving Inhabited

def formatStats (c : Counts) (ns : Nat) : String :=
  let usec := (ns / 1000) % 1000000
  let frac := (toString (1000000 + usec)).drop 1
  toString c.hits ++ " matches\n" ++ toString c.found ++ " files contained matches\n" ++
  toString c.files ++ " files searched\n" ++ toString c.bytes ++ " bytes searched\n" ++
  toString (ns / 1000000000) ++ "." ++ frac.toString ++ " seconds\n"

end Ag.Runtime
