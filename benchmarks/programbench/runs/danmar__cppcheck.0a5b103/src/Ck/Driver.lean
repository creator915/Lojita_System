import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import Ck.Base
import Ck.World
namespace Ck.Driver
open Ck.Base Ck.World LojitaCtx.Posix LojitaCtx.Io

def ioCap : .fdIoCap ∈ CoreCaps := .head _
def fsCap : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def envCap : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String :=
  (String.fromUTF8? bs.toByteArray).getD (String.ofList (bs.map fun n => Char.ofNat n.toNat))

abbrev Machine := PosixMachine CoreCaps

def select {S T A : Type} (m : Machine S A ⊕ Machine T A) : Machine (S ⊕ T) A :=
  match m with
  | .inl p => ⟨.inl p.init, fun s => do
      match ← p.step (match s with | .inl t => t | _ => p.init) with
      | .inr a => return .inr a
      | .inl t => return .inl (.inl t)⟩
  | .inr p => ⟨.inr p.init, fun s => do
      match ← p.step (match s with | .inr t => t | _ => p.init) with
      | .inr a => return .inr a
      | .inl t => return .inl (.inr t)⟩

def repeatM {S T A : Type} (x : S) (body : S → Machine T (S ⊕ A)) : Machine (S × T) A :=
  ⟨(x, (body x).init), fun (s, t) => do
    match ← (body s).step t with
    | .inl u => return .inl (s,u)
    | .inr (.inl y) => return .inl (y, (body y).init)
    | .inr (.inr a) => return .inr a⟩

def getArgv : FreeSys CoreCaps (List String) := do
  match ← FreeSys.call (PolyOp.getAttr .args).toSys envCap with
  | .ok args => return args.map str
  | _ => return []

def statPath (path : String) : FreeSys CoreCaps Reply := do
  match ← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b path) true))).toSys fsCap with
  | .ok st =>
    match st.kind with
    | .directory => return .directory
    | .regular => return .regular st.size
    | _ => return .missing
  | _ => return .missing

def replyText : Ret Bytes → Reply
  | .ok bs => .data (str bs)
  | _ => .missing

def getFile (p : String) :=
  (PosixMachine.ofFree (statPath p)).bind fun r =>
    match r with
    | .regular _ =>
      select (.inl ((FsLib.readFileAll ioCap fsCap (b p)).map replyText))
    | _ => select (.inr (PosixMachine.ofFree (pure Reply.missing)))

def answer (q : Query) :=
  match q with
  | .stat p => select (.inl (select (.inl (PosixMachine.ofFree (statPath p)))))
  | .load p => select (.inl (select (.inr (getFile p))))
  | .stdin => select (.inr (select (.inl ((readAll ioCap { fd := 0 }).map fun r => replyText r.1))))
  | .listDir p =>
    select (.inr (select (.inr ((FsLib.readDir ioCap fsCap (b p)).map fun
      | .ok entries => Reply.listing ((entries.map fun (e : DirEntry) => str e.name).mergeSort)
      | _ => .missing))))

def emitFiles (files : Files) :=
  repeatM files fun
    | [] => select (.inl (PosixMachine.ofFree (pure (.inr ()))))
    | (p, s) :: more =>
      select (.inr ((FsLib.writeFileTrunc ioCap fsCap (b p) (b s)).map fun _ => .inl more))

def emit (r : Response) :=
  (emitFiles r.writes).andThen <|
    (writeAll ioCap {fd := 1, remaining := b r.out}).andThen <|
      (writeAll ioCap {fd := 2, remaining := b r.err}).map fun _ => r.code

def execute (program : List String → Run Response) :=
  (PosixMachine.ofFree getArgv).bind fun args =>
    (repeatM ([] : Cache) fun cache =>
      match result (program args) cache with
      | .ok r => select (.inl (PosixMachine.ofFree (pure (.inr r))))
      | .error q => select (.inr ((answer q).map fun r => .inl ((q,r) :: cache)))).bind emit

end Ck.Driver
