import Srgn.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Srgn.Platform
open Srgn.Types LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def stringOf (b : Bytes) := String.fromUTF8? b.toByteArray

structure Context where
  args : List String
  env : List (String × String)
  stdinReadable : Bool
  stdoutTty : Bool
  stderrTty : Bool

def getContext : FreeSys CoreCaps Context := do
  let ars ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let ev ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let si ← FreeSys.call (PolyOp.getAttr (.stat (.fd 0))).toSys hIo
  let so ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
  let se ← FreeSys.call (PolyOp.getAttr (.isatty 2)).toSys hTty
  let args := match ars with | .ok xs => xs.map fun x => (stringOf x).getD "" | _ => []
  let env := match ev with | .ok xs => xs.map fun (k,v) => ((stringOf k).getD "",(stringOf v).getD "") | _ => []
  let readable := match si with
    | .ok r => match r.kind with | .regular | .fifo | .socket => true | _ => false
    | _ => false
  return ⟨args,env,readable,(match so with | .ok b => b | _ => false),(match se with | .ok b => b | _ => false)⟩

private def pad (width n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (width-s.length) '0') ++ s

def timestamp (ns : Nat) : String :=
  let sec := ns / 1000000000
  let days := sec / 86400 + 719468
  let era := days / 146097
  let doe := days % 146097
  let yoe := (doe - doe/1460 + doe/36524 - doe/146096) / 365
  let doy := doe - (365*yoe + yoe/4 - yoe/100)
  let mp := (5*doy+2)/153
  let d := doy - (153*mp+2)/5 + 1
  let m := if mp < 10 then mp+3 else mp-9
  let y := yoe+era*400+(if m ≤ 2 then 1 else 0)
  pad 4 y ++ "-" ++ pad 2 m ++ "-" ++ pad 2 d ++ "T" ++ pad 2 (sec/3600%24) ++ ":" ++
    pad 2 (sec/60%60) ++ ":" ++ pad 2 (sec%60) ++ "." ++ pad 6 (ns/1000%1000000) ++ "Z"

inductive Job where
  | done (code : UInt32)
  | context (k : Context → Job)
  | readStdin (k : Ret Bytes → Job)
  | readPath (path : String) (k : Ret Bytes → Job)
  | writePath (path : String) (value : String) (k : Ret Unit → Job)
  | emit (fd : Fd) (value : String) (next : Job)
  | logLine (level message : String) (next : Job)
  | paths (cfg : Config) (k : Except String (List String) → Job)

def respond (r : Response) : Job :=
  .emit 1 r.out (.emit 2 r.err (.done r.code))

def failure (msg : String) (code : UInt32 := 1) : Job := .emit 2 msg (.done code)

inductive Cursor (D : Type) where
  | ready (j : Job)
  | reading (m : PosixMachine CoreCaps ReadProgress Job)
  | readingFile (m : PosixMachine CoreCaps (Option (Fd × ReadProgress)) Job)
  | writing (m : PosixMachine CoreCaps WriteProgress Job)
  | writingFile (m : PosixMachine CoreCaps (Option (Fd × WriteProgress)) Job)
  | listing (m : PosixMachine CoreCaps D Job)

private def advance {D S : Type} (pack : PosixMachine CoreCaps S Job → Cursor D)
    (m : PosixMachine CoreCaps S Job) : FreeSys CoreCaps (Cursor D ⊕ UInt32) := do
  match ← m.step m.init with
  | .inl s => return .inl (pack {m with init := s})
  | .inr j => return .inl (.ready j)

def run {D : Type} (discover : Config → PosixMachine CoreCaps D (Except String (List String)))
    (job : Job) : PosixMachine CoreCaps (Cursor D) UInt32 :=
  ⟨.ready job, fun
    | .reading m => advance .reading m
    | .readingFile m => advance .readingFile m
    | .writing m => advance .writing m
    | .writingFile m => advance .writingFile m
    | .listing m => advance .listing m
    | .ready j => do
      match j with
      | .done code => return .inr code
      | .context k => return .inl (.ready (k (← getContext)))
      | .readStdin k => return .inl (.reading ((readAll hIo {fd := 0,chunkSize:=65536}).map fun r => k r.1))
      | .readPath path k => return .inl (.readingFile ((FsLib.readFileAll hIo hFs (bytes path)).map k))
      | .writePath path v k => return .inl (.writingFile ((FsLib.writeFileTrunc hIo hFs (bytes path) (bytes v)).map k))
      | .emit fd v next =>
        if v.isEmpty then return .inl (.ready next)
        return .inl (.writing ((writeAll hIo {fd,remaining:=bytes v}).map fun
          | (.ok (),_) => next
          | _ => .done 1))
      | .logLine level message next =>
        let time ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
        let ts := match time with | .ok n => timestamp n | _ => ""
        return .inl (.ready (.emit 2 ("[" ++ ts ++ " " ++ level ++ " srgn] " ++ message ++ "\n") next))
      | .paths cfg k => return .inl (.listing ((discover cfg).map k))⟩

end Srgn.Platform
