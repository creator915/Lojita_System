import Q.Core
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Q.Host
open Q.Core LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def b (s : String) : Bytes := s.toUTF8.data.toList
def decode (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

def initial : FreeSys CoreCaps (List String × VM) := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let d ← FreeSys.call (PolyOp.getAttr .cwd).toSys hFs
  let t ← FreeSys.call (PolyOp.getAttr (.clock true)).toSys hClock
  let args := match a with | .ok xs => xs.map decode | _ => []
  let env := match e with | .ok xs => xs.map fun (k,v) => (decode k,decode v) | _ => []
  let cwd := match d with | .ok s => decode s | _ => "/work"
  let now := match t with | .ok n => Nat.div n 1000000 | _ => 0
  return (args,{env,cwd,now})

def reply {α : Type} (f : α → Reply) : Ret α → Reply
  | .ok a => f a
  | .err e => {errno := e.code}
  | _ => {errno := 11}

def status := reply fun (_ : Unit) => {}
def info (st : StatObs) : Reply :=
  let kind := match st.kind with
    | .regular => 32768 | .directory => 16384 | .symlink => 40960 | .fifo => 4096
    | .tty => 8192 | .block => 24576 | .socket => 49152
  {stat := [("dev",natV st.dev),("ino",natV st.ino),("mode",natV (kind ||| st.mode)),
     ("nlink",natV st.nlink),("uid",natV st.uid),("gid",natV st.gid),
     ("rdev",natV st.rdev),("size",natV st.size),("blocks",natV st.blocks),
     ("atime",natV (st.atimeNs/1000000)),("mtime",natV (st.mtimeNs/1000000)),
     ("ctime",natV (st.ctimeNs/1000000))]}

def simple (a : Action) : FreeSys CoreCaps Reply := do
  match a with
  | .prompt out =>
    let attrs ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty
    if let .ok tm := attrs then
      let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now {tm with icanon := false, echo := false, vmin := 1})).toSys hTty
    let _ ← FreeSys.call (PolyOp.mutate (.stream 1 out.toUTF8 none)).toSys hIo
    let bs ← FreeSys.call (PolyOp.observe (.stream 0 4096 none)).toSys hIo
    if let .ok tm := attrs then
      let _ ← FreeSys.call (PolyOp.setAttr (.ttyAttr 0 .now tm)).toSys hTty
    return reply (fun (data : ByteArray) => {bytes := data.data.toList}) bs
  | .link target p =>
    return status (← FreeSys.call (PolyOp.mutate (.graph (.symlink (b target) none (b p)))).toSys hFs)
  | .readlink p =>
    return reply (fun data => {bytes := data}) (← FreeSys.call (PolyOp.getAttr (.readlink none (b p))).toSys hFs)
  | .times p atime mtime =>
    return status (← FreeSys.call (.utimensat none (some (b p)) (.ns (atime*1000000)) (.ns (mtime*1000000)) true) hFs)
  | .tty fd =>
    return reply (fun (flag : Bool) => {errno := if flag then 0 else 1}) (← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty)
  | .stat p follow =>
    return reply info (← FreeSys.call (PolyOp.getAttr (.stat (.atPath none (b p) follow))).toSys hFs)
  | .remove p dir =>
    return status (← FreeSys.call (PolyOp.mutate (.graph (.unlink none (b p) dir))).toSys hFs)
  | .mkdir p mode =>
    return status (← FreeSys.call (PolyOp.mutate (.graph (.mkdir none (b p) mode))).toSys hFs)
  | .rename p q =>
    return status (← FreeSys.call (PolyOp.mutate (.graph (.rename none (b p) none (b q) false false))).toSys hFs)
  | _ => return {errno := 22}

abbrev HState := (Option (Fd × ReadProgress)) ⊕ (Option (Fd × WriteProgress)) ⊕
  (Option (Fd × List DirEntry)) ⊕ ReadProgress ⊕ Unit

def choose {A B : Type} :
    PosixMachine CoreCaps A Reply ⊕ PosixMachine CoreCaps B Reply → PosixMachine CoreCaps (A ⊕ B) Reply
  | .inl m => ⟨.inl m.init,fun
    | .inl s => do return (← m.step s).map Sum.inl id
    | _ => pure (.inr {})⟩
  | .inr m => ⟨.inr m.init,fun
    | .inr s => do return (← m.step s).map Sum.inr id
    | _ => pure (.inr {})⟩

def respond : Action → PosixMachine CoreCaps HState Reply
  | .read p => choose <| .inl <| (FsLib.readFileAll hIo hFs (b p)).map (reply fun bs => {bytes := bs})
  | .write p bs => choose <| .inr <| choose <| .inl <| (FsLib.writeFileTrunc hIo hFs (b p) bs).map status
  | .listDir p => choose <| .inr <| choose <| .inr <| choose <| .inl <|
      (FsLib.readDir hIo hFs (b p)).map (reply fun es => {names := es.map fun e => decode e.name})
  | .input => choose <| .inr <| choose <| .inr <| choose <| .inr <| choose <| .inl <|
      (readAll hIo {fd := 0}).map (reply (fun bs => {bytes := bs}) ∘ Prod.fst)
  | a => choose <| .inr <| choose <| .inr <| choose <| .inr <| choose <| .inr <| PosixMachine.ofFree (simple a)

-- Each round consumes a transcript deterministically. Only a new effect may reach the host.
abbrev LoopState := List Reply × Option (Action × HState)
def drive (run : List Reply → Action ⊕ Output) : PosixMachine CoreCaps LoopState Output :=
  ⟨([],none),fun (rs,waiting) => do
    match waiting with
    | none =>
      match run rs with
      | .inl op => return .inl (rs,some (op,(respond op).init))
      | .inr out => return .inr out
    | some (op,s) =>
      match ← (respond op).step s with
      | .inl t => return .inl (rs,some (op,t))
      | .inr r => return .inl (rs ++ [r],none)⟩

def entry (run : List String → VM → Action ⊕ Output) :=
  (PosixMachine.ofFree initial).bind fun (args,vm) =>
  (drive fun rs => run args {vm with responses := rs}).bind fun out =>
  (writeAll hIo {fd := 1, remaining := b out.out}).bind fun _ =>
  (writeAll hIo {fd := 2, remaining := b out.err}).map fun _ => UInt32.ofNat out.code

end Q.Host
