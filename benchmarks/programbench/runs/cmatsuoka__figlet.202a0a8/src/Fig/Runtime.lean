import Fig.Types
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Fig.Runtime
open Fig.Types LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def asString (bs : Bytes) : String :=
  argView bs

structure Invocation where
  prog : String
  args : List String
  envDir : Option String
  columns : Option Nat
  strictOptions : Bool

def invocation : FreeSys CoreCaps Invocation := do
  let pn ← FreeSys.call (PolyOp.getAttr .argv0).toSys hEnv
  let ar ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let ev ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let sz ← FreeSys.call (PolyOp.getAttr (.ttyWinsize 1)).toSys hTty
  let program := match pn with | .ok bs => asString bs | _ => "figlet"
  let args := match ar with | .ok argv => argv.map asString | _ => []
  let envDir := match ev with
    | .ok env => (env.find? fun kv => asString kv.1 == "FIGLET_FONTDIR").map fun kv => asString kv.2
    | _ => none
  let columns := match sz with | .ok wh => if wh.cols > 0 then some wh.cols else none | _ => none
  let strict := match ev with
    | .ok env => env.any fun kv => kv.1 == bytes "POSIXLY_CORRECT"
    | _ => false
  return ⟨program, args, envDir, columns, strict⟩

inductive Kind where
  | font | control
  deriving BEq

structure Resource where
  kind : Kind
  name : String

def Resource.stem (r : Resource) : String :=
  match r.kind with
  | .font => fontStem r.name
  | .control => stripExt r.name ".flc"

def Resource.candidates (r : Resource) (dir : String) : List String :=
  let n := r.stem
  let bases := if n.contains '/' || dir.isEmpty then [n] else [dir ++ "/" ++ n, n]
  let exts := if r.kind == .font then [".flf", ".tlf"] else [".flc"]
  bases.flatMap fun base => exts.map (base ++ ·)

def Resource.missing (r : Resource) : String :=
  "Unable to open " ++ (if r.kind == .font then "font" else "control") ++ " file"

def Diagnostic := Resource × String

inductive LoadState (α : Type) where
  | next (acc : α) (todo : List Resource)
  | reading (acc : α) (r : Resource) (todo : List Resource) (paths : List String) (fs : Option (Fd × ReadProgress))

def loadFiles {α : Type} (dir : String) (rs : List Resource) (initial : α)
    (use : α → Resource → String → Bytes → Except String α) :
    PosixMachine CoreCaps (LoadState α) (Except Diagnostic α) :=
  ⟨.next initial rs, fun
    | .next acc [] => pure (.inr (.ok acc))
    | .next acc (r :: rest) => pure (.inl (.reading acc r rest (r.candidates dir) none))
    | .reading _ r _ [] _ => pure (.inr (.error (r,r.missing)))
    | .reading acc r rest (p :: paths) s => do
      match ← (FsLib.readFileAll hIo hFs (argBytes p)).step s with
      | .inl t => return .inl (.reading acc r rest (p :: paths) t)
      | .inr (.ok bs) => match use acc r p bs with
        | .ok fresh => return .inl (.next fresh rest)
        | .error e => return .inr (.error (r,e))
      | .inr _ => return .inl (.reading acc r rest paths none)⟩

def resources (cfg : Config) : List Resource :=
  cfg.controls.map (fun n => ⟨.control,n⟩) ++ [⟨.font,cfg.font⟩]

def diagnostic (prog : String) (err : Diagnostic) : String :=
  ((prog.splitOn "/").getLast?.getD prog) ++ ": " ++ err.1.stem ++ ": " ++ err.2 ++ "\n"

def send (fd : Fd) (bs : Bytes) := writeAll hIo { fd, remaining := bs }

def finish (code : UInt32) (out err : Bytes) :=
  (send 1 out).andThen ((send 2 err).map fun _ => code)

end Fig.Runtime
