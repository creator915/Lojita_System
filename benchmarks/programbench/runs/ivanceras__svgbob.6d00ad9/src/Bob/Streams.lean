import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Posix.ExtTypes
import LojitaCtx.Io.Buf
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.FsLib
namespace Bob.Streams
open LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

abbrev Machine (S A : Type) := PosixMachine CoreCaps S A

def pick {S T A : Type} : Machine S A ⊕ Machine T A → Machine (S ⊕ T) A
  | .inl m => ⟨.inl m.init, fun
    | .inl s => Functor.map (Sum.map Sum.inl id) (m.step s)
    | .inr _ => pure (.inl (.inl m.init))⟩
  | .inr m => ⟨.inr m.init, fun
    | .inr t => Functor.map (Sum.map Sum.inr id) (m.step t)
    | .inl _ => pure (.inl (.inr m.init))⟩

-- Advance the continuation just once per completed source. Unlike a bind
-- that reconstructs f a at every round, this releases the input and retains
-- only the live output machine. SVG construction can then precede many short
-- writes without repeating layout.
def chain {S T A B : Type} (p : Machine S A) (f : A → Machine T B) :
    Machine (S ⊕ (T × (T → FreeSys CoreCaps (T ⊕ B)))) B :=
  ⟨.inl p.init, fun
    | .inl s => (p.step s).bind fun
      | .inl n => pure (.inl (.inl n))
      | .inr a =>
        let m := f a
        pure (.inl (.inr (m.init,m.step)))
    | .inr (t,next) => (next t).bind fun
      | .inl u => pure (.inl (.inr (u,next)))
      | .inr b => pure (.inr b)⟩

def pureM {A : Type} (v : A) : Machine Unit A := PosixMachine.ofFree (pure v)
def stdout (fd : Nat) (s : String) := writeAll hIo {fd := fd,remaining := bytes s}

structure Report where
  code : UInt32
  out : String := ""
  err : String := ""
  deriving Inhabited, Repr

def terminal (r : Report) :=
  let reports : FreeSys CoreCaps String := do
    if r.code == 101 && r.err.startsWith "\nthread 'main' (" then
      if let .ok sys ← FreeSys.call (PolyOp.getAttr .sysInfo).toSys hEnv then
        return r.err.replace "thread 'main' (7)" ("thread 'main' (" ++ toString sys.pid ++ ")")
    return r.err
  (PosixMachine.ofFree reports).bind fun err =>
    ((stdout 1 r.out).andThen (stdout 2 err)).map (fun _ => r.code)

def message (e : Errno) : String :=
  (match e with
  | .ENOENT => "No such file or directory" | .EISDIR => "Is a directory"
  | .ENOTDIR => "Not a directory" | .EEXIST => "File exists"
  | .EACCES => "Permission denied" | .ELOOP => "Too many levels of symbolic links"
  | .EROFS => "Read-only file system" | .ENAMETOOLONG => "File name too long"
  | .ENOSPC => "No space left on device" | .EPERM => "Operation not permitted"
  | .EPIPE => "Broken pipe" | .EBADF => "Bad file descriptor"
  | _ => "Input/output error") ++ " (os error " ++ toString e.code ++ ")"

def panic (pos why : String) : Report := {code := 101, err :=
  "\nthread 'main' (7) panicked at crates/svgbob_cli/src/main.rs:" ++ pos ++ ":\n" ++
  "called `Result::unwrap()` on an `Err` value: " ++ why ++
  "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"}

def readResult (r : Ret Bytes) (path : Option String) (batch : Bool) : Except Report String :=
  let loc := if batch then "246:32" else if path.isSome then "88:44" else "105:46"
  match r with
  | .ok bs =>
    match String.fromUTF8? bs.toByteArray with
    | some s => .ok s
    | none => .error (panic loc "Error { kind: InvalidData, message: \"stream did not contain valid UTF-8\" }")
  | .err .EISDIR => .error (panic loc "Os { code: 21, kind: IsADirectory, message: \"Is a directory\" }")
  | .err e =>
    if batch then .error {code := 1, out := message e ++ "\n"}
    else .error {code := 1, err := "Failed to open input file " ++ path.getD "" ++ ": " ++ message e ++ "\n"}
  | .wouldBlock _ => .error {code := 1}

def readInput (path : Option String) (literal : Option String) (batch : Bool) :=
  pick (match literal with
  | some s => .inl (pureM (.ok s : Except Report String))
  | none => .inr (pick (match path with
    | none => .inl ((readAll hIo {fd := 0}).map fun r => readResult r.1 path batch)
    | some p => .inr ((FsLib.readFileAll hIo hFs (bytes p)).map fun r => readResult r path batch))))

def save (path : Option String) (s : String) (batch : Bool) :=
  pick (match path with
  | none => .inl ((stdout 1 (s ++ "\n")).map fun _ => (0 : UInt32))
  | some p => .inr <| (FsLib.writeFileTrunc hIo hFs (bytes p) (bytes s)).bind fun result =>
    let report : Report := match result with
      | .ok _ => {code := 0}
      | .err e => if batch then {code := 1, out := message e ++ "\n"}
                  else {code := 2, err := "Failed to write to output file " ++ p ++ ": " ++ message e ++ "\n"}
      | .wouldBlock _ => {code := 2}
    terminal report)

def convert (draw : String → Except Report String) (path lit outPath : Option String) (batch := false) :=
  chain (readInput path lit batch) fun r => pick (match r.bind draw with
    | .error e => .inl (terminal e)
    | .ok svg => .inr (save outPath svg batch))

def args : FreeSys CoreCaps (List String) := do
  match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
  | .ok xs => return xs.map str
  | _ => return []

end Bob.Streams
