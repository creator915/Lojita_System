import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Melody.Console

open LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def encode (s : String) : Bytes := s.toUTF8.data.toList
def decode (bs : Bytes) : Option String := String.fromUTF8? bs.toByteArray

structure Setup where
  args : List String
  stdinTty : Bool
  stdoutTty : Bool
  stderrTty : Bool
  color : Bool
  clapOut : Bool
  clapErr : Bool

private def terminal (fd : Fd) : FreeSys CoreCaps Bool := do
  match ← FreeSys.call (PolyOp.getAttr (.isatty fd)).toSys hTty with
  | .ok b => return b
  | _ => return false

def setup : FreeSys CoreCaps Setup := do
  let a ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
  let e ← FreeSys.call (PolyOp.getAttr .environ).toSys hEnv
  let input ← terminal 0
  let output ← terminal 1
  let err ← terminal 2
  let args := match a with | .ok xs => xs.map (fun x => (decode x).getD "") | _ => []
  let env := match e with | .ok xs => xs | _ => []
  let get (s : String) := (env.lookup (encode s)).bind decode
  let force := get "CLICOLOR_FORCE"
  let noColor := get "NO_COLOR"
  let color := (force.isSome && force != some "0") ||
    (noColor.isNone && get "CLICOLOR" != some "0" && output)
  let clap (tty : Bool) := (noColor.getD "").isEmpty &&
    (!(force.getD "").isEmpty || (tty && get "TERM" != some "dumb" && get "CLICOLOR" != some "0"))
  return ⟨args, input, output, err, color, clap output, clap err⟩

/-- A dialogue over text streams and whole-file reads/writes. All path reads
    return none on I/O *or* UTF-8 failure; the caller chooses the exit status. -/
inductive Action where
  | finish (code : UInt32)
  | emit (fd : Fd) (s : String) (next : Action)
  | load (path : Option String) (next : Option String → Action)
  | save (path s : String) (next : Bool → Action)
  | interactive (reader : BufReader) (evalLine : String → (Fd × String))

def reply (code : UInt32) (out err : String) : Action :=
  let stop := Action.finish code
  let tail := if err.isEmpty then stop else .emit 2 err stop
  if out.isEmpty then tail else .emit 1 out tail

inductive State where
  | run (action : Action)
  | emit (fd : Fd) (writer : WriteProgress) (next : Action)
  | loadStdin (reader : ReadProgress) (next : Option String → Action)
  | loadFile (path : Bytes) (reader : Option (Fd × ReadProgress)) (next : Option String → Action)
  | saveFile (path : Bytes) (writer : Option (Fd × WriteProgress)) (next : Bool → Action)
  | line (progress : ReadProgress) (evalLine : String → (Fd × String))

private def stepSub {S A : Type} (job : PosixMachine CoreCaps S A) (s : S)
    (more : S → State) (done : A → Action) : FreeSys CoreCaps (Sum State UInt32) := do
  match ← job.step s with
  | .inl t => return .inl (more t)
  | .inr a => return .inl (.run (done a))

private def readResult : Ret Bytes → Option String
  | .ok bs => decode bs
  | _ => none

def step : State → FreeSys CoreCaps (Sum State UInt32)
  | .run (.finish c) => pure (.inr c)
  | .run (.emit fd s next) => pure (.inl (.emit fd (.ready {fd, remaining := encode s}) next))
  | .run (.load none next) => pure (.inl (.loadStdin (.ready {fd := 0}) next))
  | .run (.load (some p) next) => pure (.inl (.loadFile (encode p) none next))
  | .run (.save p s next) => do
    let path := encode p
    let data := encode s
    -- Keep the writer returned at acquisition, including its unconsumed contents.
    match ← (FsLib.writeFileTrunc hIo hFs path data).step none with
    | .inl t => return .inl (.saveFile path t next)
    | .inr _ => return .inl (.run (next false))
  | .run (.interactive r evalLine) => pure (.inl (.line (.ready r) evalLine))
  | .emit fd w next =>
    stepSub (writeAll hIo {fd, remaining := []}) w (fun t => .emit fd t next)
      (fun | (.ok (), _) => next | _ => .finish 74)
  | .loadStdin r next =>
    stepSub (readAll hIo {fd := 0}) r (fun t => .loadStdin t next)
      (fun (result, _) => next (readResult result))
  | .loadFile path r next =>
    stepSub (FsLib.readFileAll hIo hFs path) r (fun t => .loadFile path t next)
      (fun result => next (readResult result))
  | .saveFile path w next =>
    stepSub (FsLib.writeFileTrunc hIo hFs path []) w (fun t => .saveFile path t next)
      (fun | .ok () => next true | _ => next false)
  | .line progress evalLine =>
    stepSub (readLine hIo {fd := 0}) progress (fun t => .line t evalLine)
      (fun
        | (.ok (some bytes), r) =>
          match decode bytes with
          | none => .finish 65
          | some line =>
            let (fd, result) := evalLine line
            .emit fd result (.emit 1 "> " (.interactive r evalLine))
        | (.ok none, _) => .finish 0
        | _ => .finish 74)

def run (build : Setup → Action) :=
  (PosixMachine.ofFree setup).bind fun ctx =>
    (⟨State.run (build ctx), step⟩ : PosixMachine CoreCaps State UInt32)

end Melody.Console
