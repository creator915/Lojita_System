import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Tty
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.Buf
import Eva.Types
import Eva.Cli
import Eva.Console
namespace Eva.Shell
open LojitaCtx.Posix LojitaCtx.Io Eva.Types

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

private def sessionSeed : FreeSys CoreCaps UInt64 := do
  let .ok bs ← FreeSys.call (PolyOp.observe (.entropy 8)).toSys hClock | return 1
  return bs.data.foldl (fun (v : UInt64) b => (v <<< 8) ||| b.toUInt64) 0

abbrev Calculator := Settings → Previous → String → Except String Reply

inductive Launch where
  | output (fd : Fd) (code : Option UInt32) (body : String)
  | pipe (cfg : Settings)
  | terminal (cfg : Settings) (attrs : Termios)

def plan (evaluate : Calculator) : FreeSys CoreCaps Launch := do
  let .ok raw ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv
    | return .output 2 (some 1) "error reading arguments\n"
  let some args := raw.mapM (fun bs => String.fromUTF8? bs.toByteArray)
    | return .output 2 (some 2) "error: invalid UTF-8 in arguments\n"
  match Cli.parse args with
  | .print code body => return .output (if code == 0 then 1 else 2) (some code) body
  | .run cfg (some expr) =>
    match evaluate cfg (some 0.0) expr with
    | .ok (some (_, s)) => return .output 1 (some 0) (s ++ "\n")
    | .ok none => return .output 1 none ""
    | .error e => return .output 2 (some 1) (e ++ "\n")
  | .run cfg none =>
    let .ok true ← FreeSys.call (PolyOp.getAttr (.isatty 1)).toSys hTty
      | return .pipe cfg
    let .ok attrs ← FreeSys.call (PolyOp.getAttr (.ttyAttr 0)).toSys hTty
      | return .pipe cfg
    return .terminal cfg attrs

def lineResult (evaluate : Calculator) (cfg : Settings) (prev : Previous) (line : String) : LineReply :=
  match evaluate cfg prev line with
  | .ok next => next.map (fun (x,s) => (some x,s))
  | .error e => some (prev,e)

theorem error_preserves_answer (evaluate : Calculator) (cfg : Settings) (prev : Previous)
    (s msg : String) (h : evaluate cfg prev s = .error msg) :
    lineResult evaluate cfg prev s = some (prev,msg) := by
  simp only [lineResult,h]

inductive PipeState where
  | pending
  | reading (prev : Previous) (rp : ReadProgress)
  | writing (prev : Previous) (reader : BufReader) (wp : WriteProgress)

def writer (s : String) : WriteProgress := .ready {fd := 1, remaining := bytes s}

def pipeLoop (evaluate : Previous → String → LineReply) : PosixMachine CoreCaps PipeState UInt32 :=
  { init := .writing none {fd := 0} (writer "No previous history.\n")
    step := fun
      | .pending => Console.pending .pending
      | .reading prev rp => match readStep hIo .line rp with
        | .ask op h k => .step op h (fun ret => .pure (.inl (.reading prev (k ret))))
        | .done (.ok (some bs), r) =>
          match String.fromUTF8? bs.toByteArray with
          | some line =>
            match evaluate prev line with
            | some (v,s) => .pure (.inl (.writing v r (writer (s ++ "\n"))))
            | none => .pure (.inl .pending)
          | none => .pure (.inr 1)
        | .done (.ok none, _) => .pure (.inr 0)
        | .done (.err .EAGAIN,r) | .done (.wouldBlock _,r) =>
          Console.waitReady (.reading prev (.ready r)) r.fd 1 1
        | .done _ => .pure (.inr 1)
      | .writing prev r wp => match writeStep hIo wp with
        | .ask op h k => .step op h (fun ret => .pure (.inl (.writing prev r (k ret))))
        | .done (.ok (), _) => .pure (.inl (.reading prev (.ready r)))
        | .done (.err .EAGAIN,w) | .done (.wouldBlock _,w) =>
          Console.waitReady (.writing prev r (.ready w)) w.fd 4 1
        | .done _ => .pure (.inr 1) }

def selectM {S T : Type}
    (p : PosixMachine CoreCaps S UInt32 ⊕ PosixMachine CoreCaps T UInt32) :
    PosixMachine CoreCaps (S ⊕ T) UInt32 :=
  match p with
  | .inl m =>
    ⟨.inl m.init, fun
      | .inl s => (Sum.map Sum.inl id) <$> m.step s
      | .inr _ => .pure (.inl (.inl m.init))⟩
  | .inr m =>
    ⟨.inr m.init, fun
      | .inr t => (Sum.map Sum.inr id) <$> m.step t
      | .inl _ => .pure (.inl (.inr m.init))⟩

private def send (fd : Fd) (body : String) : PosixMachine CoreCaps WriteProgress Bool :=
  ⟨.ready {fd, remaining := bytes body}, fun wp =>
    match writeStep hIo wp with
    | .ask op h k => .step op h (fun ret => pure (.inl (k ret)))
    | .done (.ok (),_) => pure (.inr true)
    | .done (.err .EAGAIN,w) | .done (.wouldBlock _,w) => Console.waitReady (.ready w) fd 4 false
    | .done _ => pure (.inr false)⟩

def appWith {S : Type} (evaluate : UInt64 → Calculator)
    (tty : (Previous → String → LineReply) → Termios → PosixMachine CoreCaps S UInt32) :=
  (PosixMachine.ofFree do
    let seed ← sessionSeed
    let start ← plan (evaluate seed)
    return (seed,start)).bind fun (seed,start) =>
    selectM <| match start with
      | .output fd code body =>
        .inl ((send fd body).bind fun ok => Console.complete (if ok then code else some 1))
      | .pipe cfg => .inr (selectM (.inl (pipeLoop (lineResult (evaluate seed) cfg))))
      | .terminal cfg saved => .inr (selectM (.inr (tty (lineResult (evaluate seed) cfg) saved)))

end Eva.Shell
