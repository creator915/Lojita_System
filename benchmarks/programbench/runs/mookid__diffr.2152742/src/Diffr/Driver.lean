import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Syscall
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.BufferState
import Diffr.Types
import Diffr.Cli
import Diffr.Colors
import Diffr.Refine
import Diffr.Filter
import Diffr.Metrics
namespace Diffr.Driver
open LojitaCtx.Posix LojitaCtx.Io Diffr.Types

private def hIo : .fdIoCap ∈ CoreCaps := .head _
private def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

private def parseArgs (argv : List Bytes) : CliResult :=
  let args := argv.map fun bs => (String.fromUTF8? bs.toByteArray).getD "�"
  Cli.parse (fun spec => (Diffr.Colors.parse [spec]).map fun _ => ()) args

structure Stream where
  cfg : Filter.Config
  tailRev : Bytes := []
  block : Option Filter.Block := none
  times : Metrics.Times := {}
  started : Nat := 0

inductive Next where
  | report (times : Metrics.Times) (start : Nat)
  | read (st : Stream)
  | finish (code : UInt32) (err : Bytes)

inductive State where
  | report (times : Metrics.Times) (start : Nat)
  | start
  | read (st : Stream)
  | write (fd : Fd) (buf : ByteArray) (next : Next)
  | finish (code : UInt32)

private def resume : Next → State
  | .report t start => .report t start
  | .read st => .read st
  | .finish code [] => .finish code
  | .finish code bs => .write 2 bs.toByteArray (.finish code [])

private def send (out : Bytes) (next : Next) : State :=
  if out.isEmpty then resume next else .write 1 out.toByteArray next

private def fail (why : String) : State :=
  resume (.finish 255 (b why))

private def configState (argv : List Bytes) : State :=
  match parseArgs argv with
  | .exit code out err => send (b out) (.finish code (b err))
  | .run args =>
    match Diffr.Colors.parse args.colorSpecs with
    | .error e => fail e
    | .ok colors => .read {cfg := ⟨colors,args.numbers,args.threshold.getD 1000,args.debug⟩}

private def consume (choose : Refine.Sequence) (project : Refine.Project) (st : Stream)
    (bs : ByteArray) : FreeSys CoreCaps State := do
  let eof := bs.size == 0
  let framed := ({tailRev := st.tailRev} : Framing).chunk bs.data.toList
  let lines := if eof then framed.lines else framed.completeRev.reverse
  let (s, times) ← if st.cfg.debug then
      Metrics.process choose project st.cfg {block := st.block} lines eof st.times
    else
      let q := lines.foldl (Filter.feedLine choose project st.cfg) {block := st.block}
      pure ((if eof then Filter.flush choose project st.cfg q else q), st.times)
  let next := if s.failed then Next.finish 255 (b "io error: failed to write whole buffer\n")
    else if eof then (if st.cfg.debug then Next.report times st.started else Next.finish 0 [])
    else Next.read {st with tailRev := framed.tailRev, block := s.block, times}
  return send s.revOut.reverse.flatten next

def step (choose : Refine.Sequence) (project : Refine.Project) : State → FreeSys CoreCaps (State ⊕ UInt32)
  | .finish c => pure (.inr c)
  | .report times start => do
    let endTime ← Metrics.now
    return .inl (resume (.finish 0 (Metrics.report times (endTime-start))))
  | .start => do
    match ← FreeSys.call (PolyOp.getAttr .args).toSys hEnv with
    | .ok args =>
      match configState args with
      | .read st =>
        if st.cfg.debug then
          let start ← Metrics.now
          return .inl (.read {st with started := start})
        return .inl (.read st)
      | state => return .inl state
    | _ => return .inr 255
  | .read st => do
    match ← FreeSys.call (PolyOp.observe (.stream 0 65536 none)).toSys hIo with
    | .ok bs => return .inl (← consume choose project st bs)
    | .err .EINTR => return .inl (.read st)
    | _ => return .inl (fail "io error: failed to read from standard input\n")
  | .write fd buf next => do
    match ← FreeSys.call (PolyOp.mutate (.stream fd buf none)).toSys hIo with
    | .ok val =>
      let n : Nat := val
      if n == buf.size then return .inl (resume next)
      if n > 0 && n < buf.size then return .inl (.write fd (buf.extract n buf.size) next)
      return if fd == 2 then .inr 255 else .inl (fail "io error: failed to write whole buffer\n")
    | .err .EINTR => return .inl (.write fd buf next)
    | .err .EPIPE => return .inr 0
    | _ => return if fd == 2 then .inr 255 else .inl (fail "io error: failed to write whole buffer\n")

def run (choose : Refine.Sequence) (project : Refine.Project) : PosixMachine CoreCaps State UInt32 :=
  ⟨.start, step choose project⟩

end Diffr.Driver
