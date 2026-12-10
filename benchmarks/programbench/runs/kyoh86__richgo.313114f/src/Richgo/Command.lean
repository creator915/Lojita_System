import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import Richgo.Types
import Richgo.Cli
import Richgo.Process
import Richgo.Stream
namespace Richgo.Command
open LojitaCtx.Posix LojitaCtx.Io Richgo.Types Richgo.Cli Richgo.Stream

private structure Plan where
  channels : List Channel := []
  child : Option Richgo.Process.Running := none
  diagnostic : Bytes := []
  code : UInt32 := 0

/-- A failed start also closes both formatting streams, just as an empty
    child does. The testfilter command has a real stdin but no child stderr. -/
private def streams (outFd errFd : Option Fd) (own : Bool) : List Channel :=
  [{ src := errFd, dst := 2, closeSrc := own },
   { src := outFd, dst := 1, closeSrc := own }]

private def start (i : Invocation) : FreeSys CoreCaps Plan := do
  let mode := modeOf i.args
  if mode == .testfilter then return { channels := streams (some 0) none false }
  let capture := mode == .test
  match ← Richgo.Process.start i.env i.args capture with
  | .ok p =>
    return { child := some p, channels := if capture then streams p.outFd p.errFd true else [] }
  | .error msg =>
    return { channels := if capture then streams none none false else [],
             diagnostic := panicText i.env msg, code := 2 }

/-- Drain both pipes before waiting, preserving their distinct sinks. -/
def run (i : Invocation) (render : Render) :=
  (PosixMachine.ofFree (start i)).bind fun p =>
    (Richgo.Stream.run render p.channels).bind fun flushed =>
      (writeAll hIo { fd := 2, remaining := p.diagnostic }).bind fun _ =>
        let collect := match p.child with
          | some child => Richgo.Process.finish child
          | none => PosixMachine.ofFree (.pure p.code)
        collect.map fun status => if flushed || status != 0 then status else 1

end Richgo.Command
