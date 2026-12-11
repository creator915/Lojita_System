import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import RunKit.Types
import RunKit.Host
namespace RunKit.Input
open LojitaCtx.Posix LojitaCtx.Io RunKit.Types RunKit.Host

structure Payload where
  text : String
  fileData : Option Bytes := none
  fileIssue : Option FileIssue := none

def stdinData :=
  (readAll hIo {fd := 0}).map fun (r, _) =>
    match r with
    | .ok bs => match String.fromUTF8? bs.toByteArray with
      | some s => Except.ok ({text := s} : Payload)
      | none => .error "Error: failed to materialize execution payload\n\nCaused by:\n    stream did not contain valid UTF-8\n"
    | _ => .error "Error: failed to read standard input\n"

def fileData (path : String) :=
  (liftR (A := Ret StatObs) (FreeSys.call (PolyOp.getAttr (.stat (.atPath none (bytes path) true))).toSys hFs)).bind fun r =>
    route <| match r with
      | .ok {kind := .regular, ..} =>
        .inr ((FsLib.readFileAll hIo hFs (bytes path)).map fun
          | .ok bs =>
            let s := String.fromUTF8? bs.toByteArray
            {text := s.getD "", fileData := some bs,
             fileIssue := if s.isNone then some .invalidText else none : Payload}
          | .err e => {text := "", fileIssue := some (.syscall e)}
          | .wouldBlock _ => {text := "", fileIssue := some (.syscall .EAGAIN)})
      | .ok st => .inl (liftR (pure {text := "", fileIssue := some (.nonRegular (st.kind == .directory)) : Payload}))
      | .err e => .inl (liftR (pure {text := "", fileIssue := some (.syscall e) : Payload}))
      | .wouldBlock _ => .inl (liftR (pure {text := "", fileIssue := some (.syscall .EAGAIN) : Payload}))

/-- File operands going directly to their interpreter need never be opened here.
    In particular this preserves FIFO, directory and relative-path semantics. -/
def get (src : Source) (copyFile : Bool) :=
  route <| match src with
    | .stdin => .inl stdinData
    | .code s => .inr (route (.inl (liftR (pure (Except.ok ({text := s} : Payload))))))
    | .file path => .inr (route <|
      if copyFile then .inr ((fileData path).map Except.ok)
      else .inl (liftR (pure (Except.ok ({text := ""} : Payload)))))

end RunKit.Input
