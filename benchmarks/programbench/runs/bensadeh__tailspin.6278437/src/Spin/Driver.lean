import Spin.Types
import Spin.Host
import Spin.Stream
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
import LojitaCtx.Oracle.PosixFunctor
namespace Spin.Driver
open Spin.Types Spin.Host Spin.Stream LojitaCtx.Posix LojitaCtx.Io LojitaCtx.Oracle

abbrev ThemeParser := Options → String → Except String Options

def configReadFail (e : String) : EndMsg :=
  {code := 1, err := "Error:   × could not read the TOML file: " ++ e ++ "\n  ╰─▶ " ++ e ++ "\n\n"}

def configure (applyTheme : ThemeParser) (p : Plan) :=
  PosixMachine.doneOr (A := Except EndMsg Plan) <|
    match p.cfg with
    | none => .inl (.ok p)
    | some path => .inr <| (FsLib.readFileAll hIo hFs (bytes path)).map fun
      | .ok raw =>
        match String.fromUTF8? raw.toByteArray with
        | none => .error (configReadFail "stream did not contain valid UTF-8")
        | some toml =>
          match applyTheme p.opts toml with
          | .ok opts => .ok {p with opts}
          | .error e => .error {code := 1, err := e}
      | .err e =>
        match e with
        | .ENOENT | .ENOTDIR => if p.opts.config.isNone then .ok p else .error (failMsg "could not find the TOML file")
        | _ => .error (configReadFail (osDesc e))
      | .wouldBlock _ => .error (failMsg "could not read the TOML file")

def serve (parse : List String → ParseResult) (theme : ThemeParser) (highlight : Highlight) :=
  let action := (PosixMachine.ofFree (prepare parse)).bind fun
    | .error e => PosixMachine.doneOr (.inl e)
    | .ok p => PosixMachine.doneOr <| .inr <| (configure theme p).bind fun
      | .error e => PosixMachine.doneOr (.inl e)
      | .ok ready => PosixMachine.doneOr (.inr (stream ready highlight))
  action.bind fun msg =>
    (writeAll hIo {fd := 1, remaining := bytes msg.out}).andThen
      ((writeAll hIo {fd := 2, remaining := bytes msg.err}).map fun _ => msg.code)

end Spin.Driver
