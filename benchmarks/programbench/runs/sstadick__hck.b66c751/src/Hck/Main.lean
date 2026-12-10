import Hck.Types
import Hck.Cli
import Hck.Layout
import Hck.Cut
import Hck.Regex
import Hck.Runtime
import Hck.Streams
import Hck.Codec
import Hck.Blocks
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Io.Buf
namespace Hck.Main

open LojitaCtx.Posix LojitaCtx.Io
open Hck.Types Hck.Cut Hck.Runtime Hck.Streams

def matcher (re : Bool) (s : String) : Except String (Bytes → Bool) :=
  if re then (Hck.Regex.compile s).map Hck.Regex.isMatch
  else let name := bytes s; .ok (fun field => field == name)

def configure (cfg : Opts) : Except Failure Cutter := do
  if cfg.compress && cfg.level > 12 then
    throw (.raw 101 "\nthread 'main' panicked at /usr/local/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/gzp-2.0.2/src/bgzf.rs:127:80:\ncalled `Result::unwrap()` on an `Err` value: InvalidValue\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n")
  let patternErr := fun s => Failure.raw 1 ("Error: " ++ s ++ "\n")
  let split ← (if cfg.literal then pure (Hck.Layout.literalSplit (Hck.Layout.inLiteral cfg))
    else (Hck.Regex.compile (Hck.Layout.regexSource cfg)).map Hck.Regex.split).mapError patternErr
  let inc ← (cfg.headers.mapM (matcher cfg.headerRegex)).mapError patternErr
  let exc ← (cfg.exHeaders.mapM (matcher cfg.headerRegex)).mapError patternErr
  (Hck.Cut.make cfg split inc exc).mapError .logged

def processOne (c : Cutter) (outFd : Fd) (path : String) (q : Pending) :=
  choice <| match Hck.Codec.readCompressed c.cfg path with
  | none => .inl (regular c outFd path q)
  | some m => .inr <| follow m fun r =>
    choice <| match r with
    | .error e => .inl (now (.error e))
    | .ok bs => .inr <| (ingest c false outFd c.start q bs true).map (fun res => res.map Prod.snd)

def processInputs (c : Cutter) (outFd : Fd) :=
  let paths := if c.cfg.inputs.isEmpty then ["-"] else c.cfg.inputs
  iterate (paths, ({} : Pending)) (A := Except String Pending) fun (todo, q) =>
    choice <| match todo with
    | [] => .inl (now (.inr (.ok q)))
    | path :: rest =>
      if c.start.skip then .inl (now (.inr (.ok q)))
      else .inr <| (processOne c outFd path q).map fun
        | .error e => .inr (.error e)
        | .ok q' => .inl (rest, q')

def flush (cfg : Opts) (fd : Fd) (p : Pending) :=
  let out := if cfg.compress then Hck.Blocks.finish cfg.level cfg.threads p.contents else p.contents
  (writeAll hFd {fd, remaining := out}).map (fun _ => (Except.ok () : Except String Unit))

def inputError (s : String) : Failure :=
  if s.startsWith "\nthread 'main' panicked" then .raw 101 s else .logged s

def runFiles (cfg : Opts) (fd : Fd) :=
  choice <| match configure cfg with
  | .error err => .inl (now (.error err))
  | .ok c => .inr <| follow (processInputs c fd) fun result =>
    choice <| match result with
    | .error msg => .inl (now (.error (inputError msg)))
    | .ok p => .inr <| (flush cfg fd p).map fun r => r.mapError Failure.logged

def run (cfg : Opts) :=
  follow (PosixMachine.ofFree (openOutput cfg)) fun result =>
    choice <| match result with
    | .error msg => .inl (failExit (.raw 1 ("Error: " ++ msg ++ "\n")))
    | .ok fd => .inr <| follow (runFiles cfg fd) fun res =>
      follow (PosixMachine.ofFree (if cfg.output.any (· != "-") then closeFd fd else pure ())) fun _ =>
        choice <| match res with
        | .ok () => .inl (now (0 : UInt32))
        | .error err => .inr (failExit err)

def app :=
  follow (PosixMachine.ofFree readArgs) fun args =>
    let validate (s : String) := match Hck.Regex.compile s with
      | .ok _ => none | .error e => some e
    choice <| match Hck.Cli.parseWith validate args with
    | .exit code out err => .inl ((printExit 1 out code).andThen (printExit 2 err code))
    | .run cfg => .inr (run cfg)

end Hck.Main
