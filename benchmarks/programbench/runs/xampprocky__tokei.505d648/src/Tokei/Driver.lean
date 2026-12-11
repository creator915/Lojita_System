import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import Tokei.Types
import Tokei.Diagnostics
import Tokei.Logging
import Tokei.Platform
import Tokei.Config
import Tokei.Issues
import Tokei.Scan
import Tokei.Terminal
namespace Tokei.Driver
open LojitaCtx.Posix Tokei.Types Tokei.Platform

structure Backend (R : Type) where
  walk : Tokei.Scan.Methods R
  parse : List String → Except Reply Options
  checkImport : String → Bool
  json : List Report → String
  jsonLine : Report → String
  table : Options → List Report → String
  simpleHeader : String
  simpleLine : Report → String

def previous (input : String) : PosixMachine CoreCaps (Option (Fd × ByteArray)) (Option String) :=
  if input.isEmpty then ⟨none, fun _ => pure (.inr none)⟩
  else if input == "stdin" then
    ⟨none, fun st => do
      match ← (stream 0).step (st.map Prod.snd |>.getD ByteArray.empty) with
      | .inl acc => return .inl (some (0,acc))
      | .inr (.ok data) => return .inr (some ((String.fromUTF8? data).getD ""))
      | .inr _ => return .inr (some "")⟩
  else
    (readFile input).map fun
      | .ok data => some ((String.fromUTF8? data).getD "")
      | _ => some input

def inputError (input : String) : Reply := { status := 1, err :=
  "Error:\n Failed to parse input file: " ++ input ++
  "\n\nThis version of tokei was compiled without serialization support for the following formats:\n\n" ++
  "    cbor, json, yaml\n\nYou may want to install any comma separated combination of \"cbor,json,yaml\":\n\n" ++
  "    cargo install tokei --features \"cbor,json,yaml\"\n\nOr use the 'all' feature:\n\n" ++
  "    cargo install tokei --features all\n    \n\n" }

def ready (b : Backend R) (ctx : Startup) (q : Except Reply Options) (data : Option String) :
    Call (Except Reply (Options × List (Tokei.Scan.Item R))) := do
  match q with
  | .error msg => return .error (Tokei.Terminal.early ctx msg)
  | .ok flags =>
    if flags.input.isEmpty && Tokei.Issues.argPresent 'i' "input" ctx.args then return .error (inputError "")
    if let some value := data then
      if !(b.checkImport value) then return .error (inputError flags.input)
    let o ← Tokei.Config.load ctx flags
    let globals ← Tokei.Scan.globalRules b.walk ctx o
    let res ← Tokei.Scan.prepare b.walk o ctx.cwd globals (if o.paths.isEmpty then ["."] else o.paths)
    return res.map fun tasks => (o,tasks)

def process (b : Backend R) (res : Except Reply (Options × List (Tokei.Scan.Item R))) :
    PosixMachine CoreCaps (Tokei.Scan.State R) Reply :=
  match res with
  | .error reply => ⟨.idle { tasks := [] }, fun _ => pure (.inr reply)⟩
  | .ok (o, tasks) =>
    let emit := if o.streaming == "json" then some b.jsonLine
      else if o.streaming == "simple" then some b.simpleLine else none
    let header := if o.streaming == "simple" then b.simpleHeader else ""
    (Tokei.Scan.walk b.walk o tasks emit header).map fun reports =>
      let out := if emit.isSome then "" else if o.output == "json" then b.json reports else b.table o reports
      { out := out }

def run (b : Backend R) :=
  (PosixMachine.ofFree startup).bind fun ctx =>
    let q := b.parse ctx.args
    let prev := match q with | .error _ => "" | .ok o => o.input
    let log := match q with
      | .ok o => Tokei.Logging.config ctx.args o
      | .error msg => if msg.out.startsWith "━━" && Tokei.Issues.argPresent 'v' "verbose" ctx.args then
          Tokei.Logging.listConfig ctx.args else ""
    let beginLog : Call Unit := if log.isEmpty then pure () else
      Tokei.Diagnostics.emit log (Tokei.Diagnostics.colorEnabled ctx)
    ((PosixMachine.ofFree beginLog).andThen (previous prev)).bind fun content =>
      ((PosixMachine.ofFree (ready b ctx q content)).bind (process b)).bind respond

end Tokei.Driver
