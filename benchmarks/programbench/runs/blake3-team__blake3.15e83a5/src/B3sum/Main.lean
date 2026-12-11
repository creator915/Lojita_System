import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import B3sum.Types
import B3sum.Platform
import B3sum.Driver
import B3sum.Digest
import B3sum.Cli
import B3sum.Render
import B3sum.CheckLine
namespace B3sum.Main

open LojitaCtx.Posix B3sum.Types B3sum.Platform B3sum.Driver

def engine : Algorithm where
  Params := Digest.Params
  Hasher := Digest.Hasher
  Output := Digest.Output
  normal := Digest.normal
  keyed := Digest.keyed
  deriveKey := Digest.derivation
  init := Digest.init
  update := Digest.updateParallel
  finish := Digest.finish
  xof := Digest.xof

private def usageName (text name : String) : String :=
  if name == "executable" then text else
  "\n".intercalate <| (text.splitOn "\n").map fun line =>
    if line.startsWith "Usage: executable " then "Usage: " ++ name ++ (line.drop 17).toString
    else line

def beginRun (parseArgs : List Bytes → CliResult)
    (outText : String → Nat → Bool → String) (errText : String → Bool → String) : Calls (Stage engine) := do
  match ← Platform.args with
  | .err e => return fatal (osMessage e)
  | .wouldBlock _ => return fatal (osMessage .EAGAIN)
  | .ok argv =>
    match parseArgs argv with
    | .run opts => return Driver.start engine { opts with numThreads := ← workerLimit opts }
    | .exit code out err =>
      let prog ← invocationName
      if !err.isEmpty then
        let lay ← layout 2
        return message 2 (errText (usageName err prog) lay.ansi) (.exit code)
      else
        let lay ← layout 1
        return message 1 (outText (usageName out prog) lay.width lay.ansi) (.exit code)

def machine (initial : Calls (Stage engine)) : PosixMachine CoreCaps (Option (Stage engine)) UInt32 :=
  ⟨none, fun
    | none => do return .inl (some (← initial))
    | some s => do
      match ← Driver.step engine CheckLine.parse s with
      | .inl t => return .inl (some t)
      | .inr n => return .inr n⟩

def app := machine (beginRun Cli.parseOs Render.stdout Render.stderr)

end B3sum.Main
