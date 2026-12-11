import Caps.Types
import Caps.Runtime
import Caps.Term
import Caps.Cli
import Caps.Valid
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Errno
namespace Caps.Start
open Caps.Types Caps.Runtime LojitaCtx.Posix

def checked (val : Except String A) : M A :=
  match val with
  | .ok a => pure a
  | .error e => throw e

def unlessError (val : Option String) : M Unit :=
  match val with
  | none => pure ()
  | some e => throw e

def loadOptions : M (Option (Options × String)) := do
  let args ← Caps.Term.arguments
  let env ← Caps.Term.environment
  let home := (lookup env "HOME").getD "/root"
  let (wantHelp, path, flags) ← checked (Caps.Cli.cli home args)
  if wantHelp then
    output (Caps.Cli.help home)
    return none
  let raw ← match ← perform (.load path) with
    | .ok contents => pure (str contents)
    | .err .EISDIR => throw "basic_filebuf::underflow error reading the file: Is a directory"
    | _ => throw ("Failed to open file: " ++ path)
  let cfg ← match Caps.Cli.configure home path flags raw with
    | .ok o => pure o
    | .error e => do
      if e.startsWith "basic_string::substr" then
        unlessError (Caps.Valid.configError {home} (some raw))
      throw e
  let o := {cfg with env}
  unlessError (Caps.Valid.configError o (some raw))
  if (o.encrypt || o.decrypt) && o.password == "" then
    throw ("Password must be provided when " ++ (if o.encrypt then "encrypting" else "decrypting") ++ " logs!")
  if o.dir.isEmpty then throw "Log directory path can not be empty!"
  if o.fmt.isEmpty then throw "Log filename format can not be empty!"
  unlessError (← free (Caps.Valid.gitSetup o (some raw)))
  return some (o,raw)

end Caps.Start
