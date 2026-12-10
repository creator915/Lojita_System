import Jot.Types
import Jot.Fs
namespace Jot.Config
open Jot.Types Jot.Fs

def run (s : JState) (c : Cmd) : Act (JState × Reply) := letI := actMonad; do
  match c.args with
  | [] =>
    if ← launch s.editor [joinPath s.cfgDir "config"] then return (s, {})
    return (s, failure "editor not found")
  | [key] => return (s, msg (key ++ ": " ++ blue (if key == "editor" then s.editor else toString s.conflict)))
  | [key, value] =>
    let success := msg ("set " ++ blue key ++ " to " ++ blue value)
    if key == "editor" then return ({s with editor := value}, success)
    if value == "true" || value == "false" then
      return ({s with conflict := value == "true"}, success)
    let procId ← pid
    let diagnostic := "\nthread 'main' (" ++ toString procId ++ ") panicked at src/state/config.rs:74:42:\n" ++
      "called `Result::unwrap()` on an `Err` value: ParseBoolError\n" ++
      "note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"
    return (s, {code := 101, err := diagnostic})
  | _ => return (s, {})

end Jot.Config
