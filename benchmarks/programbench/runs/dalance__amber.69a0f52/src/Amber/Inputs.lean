import Amber.Types
import Amber.Platform
import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
namespace Amber.Inputs
open LojitaCtx.Posix Amber.Types Amber.Platform

private def argument (word : String) (fromFile nonempty : Bool) : F (Except String Bytes) := do
  if !fromFile then return .ok (b word)
  let data ← readDoc (b word)
  let fileBytes : Bytes ← match data with
    | .ok doc => pure ((String.fromUTF8? doc.data.toByteArray).map b |>.getD [])
    | _ => pure []
  if let .err e := data then
    if e != .EISDIR then return .error ("Error: file not found @ " ++ quoted word ++ "\n")
  if nonempty && fileBytes.isEmpty then
    return .error ("Error: file is empty @ " ++ quoted word ++ "\n")
  return .ok fileBytes

def words (o : Opts) : F (Except String (Bytes × Bytes)) := do
  match ← argument o.key o.keyFromFile true with
  | .error e => return .error e
  | .ok key =>
    match ← argument o.rep o.repFromFile false with
    | .error e => return .error e
    | .ok rep => return .ok (key, rep)

end Amber.Inputs
