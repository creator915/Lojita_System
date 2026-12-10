import Surgeon.Types
import Surgeon.Engine
import Surgeon.Network
import Surgeon.Files
import Surgeon.Tokens
import Surgeon.Regex
namespace Surgeon.Extract
open Surgeon.Types Surgeon.Engine Surgeon.Regex

def regexError (pid : Nat) (drop : Bool) (explanation : String) : Answer :=
  let site := if drop then "595:54" else "598:58"
  let bar := String.ofList (List.replicate 79 '~')
  let detail := if explanation.startsWith "regex parse error:" then
    "Syntax(\n" ++ bar ++ "\n" ++ explanation ++ "\n" ++ bar ++ "\n)" else "CompiledTooBig(10485760)"
  {status := 101, stderr := "\nthread 'main' (" ++ toString pid ++ ") panicked at src/main.rs:" ++ site ++
    ":\ncalled `Result::unwrap()` on an `Err` value: " ++ detail ++
    "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"}

def optRegex (s : String) (pid : Nat) (drop : Bool) : Except Answer (Option Rx) :=
  if s.isEmpty then .ok none else match compile s with
    | .ok r => .ok (some r)
    | .error msg => .error (regexError pid drop msg)

def prepare (c : Config) (rules : List (String × String × String)) (pid : Nat) : Except Answer Plan := do
  let deny ← optRegex c.drop pid true
  let keep ← optRegex c.filter pid false
  let ds := rules.filterMap fun (key,label,pat) =>
    match compile pat with
    | .error _ => none
    | .ok r => some (Detector.mk key label (findAll r))
  let detectors := Surgeon.Network.detectors ++ Surgeon.Files.detectors ++ Surgeon.Tokens.detectors ++ ds
  return makePlan c detectors fun s => !deny.any (fun r => isMatch r s) && keep.all (fun r => isMatch r s)

end Surgeon.Extract
