import Rip.Types
import Rip.Matcher
namespace Rip.Plan
open Rip.Types Rip.Matcher

private def alternatives : Re → List Re
  | .alt a b => a :: alternatives b
  | a => [a]

private def choice : List Re → Option Re
  | [] => none
  | a :: rest => some (rest.foldl Re.alt a)

structure SearchPlan where
  full : Prog
  routed : Bool := false
  builtin : List (Trigger × Prog) := []
  additional : Option Prog := none

def prepare (r : Re) : SearchPlan := Id.run do
  let full := compile r
  let .capture 1 body := r | return {full}
  let xs := alternatives body
  if xs.length < signatures.length then return {full}
  let builtin := List.zipWith (fun (s : String × Trigger) e =>
    (s.2, compile (.capture 1 e))) signatures xs
  let additional := (choice (xs.drop signatures.length)).map fun e => compile (.capture 1 e)
  return {full, routed := true, builtin, additional}

private def possible (s : String) : Trigger → Bool
  | .literal hs => hs.any (fun h => s.contains h)
  | .assignment =>
    if !s.contains ':' && !s.contains '=' && !s.contains '>' && !s.contains "<-" then false
    else
      let l := s.toLower
      l.contains "key" || l.contains "token" || l.contains "secret" || l.contains "password" ||
      s.contains 'K' || s.contains 'ſ'

private def choose (s : String) (full : Prog) :
    List (Trigger × Prog) → Option Prog → Option Prog
  | [], found => found
  | (trigger, p) :: rest, found =>
    if !possible s trigger then choose s full rest found
    else if found.isSome then some full
    else choose s full rest (some p)

/-- Compile once. If exactly one arm could match, execute just its subprogram;
    when two or more can match, keep the original precedence and capture behavior. -/
def forLine (p : SearchPlan) (s : String) : Option Prog :=
  if p.routed then choose s p.full p.builtin p.additional else some p.full

end Rip.Plan
