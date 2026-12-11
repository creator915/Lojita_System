import Amber.Types
namespace Amber.Statistics
open Amber.Types

private def duration (n : Nat) : String :=
  let sec := toString (n / 1000000000)
  let ns := n % 1000000000
  if ns == 0 then sec ++ "s" else
    let digits := (toString (ns+1000000000)).toList.tail!
    sec ++ "." ++ String.ofList ((digits.reverse.dropWhile (· == '0')).reverse) ++ "s"

private def line (name : String) (busy total : Nat) : String :=
  "    " ++ name ++ String.ofList (List.replicate (9-name.length) ' ') ++ ": " ++
  duration ((busy / 1000000000) * 1000000000) ++ " / " ++ duration total ++ "\n"

def format (o : Opts) (start found ended : Nat) (intervals : List (Nat × Nat)) : String := Id.run do
  let lanes := min o.maxThreads 8
  let mut used := Array.replicate lanes 0
  let mut lastTick := Array.replicate lanes found
  let mut i := 0
  for (lo,hi) in intervals do
    if lanes != 0 then
      let index := i % lanes
      used := used.setIfInBounds index (used[index]! + (hi-lo))
      lastTick := lastTick.setIfInBounds index hi
    i := i + 1
  let mut msg := "\nStatistics\n  Max threads: " ++ toString o.maxThreads ++
    "\n\n  Consumed time ( busy / total )\n" ++ line "Find" (found-start) (found-start)
  for j in [:lanes] do
    msg := msg ++ line ("Match0" ++ toString j) used[j]! (lastTick[j]! - start)
  let matched := used.foldl (· + ·) 0
  msg := msg ++ line "Sort" 0 (lastTick.foldl max found - start)
  return msg ++ line "Replace" (ended-found-matched) (ended-start) ++ "\n"

end Amber.Statistics
