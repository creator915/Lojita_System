import Arena.Types
namespace Arena.Step
open Arena.Types

def dest (b : Board) (i d : Nat) : Nat :=
  let x := i % b.w
  let y := i / b.w
  match d with
  | 1 => (y + b.h - 1) % b.h * b.w + x
  | 2 => y * b.w + (x + 1) % b.w
  | 3 => (y + 1) % b.h * b.w + x
  | 4 => y * b.w + (x + b.w - 1) % b.w
  | _ => i

abbrev Forces := List (Nat × Nat)

def merge (p s : Nat) : Forces → Forces
  | [] => [(p, s)]
  | (q, t) :: xs =>
    if p == q then (q, min 255 (t + s)) :: xs else (q, t) :: merge p s xs

def gather (b : Board) (moves : Moves) : Array Forces := Id.run do
  let mut a : Array Forces := Array.replicate b.cells.size []
  for c in b.cells, i in [:b.cells.size] do
    let p := c.owner
    let d := moves[i]?.getD 0
    if p == 0 then
      a := a.modify i (merge p c.strength)
    else if d == 0 then
      a := a.modify i (merge p (min 255 (c.strength + c.production)))
    else
      a := a.modify i (merge p 0)
      a := a.modify (dest b i d) (merge p c.strength)
  return a

def resolve (b : Board) (a : Array Forces) (i : Nat) (c : Cell) : Cell := Id.run do
  let here := a[i]?.getD []
  let mut zone := here
  -- Damage is directional, including both wraps of a two-cell axis.
  for j in [1, 2, 3, 4].map (dest b i) do
    if j != i then
      for f in a[j]?.getD [] do
        if f.1 != 0 then zone := f :: zone
  for (p, s) in here do
    let threats := if p == 0 then here else zone
    let hit := threats.foldl (fun n f => if f.1 == p then n else n + f.2) 0
    if s > hit || (p == c.owner && threats.all (fun f => f.1 == p)) then
      return { c with owner := p, strength := min 255 (s - hit) }
  return { c with owner := 0, strength := 0 }

def advance (b : Board) (moves : Moves) : Board :=
  let a := gather b moves
  { b with cells := b.cells.mapIdx (resolve b a) }

end Arena.Step

