import Grex.Types
import Std.Data.HashMap
namespace Grex.Repeat

open Grex.Types

-- Each Piece is a single input token; in particular a class is not its
-- spelling as a regex, and a literal need not be a single byte.
private def tokenHash : Piece → UInt64
  | .lit s => mixHash 0 (hash s)
  | .cls c => mixHash 1 (hash c)
  | .cluster p => mixHash 4 (tokenHash p)
  | .cat a b => mixHash 2 (mixHash (tokenHash a) (tokenHash b))
  | .rep a l h => mixHash 3 (mixHash (tokenHash a) (mixHash (hash l) (hash h)))

private def tokenCodes (xs : Array Piece) : Array Nat := Id.run do
  let mut seen : Std.HashMap UInt64 (List (Piece × Nat)) := {}
  let mut codes : Array Nat := #[]
  for x in xs do
    let h := tokenHash x
    let bucket := seen[h]?.getD []
    match bucket.find? (fun e => e.1.equal x) with
    | some (_, i) => codes := codes.push i
    | none =>
      let i := codes.size
      seen := seen.insert h ((x, i) :: bucket)
      codes := codes.push i
  return codes

private structure Run where
  start : Nat
  width : Nat
  copies : Nat

private abbrev Ends := Array (Option Run)

-- A bucket contains *all* starts of a single word. Refine by one token
-- without constructing strings for windows or relying on hash equality.
private def split (xs : Array Nat) (offset : Nat) (starts : List Nat) :
    Std.HashMap Nat (List Nat) := Id.run do
  let mut m : Std.HashMap Nat (List Nat) := {}
  for s in starts do
    if let some p := xs[s + offset]? then
      m := m.insert p (s :: m[p]?.getD [])
  return m

private def disjoint (w prev : Nat) : List Nat → Bool
  | [] => true
  | i :: is => prev + w ≤ i && disjoint w i is

private def equalGaps (gap prev : Nat) : List Nat → Bool
  | [] => true
  | i :: is => prev + gap == i && equalGaps gap i is

-- If all occurrences lie in one progression of step g ≤ w, no extension
-- can have an admissible tandem repeat. Its width d > w would have to
-- span several of those steps and the d-token word would already consist
-- of identical g-token blocks. Its copy at offset g would overlap it.
private def mayExtend (w : Nat) : List Nat → Bool
  | i :: j :: js =>
    let gap := j - i
    !(gap ≤ w && equalGaps gap j js)
  | _ => false

private def offer (need w start last copies : Nat) (ends : Ends) : Ends :=
  let stop := last + w
  if copies ≥ need then
    if h : stop < ends.size then
      match ends[stop] with
      | some old =>
        if old.start ≤ start then ends
        else ends.set stop (some ⟨start, w, copies⟩)
      | none => ends.set stop (some ⟨start, w, copies⟩)
    else ends
  else ends

-- Only offer maximal adjacent runs. Sub-runs must not be re-discovered
-- in the leftover prefix when a later repeat overlaps the maximal run.
private def runs (need w start prev copies : Nat) (ends : Ends) : List Nat → Ends
  | [] => offer need w start prev copies ends
  | i :: is =>
    if prev + w == i then runs need w start i (copies + 1) ends is
    else runs need w i i 1 (offer need w start prev copies ends) is

private def candidates (need : Nat) (xs : Array Nat) : Ends := Id.run do
  let mut ends : Ends := Array.replicate (xs.size + 1) none
  let mut groups := [List.range xs.size]
  for off in [0:xs.size / need] do
    let w := off + 1
    let mut next : List (List Nat) := []
    for group in groups do
      for (_, back) in split xs off group do
        if back.length ≥ need then
          let ordered := back.reverse
          if let i :: is := ordered then
            if disjoint w i is then ends := runs need w i i 1 ends is
          if mayExtend w ordered then next := ordered :: next
    if let some r := ends[xs.size]?.join then
      if r.start == 0 then break
    groups := next
    if groups.isEmpty then break
  return ends

private def emitRuns (minWidth : Nat) (xs : Array Piece) (ends : Ends)
    (packBody : List Piece → List Piece) : List Piece := Id.run do
  let mut stop := xs.size
  let mut acc := []
  -- Every iteration consumes at least one piece. Walking from the right
  -- gives suffix priority, with the widest span preferred at a common end.
  for _ in [0:xs.size] do
    if stop == 0 then break
    if let some r := ends[stop]?.join then
      if r.width < minWidth then
        acc := (xs.extract r.start stop).toList ++ acc
        stop := r.start
        continue
      let unit := (xs.extract r.start (r.start + r.width)).toList
      if let p :: ps := packBody unit then
        acc := Piece.rep (ps.foldl Piece.cat p) r.copies r.copies :: acc
        stop := r.start
        continue
    stop := stop - 1
    if let some p := xs[stop]? then acc := p :: acc
  return acc

private def pack (cfg : Config) (xs : List Piece) : List Piece :=
  let need := max 2 (cfg.minRepetitions + 1)
  if xs.length < need * max 1 cfg.minSubstringLength then xs
  else
    let a := xs.toArray
    emitRuns cfg.minSubstringLength a (candidates need (tokenCodes a)) fun body =>
      if _h : body.length < xs.length then pack cfg body else body
termination_by xs.length

def compress (cfg : Config) (ps : List Piece) : List Piece :=
  if cfg.repetitions then pack cfg ps else ps

theorem compress_disabled (cfg : Config) (h : cfg.repetitions = false) (ps : List Piece) :
    compress cfg ps = ps := by
  simp [compress, h]

end Grex.Repeat
