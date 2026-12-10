import Tuc.Types
namespace Tuc.Streams

open Tuc.Types

private def terminator (cfg : Config) : UInt8 :=
  if cfg.zero then 0 else 10

private def label (b : Bound) : String :=
  if !b.label.isEmpty then (b.label.splitOn "=").headD b.label else
    match b.lo, b.hi with
    | some l, some h => if l == h then toString l else toString l ++ ":" ++ toString h
    | some l, none => toString l ++ ":"
    | none, some h => ":" ++ toString h
    | none, none => ":"

private def oob (which : String) (out : B) : Result :=
  { code := 1, out := out, err := "Error: Out of bounds: " ++ which ++ "\n" }

/-- A forward walk can reuse the current record, but cannot rewind even one record. -/
private def ordered (prev : Option Int) : List Piece → Bool
  | [] => true
  | .lit _ :: ps => ordered prev ps
  | .field b :: ps =>
    let lo := b.lo.getD 1
    match prev with
    | none => false
    | some prior =>
      (prior <= lo) && (match b.hi with | none => true | some hi => lo <= hi) &&
      ordered b.hi ps

/-- Incremental state for a line-mode forward walk. Only the current unfinished
    record is retained from the input; previous outputs belong to the caller. -/
structure Forward where
  term : UInt8
  join : Bool
  pieces : List Piece
  number : Nat := 1
  inRange : Bool := false
  pendingRev : B := []

/-- Initialize the streaming API for parsed, admissible line-mode configurations. -/
def start (cfg : Config) : Option Forward :=
  if cfg.mode == .lines && cfg.fixedMem.isNone && !cfg.compress && !cfg.complement &&
      ordered (some 1) cfg.pieces then
    some { term := terminator cfg, join := cfg.join, pieces := cfg.pieces }
  else none

/-- If true, there is no need for another read: emit `finish s` now. -/
def Forward.done (s : Forward) : Bool := s.pieces.isEmpty

private def afterPiece (s : Forward) (ps : List Piece) (rev : B) : B :=
  if s.join && !ps.isEmpty then s.term :: rev else rev

-- Output is accumulated in reverse. A join after a completed piece is eager;
-- a separator *inside* a range waits for the next selected record to exist.
private def walk (s : Forward) : List Piece → Bool → B → List Piece × Bool × B
  | [], _, rev => ([], false, rev)
  | .lit v :: ps, _, rev =>
    walk s ps false (afterPiece s ps (v.reverse ++ rev))
  | .field b :: ps, active, rev =>
    let n : Int := Int.ofNat s.number
    if n < b.lo.getD 1 then (.field b :: ps, false, rev)
    else
      let rev := s.pendingRev ++ (if active then s.term :: rev else rev)
      if b.hi == some n then walk s ps false (afterPiece s ps rev)
      else (.field b :: ps, true, rev)

private def endRecord (s : Forward) : Forward × B :=
  let (ps, active, rev) := walk s s.pieces s.inRange []
  ({ s with pieces := ps, inRange := active, number := s.number + 1, pendingRev := [] }, rev)

private def readByte (s : Forward) (c : UInt8) : Forward × B :=
  if c == s.term then endRecord s else ({ s with pendingRev := c :: s.pendingRev }, [])

private def scan (s : Forward) (rev : B) : B → Forward × B
  | [] => (s, rev)
  | c :: cs =>
    if s.done then (s, rev)
    else
      let (t, emittedRev) := readByte s c
      scan t (emittedRev ++ rev) cs

/-- Feed arbitrary bytes, returning the updated state and the new stdout bytes.
    An empty chunk is not EOF. No LF/CRLF normalization is done on this path. -/
def feed (s : Forward) (chunk : B) : Forward × B :=
  let (t, rev) := scan s [] chunk
  (t, rev.reverse)

/-- Final stdout suffix and diagnostic. Call exactly once, at EOF or when
    `s.done`. EOF with no bytes pending does not invent another record. -/
def finish (s : Forward) : Result :=
  let (t, rev) := if s.pendingRev.isEmpty then (s, []) else endRecord s
  match t.pieces with
  | .field b :: _ =>
    if b.hi.isSome then oob (label b) rev.reverse
    else { out := (s.term :: rev).reverse }
  | _ => { out := (s.term :: rev).reverse }

end Tuc.Streams
