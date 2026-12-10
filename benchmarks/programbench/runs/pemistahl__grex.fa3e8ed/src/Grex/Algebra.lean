import Grex.Types
namespace Grex.Algebra

open Grex.Types

/-- Canonical encoding of a run of literal pieces. A piece is indivisible,
    even when it spells several characters or describes a repetition. -/
def ofPieces : List Piece → Regex
  | [] => .eps
  | [p] => .atom p
  | ps => .word ps

private def pieces? : Regex → Option (List Piece)
  | .eps => some []
  | .atom p => some [p]
  | .word ps => some ps
  | _ => none

/-- Combine literals, including a literal at the immediate join of a
    sequence. Otherwise retain the input association. -/
def concat : Regex → Regex → Regex
  | .eps, b => b
  | a, .eps => a
  | a, b =>
    match pieces? a, pieces? b with
    | some ps, some qs => ofPieces (ps ++ qs)
    | some ps, none =>
      match b with
      | .seq l r =>
        match pieces? l with
        | some qs => .seq (ofPieces (ps ++ qs)) r
        | none => .seq a b
      | _ => .seq a b
    | none, some qs =>
      match a with
      | .seq l r =>
        match pieces? r with
        | some ps => .seq l (ofPieces (ps ++ qs))
        | none => .seq a b
      | _ => .seq a b
    | none, none => .seq a b

theorem concat_eps_left (r : Regex) : concat .eps r = r := rfl

theorem concat_eps_right (r : Regex) : concat r .eps = r := by cases r <;> rfl

/-- Maximum number of pieces on a branch, not its rendered length. -/
def rank : Regex → Nat
  | .eps => 0
  | .atom _ | .chars _ => 1
  | .word ps => ps.length
  | .seq a b => rank a + rank b
  | .alt a b => max (rank a) (rank b)
  | .opt a | .wrap a => rank a

private def piecesEqual : List Piece → List Piece → Bool
  | [], [] => true
  | p :: ps, q :: qs => p.equal q && piecesEqual ps qs
  | _, _ => false

def equal : Regex → Regex → Bool
  | .eps, .eps => true
  | .atom p, .atom q => p.equal q
  | .word ps, .word qs => piecesEqual ps qs
  | .chars cs, .chars ds => cs == ds
  | .seq a b, .seq x y | .alt a b, .alt x y => equal a x && equal b y
  | .opt a, .opt b | .wrap a, .wrap b => equal a b
  | _, _ => false

private def interval : Piece → Piece × Nat × Nat
  | .rep p lo hi => (p, lo, hi)
  | p => (p, 1, 1)

/-- Standalone interval helper. Ordered regex union does not merge counts. -/
def mergeRepetitions? (p q : Piece) : Option Piece :=
  let (x, l, h) := interval p
  let (y, m, n) := interval q
  if x.equal y && l ≤ h && m ≤ n && l ≤ n + 1 && m ≤ h + 1 then
    let lo := min l m
    let hi := max h n
    some (if lo == 1 && hi == 1 then x else .rep x lo hi)
  else none

private def singleChar? (cfg : Config) : Regex → Option Char
  | .atom (.lit s) =>
    match s.toList with
    | [c] => if !cfg.escape || c.toNat < 128 then some c else none
    | _ => none
  | _ => none

private def members? (cfg : Config) : Regex → Option (List Char)
  | .chars cs => some cs
  | r => (singleChar? cfg r).map (fun c => [c])

private def dropAdjacent (prev : Char) : List Char → List Char
  | [] => []
  | c :: cs => if c == prev then dropAdjacent prev cs else c :: dropAdjacent c cs

private def characterSet (cs : List Char) : Regex :=
  match cs.mergeSort (fun x y => decide (x.toNat ≤ y.toNat)) with
  | [] => .chars []
  | c :: rest => .chars (c :: dropAdjacent c rest)

/-- Binary .alt spines encode a flat JS alternatives list; .wrap is a leaf
    here, so a protected nested alternation remains a single branch. -/
private def branches (r : Regex) (rest : List Regex) : List Regex :=
  match r with
  | .alt a b => branches a (branches b rest)
  | _ => r :: rest

private def packAlts (first : Regex) : List Regex → Regex
  | [] => first
  | x :: xs => .alt first (packAlts x xs)

private def protectAlt : Regex → Regex
  | .alt a b => .wrap (.alt a b)
  | r => r

private def raw (a b : Regex) (flatten : Bool := true) : Regex :=
  let all := if flatten then branches a (branches b []) else [protectAlt a, protectAlt b]
  let ranked := all.map (fun r => (rank r, r))
  -- Stable on ties; do not re-merge or deduplicate the sorted branches.
  match ranked.mergeSort (fun x y => decide (y.1 ≤ x.1)) with
  | [] => .eps
  | (_, r) :: rest => packAlts r (rest.map Prod.snd)

private def pairOpt (r : Regex) : Regex :=
  .opt (if (pieces? r).isSome then r else .wrap r)

private def pair (cfg : Config) : Regex → Regex → Regex
  | .eps, r | r, .eps => pairOpt r
  | a, b =>
    match singleChar? cfg a, singleChar? cfg b with
    | some x, some y => characterSet [x, y]
    | _, _ => raw a b false

/-- Only the literal at the immediate end of a sequence is exposed. -/
private def edge (r : Regex) (suffix : Bool) : List Piece :=
  match r with
  | .seq a b => (pieces? (if suffix then b else a)).getD []
  | q => (pieces? q).getD []

private def trimTo (r : Regex) (suffix : Bool) (rest : List Piece) : Regex :=
  let w := ofPieces rest
  match r with
  | .seq a b => if suffix then concat a w else concat w b
  | _ => w

private def commonLen (n : Nat) : List Piece → List Piece → Nat
  | p :: ps, q :: qs => if p.equal q then commonLen (n + 1) ps qs else n
  | _, _ => n

private def peelSide (a b : Regex) (suffix : Bool) : List Piece × Regex × Regex :=
  let xs := edge a suffix
  let ys := edge b suffix
  let k := if suffix then commonLen 0 xs.reverse ys.reverse else commonLen 0 xs ys
  if k == 0 then ([], a, b)
  else if suffix then
    let left := xs.length - k
    (xs.drop left, trimTo a true (xs.take left), trimTo b true (ys.take (ys.length - k)))
  else
    (xs.take k, trimTo a false (xs.drop k), trimTo b false (ys.drop k))

private def factorUnion (cfg : Config) (a b : Regex) : Regex :=
  -- Eligibility comes from the original operands, not the prefix-trimmed pair.
  let canSuf := !(edge a true).isEmpty && !(edge b true).isEmpty
  let (pre, u, v) := peelSide a b false
  let (suf, m, n) := if canSuf then peelSide u v true else ([], u, v)
  if pre.isEmpty && suf.isEmpty then raw a b
  else concat (concat (ofPieces pre) (pair cfg m n)) (ofPieces suf)

/-- Ordered union on present operands. Absence of a DFA edge is not epsilon
    and is handled by the caller. -/
def union (cfg : Config) (a b : Regex) : Regex :=
  if equal a b then a
  else match a, b with
    | .eps, r | r, .eps => .opt r
    | .opt x, .opt y => .opt (raw x y)
    | .opt x, y => .opt (raw x y)
    | x, .opt y => .opt (raw x y)
    | _, _ =>
      match members? cfg a, members? cfg b with
      | some xs, some ys => characterSet (xs ++ ys)
      | _, _ => factorUnion cfg a b

end Grex.Algebra
