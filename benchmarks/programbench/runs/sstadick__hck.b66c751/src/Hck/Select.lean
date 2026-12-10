import Hck.Types
import LojitaCtx.Posix.Types
namespace Hck.Select

open LojitaCtx.Posix
open Hck.Types

-- Spans use zero-based, half-open bounds. No range (not even an open
-- one) is expanded to a list of column numbers.
structure Span where
  lo : Nat
  hi : Nat
  rank : Nat
  deriving Inhabited, Repr, BEq

structure Plan where
  fields : List Span
  exclude : List Span
  headers : List String
  exHeaders : List String
  deriving Inhabited, Repr

def Plan.needsHeader (p : Plan) : Bool :=
  !p.headers.isEmpty || !p.exHeaders.isEmpty

structure Selection where
  spans : List Span
  ordered : Bool := true
  deriving Inhabited, Repr

-- False even for a singleton span beyond the end of every input row.
-- Only a globally empty selection suppresses the records themselves.
def Selection.isEmpty (s : Selection) : Bool := s.spans.isEmpty

-- Selection-side gate: the reader must also have a literal one-byte delimiter.
-- This is decided on the masked request stream, not the final row slices.
def Selection.fastEligible (s : Selection) : Bool := s.ordered

private def limit : Nat := 18446744073709551615

private def digits (cs : List Char) (n : Nat) : Option Nat :=
  match cs with
  | [] => some n
  | c :: rest =>
    if c < '0' || '9' < c then none else
      let next := n * 10 + (c.toNat - '0'.toNat)
      if next > limit then none else digits rest next

private def component (s : String) : Option Nat :=
  let cs := match s.toList with | '+' :: xs => xs | xs => xs
  if cs.isEmpty then none else digits cs 0

private def zeroField := "Fields and positions are numbered from 1: 0"

private def endpoint (s : String) : Except String Nat := do
  let some n := component s | throw ("Failed to parse field: " ++ s)
  if n == 0 then throw zeroField
  return n

private def parseSpan (s : String) (rank : Nat) : Except String Span := do
  if s.startsWith "-" then
    let b ← endpoint (s.drop 1).toString
    return ⟨0, b, rank⟩
  match s.splitOn "-" with
  | [x] =>
    let a ← endpoint x
    return ⟨a-1, a, rank⟩
  | [x, ""] =>
    let a ← endpoint x
    return ⟨a-1, limit, rank⟩
  | [x,y] =>
    let err := "Failed to parse field: " ++ s
    let some a := component x | throw err
    let some b := component y | throw err
    if b < a then throw ("High end of range less than low end of range: " ++ toString a ++ "-" ++ toString b)
    if a == 0 then throw zeroField
    return ⟨a-1,b,rank⟩
  | _ => throw ("Failed to parse field: " ++ s)

private def parseFields : Option String → Except String (List Span)
  | none => .ok []
  | some s => (s.splitOn ",").zipIdx.mapM fun (part, i) => parseSpan part i

def prepare (cfg : Hck.Types.Opts) : Except String Plan := do
  let fields ← parseFields cfg.fields
  let exclude ← parseFields cfg.exclude
  return ⟨fields, exclude, cfg.headers, cfg.exHeaders⟩

private def byStart (xs : List Span) : List Span :=
  xs.mergeSort fun a b =>
    a.lo < b.lo || (a.lo == b.lo && (a.hi < b.hi || (a.hi == b.hi && a.rank <= b.rank)))

-- Compact neighboring input ranges while tracking their output slots. The
-- first slot has no predecessor, so two adjacent slot-zero ranges coalesce.
-- Compare the previous compacted slot with the *original* next slot; only
-- when starting a fresh run do we discount the slots already coalesced.
private def normalize (rs : List Span) : List Span := Id.run do
  let mut rev : List Span := []
  let mut skipped := 0
  for r in byStart rs do
    match rev with
    | prev :: rest =>
      if r.lo <= prev.hi && prev.rank == r.rank - 1 then
        rev := {prev with hi := max prev.hi r.hi} :: rest
        skipped := skipped + 1
      else rev := {r with rank := r.rank - skipped} :: rev
    | [] => rev := [r]
  return rev.reverse

-- A row cursor never goes backwards, even if subtracting a mask from a
-- long interval placed its right fragment ahead of a nested raw request.
private def disjoint (spans : List Span) : List Span := Id.run do
  let mut high := 0
  let mut rev := []
  for r in spans do
    if high < r.hi then
      rev := { r with lo := max high r.lo } :: rev
      high := r.hi
  return rev.reverse

-- Both inputs to subtraction are in physical order. Return unused masks
-- (a mask can reach into the next wanted span) and the reversed output.
private def maskOne (r : Span) (cuts acc : List Span) : List Span × List Span :=
  match cuts with
  | [] => ([], r :: acc)
  | c :: cs =>
    if c.hi <= r.lo then maskOne r cs acc
    else if r.hi <= c.lo then (cuts, r :: acc)
    else
      let acc := if r.lo < c.lo then { r with hi := c.lo } :: acc else acc
      if c.hi < r.hi then maskOne { r with lo := c.hi } cs acc
      else (cuts, acc)

private def subtract (positive cuts : List Span) : List Span :=
  let (_, rev) := positive.foldl (fun (masks, acc) r => maskOne r masks acc) (cuts, [])
  rev.reverse

private def orderedSlots (xs : List Span) : Bool := Id.run do
  let mut k := 0
  for r in xs do
    if r.rank < k then return false
    k := r.rank
  return true

private def hits (hdr : List (Bytes × Nat)) (pred : Bytes → Bool) (rank : Nat) : List Span :=
  hdr.filterMap fun (b, i) =>
    if pred b then some ⟨i, i + 1, rank⟩ else none

private def headerGroups (hdr : List (Bytes × Nat)) :
    List String → List (Bytes → Bool) → Nat → List (String × List Span)
  | [], _, _ => []
  | name :: ns, [], i => (name, []) :: headerGroups hdr ns [] (i + 1)
  | name :: ns, f :: fs, i => (name, hits hdr f i) :: headerGroups hdr ns fs (i + 1)

def columns (p : Plan) (hdr : List Bytes)
    (includePred excludePred : List (Bytes → Bool)) : Except String Selection := do
  let indexed := if p.needsHeader then hdr.zipIdx else []
  let groups := headerGroups indexed p.headers includePred 0
  let included := groups.flatMap Prod.snd
  if !p.headers.isEmpty then
    if included.isEmpty then throw "No headers matched"
    if let some (name, _) := groups.find? (fun g => g.2.isEmpty) then
      throw ("Header not found: " ++ name)
  let excluded := (headerGroups indexed p.exHeaders excludePred 0).flatMap Prod.snd
  -- Each option first constructs its own range table. Joining two tables
  -- normalizes the union, but a lone table is not normalized again.
  let nums := normalize p.fields
  let names := normalize included
  let pos := if nums.isEmpty then
               (if names.isEmpty then [⟨0, limit, 0⟩] else names)
             else if names.isEmpty then nums else normalize (nums ++ names)
  let afterNumeric := subtract pos (normalize p.exclude)
  let headerCuts := normalize excluded
  if afterNumeric.isEmpty && !headerCuts.isEmpty then
    throw "\nthread 'main' panicked at src/lib/field_range.rs:249:44:\ncalled `Option::unwrap()` on a `None` value\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace\n"
  let visible := subtract afterNumeric headerCuts
  return ⟨(disjoint visible).mergeSort (fun a b => a.rank <= b.rank), orderedSlots visible⟩

private def oneSlice (r : Span) (row : List Bytes) : List Bytes :=
  let tail := row.drop r.lo
  if r.hi == limit then tail else tail.take (r.hi - r.lo)

def pick (s : Selection) (row : List Bytes) : List Bytes :=
  match s.spans with
  | [] => []
  | [r] => oneSlice r row
  | rs =>
    let a := row.toArray
    rs.flatMap fun r => (a.extract (min a.size r.lo) (min a.size r.hi)).toList

end Hck.Select
