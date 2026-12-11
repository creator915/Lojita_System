import LojitaCtx.Posix.Types
import Harden.Types
namespace Harden.Special
open LojitaCtx.Posix
open Harden.Types

private def blank (c : Nat) : Bool := c == 32 || c == 9

private def controlByte (c : Nat) : Bool :=
  c == 59 || c == 38 || c == 124 || c == 60 || c == 62 || c == 40 || c == 41

private def separator (c : Nat) : Bool :=
  c ≤ 32 || controlByte c || c == 96 || c == 256

private def spanWithin (d : Input) (pred : Nat → Bool) (p available : Nat) : Nat :=
  let rec walk : Nat → Nat → Nat
    | 0, j => j
    | f+1, j => if pred (atN d j) then walk f (j+1) else j
  walk (min available (d.size - p)) p

private def spanWhile (d : Input) (pred : Nat → Bool) (p : Nat) : Nat := spanWithin d pred p (d.size-p)

-- The tag is quote-removed, not shell-expanded. Keep indexing into the original
-- byte array so neither a quoted tag nor invalid UTF-8 changes source positions.
private structure Tag where
  stop : Nat
  key : Bytes
  closed : Bool

private def readTag (d : Input) (p available : Nat) : Tag :=
  let rec walk : Nat → Nat → Nat → Bytes → Tag
    | 0, j, q, rev => ⟨j, rev.reverse, q == 0⟩
    | f+1, j, q, rev =>
      let c := atN d j
      if c == 256 then ⟨j, rev.reverse, q == 0⟩
      else if q == 0 && c ≤ 32 then ⟨j, rev.reverse, true⟩
      else if q == 0 && (c == 39 || c == 34) then walk f (j+1) c rev
      else if q != 0 && c == q then walk f (j+1) 0 rev
      else if c == 92 && q != 39 then
        let b := atN d (j+1)
        if b == 256 then ⟨d.size, rev.reverse, false⟩
        else if b == 10 then walk f (j+2) q rev
        else if q == 0 || b == 92 || b == 34 then
          walk f (j+2) q (UInt8.ofNat b :: rev)
        else walk f (j+1) q (UInt8.ofNat c :: rev)
      else walk f (j+1) q (UInt8.ofNat c :: rev)
  walk (min available (d.size - p)) p 0 []

private def keyAt (d : Input) : Nat → Bytes → Bool
  | _, [] => true
  | p, b :: bs => atN d p == b.toNat && keyAt d (p+1) bs

-- In the reference language the first literal occurrence of the dequoted key
-- ends the heredoc span; neither line boundaries nor margin are required.
private def tagEnd (d : Input) (key : Bytes) (p : Nat) : Option Nat :=
  let rec walk : Nat → Nat → Option Nat
    | 0, _ => none
    | f+1, j => if keyAt d j key then some (j + key.length) else walk f (j+1)
  walk (d.size - p) p

def here (d : Input) (i : Nat) : Option Parsed :=
  if !startsAt d i "<<" then none
  else if atN d (i+2) == 60 then some (token d .plain i (i+3))
  else
    let sigEnd := if atN d (i+2) == 45 then i+3 else i+2
    let p := spanWithin d (· ≤ 32) sigEnd (i+128-sigEnd)
    let tag := readTag d p (i+128-p)
    if !tag.closed || tag.stop-i ≥ 128 || tag.stop == d.size then some (token d .plain i sigEnd)
    else if tag.key.isEmpty then some (token d .plain i tag.stop)
    else match tagEnd d tag.key tag.stop with
      | some j => some (token d .heredoc i j)
      | none => some ⟨d.size, [seg d .heredoc i d.size], some .eof⟩

private def wordAt (d : Input) (p endByte : Nat) (word : String) : Bool :=
  startsAt d p word && (let b := atN d (p + word.utf8ByteSize); separator b || b == endByte)

-- Reversed output; plain text between active atoms stays a single source slice.
private def pushRun (d : Input) (s : Style) (i j : Nat) (rev : List Piece) : List Piece :=
  if i < j then seg d s i j :: rev else rev

private def pushPieces (rev : List Piece) (ps : List Piece) : List Piece :=
  ps.foldl (fun r p => p :: r) rev

private inductive Zone where
  | values | caseHead | brackets | arith
  deriving BEq

private def ink : Zone → Style
  | .values => .plain
  | .caseHead => .keyword
  | .brackets | .arith => .math

private def atomStart (c : Nat) : Bool :=
  c == 34 || c == 39 || c == 36 || c == 92 || c == 96

private def scan (d : Input) (atom : AtomParser) (z : Zone)
    (endByte start cursor : Nat) (initial : List Piece) : Parsed :=
  let st := ink z
  let rec walk : Nat → Nat → Nat → Nat → List Piece → Parsed
    | 0, j, run, _, rev =>
      ⟨j, (pushRun d st run j rev).reverse, some .eof⟩
    | f+1, j, run, depth, rev =>
      let c := atN d j
      let halt (k : Nat) (err : Option Fault) : Parsed :=
        ⟨k, (pushRun d st run k rev).reverse, err⟩
      if c == 256 then halt j (some .eof)
      else if (z == .arith && c == 41 || z == .brackets && c == 93) && depth ≤ 1 then halt (j+1) none
      else if z == .caseHead && c == 105 && atN d (j+1) == 110 &&
        !(97 ≤ atN d (j-1) && atN d (j-1) ≤ 122) && !(97 ≤ atN d (j+2) && atN d (j+2) ≤ 122) then
        halt (j+2) none
      else if z == .values && (c == 10 || c == 38 || c == 59 || c == 124 || c == endByte) then
        halt j none
      else if c == 35 && (z == .caseHead || z == .values) then
        let k := spanWhile d (fun b => b != 10) j
        walk f k k depth (seg d .comment j k :: pushRun d st run j rev)
      else if atomStart c then
        let r := atom j (z != .values) endByte st
        let rev' := pushPieces (pushRun d st run j rev) r.pieces
        match r.fault with
        | some err => ⟨r.next, rev'.reverse, some err⟩
        | none =>
          if r.next > j then walk f r.next r.next depth rev'
          else walk f (j+1) j depth rev'
      else
        let dep := if z == .arith && c == 40 || z == .brackets && c == 91 then depth+1
                   else if z == .arith && c == 41 || z == .brackets && c == 93 then depth-1 else depth
        walk f (j+1) run dep rev
  walk (d.size - cursor + 1) cursor start 2 initial

-- Only an entire one-element, bare-name iteration list suggests the array
-- interpretation. A comment, glob, second value, braces, subscript, positional
-- parameter, etc., must instead go through ordinary argument parsing.
private def loneVar (d : Input) (v : Nat) : Option (Nat × Nat) :=
  if atN d v == 36 && letter (atN d (v+1)) then
    let k := spanWhile d ident (v+2)
    let t := spanWhile d (· == 32) k
    let c := atN d t
    if c == 10 || c == 59 then some (k,t) else none
  else none

private def forHead (d : Input) (atom : AtomParser) (i kwEnd endByte : Nat) : Parsed :=
  let rec names : Nat → Nat → List Piece → Parsed
    | 0, j, rev => ⟨j,rev.reverse,some .eof⟩
    | f+1, pos, rev =>
      let v := spanWhile d (fun c => c ≤ 32 && c != 10) pos
      let rev := pushRun d .keyword pos v rev
      if v == d.size then ⟨v,rev.reverse,some .eof⟩
      else if startsAt d v "((" then scan d atom .arith endByte v (v+2) rev
      else if letter (atN d v) then
        let k := spanWhile d ident (v+1)
        if k == v+2 && startsAt d v "in" then
          let a := spanWhile d blank k
          match loneVar d a with
          | some (e,t) =>
            let ps := [add .doubleQ "\"",seg d .variable a (a+1),add .variable "{",
              seg d .variable (a+1) e,add .variable "[@]}",add .doubleQ "\""]
            let r := pushPieces (pushRun d .plain v a rev) ps
            ⟨t,(pushRun d .keyword e t r).reverse,none⟩
          | none => scan d atom .values endByte v k rev
        else names f k (pushRun d .lhs v k rev)
      else ⟨v,rev.reverse,none⟩
  names (d.size-i+1) kwEnd [seg d .keyword i kwEnd]

/-- Command-start specializations. For/select leave the header separator for the
    command-list parser. Case leaves everything *after* the header's 'in' for
    the arm parser. The expression forms consume both closing delimiters. -/
def special (d : Input) (atom : AtomParser) (i endByte : Nat) : Option Parsed :=
  let c := atN d i
  if c == 102 && wordAt d i endByte "for" then some (forHead d atom i (i+3) endByte)
  else if c == 115 && wordAt d i endByte "select" then some (forHead d atom i (i+6) endByte)
  else if c == 99 && wordAt d i endByte "case" then
    some (scan d atom .caseHead endByte i (i+4) [])
  else if c == 91 && wordAt d i endByte "[[" then
    some (scan d atom .brackets endByte i (i+2) [])
  else if c == 40 && atN d (i+1) == 40 then
    some (scan d atom .arith endByte i (i+2) [])
  else none

end Harden.Special
