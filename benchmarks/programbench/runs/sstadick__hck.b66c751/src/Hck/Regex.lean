import LojitaCtx.Posix.Types
import Std.Data.HashSet.Basic
import Hck.RegexAst
import Hck.RegexCode
import Hck.RegexParser
namespace Hck.Regex

open LojitaCtx.Posix Hck.RegexAst Hck.RegexCode

abbrev Pattern := Program

def compile (s : String) : Except String Pattern :=
  Hck.RegexParser.parse s >>= compileExpr

abbrev Hay := Array UInt8

def byteAt (bs : Hay) (i : Nat) : Nat :=
  match bs[i]? with | some b => b.toNat | none => 256

-- A Unicode atom consumes exactly one scalar, never a replacement character
-- or a fragment of an ill-formed sequence. Byte-mode atoms use byteAt instead.
def scalarAt (bs : Hay) (i : Nat) : Option (Nat × Nat) :=
  let a := byteAt bs i
  if a < 128 then some (a,i+1) else
  if !between a 0xC2 0xF4 then none else
  let b := byteAt bs (i+1)
  if !between b 0x80 0xBF then none else
  if a < 0xE0 then some ((a-0xC0)*64 + (b-0x80),i+2) else
  let c := byteAt bs (i+2)
  if !between c 0x80 0xBF || (a == 0xE0 && b < 0xA0) || (a == 0xED && b ≥ 0xA0) then none else
  if a < 0xF0 then some (((a-0xE0)*64 + (b-0x80))*64 + (c-0x80),i+3) else
  let d := byteAt bs (i+3)
  if !between d 0x80 0xBF || (a == 0xF0 && b < 0x90) || (a == 0xF4 && b ≥ 0x90) then none
  else some ((((a-0xF0)*64 + (b-0x80))*64 + (c-0x80))*64 + (d-0x80),i+4)

def backScalar (bs : Hay) (i len : Nat) : Option Nat := do
  if i < len then none else
    let (n, j) ← scalarAt bs (i-len)
    if j == i then some n else none

def scalarBefore (bs : Hay) (i : Nat) : Option Nat :=
  if i == 0 then none else
    let b := byteAt bs (i-1)
    if b < 128 then some b else
      (backScalar bs i 2).orElse (fun _ => (backScalar bs i 3).orElse (fun _ => backScalar bs i 4))

def testGuard (bs : Hay) (i : Nat) : Guard → Bool
  | .startText => i == 0
  | .endText => i == bs.size
  | .startLine cr =>
    i == 0 || byteAt bs (i-1) == 10 || (cr && byteAt bs (i-1) == 13 && byteAt bs i != 10)
  | .endLine cr =>
    i == bs.size || (byteAt bs i == 10 && (!cr || i == 0 || byteAt bs (i-1) != 13)) ||
      (cr && byteAt bs i == 13)
  | .word kind uni =>
    let l := if i == 0 then none else if uni then scalarBefore bs i else some (byteAt bs (i-1))
    let r := if i == bs.size then none else if uni then (scalarAt bs i).map Prod.fst else some (byteAt bs i)
    let lw := l.any (wordChar uni)
    let rw := r.any (wordChar uni)
    match kind with
    | .boundary => lw != rw
    | .nonBoundary => lw == rw && (!uni || ((i == 0 || l.isSome) && (i == bs.size || r.isSome)))
    | .startWord => !lw && rw
    | .endWord => lw && !rw
    | .leftHalf => !lw && (!uni || i == 0 || l.isSome)
    | .rightHalf => !rw && (!uni || i == bs.size || r.isSome)

def atomEnd (bs : Hay) (a : Atom) (i : Nat) : Option Nat :=
  let b := byteAt bs i
  if b < 128 || !a.uni then
    if b < 256 && a.chars.mem a.icase a.uni b then some (i+1) else none
  else do
    let (n,j) ← scalarAt bs i
    if a.chars.mem a.icase true n then return j else none

abbrev OffsetPair := Nat × Nat

-- Depth first in split priority order. A (pc, offset) has the same possible
-- suffixes no matter how we got there: mark it once, including on epsilon loops.
-- We only move the candidate left endpoint after its entire stack fails.
def searchVM (p : Pattern) (bs : Hay) :
    Nat → Nat → List OffsetPair → Std.HashSet OffsetPair → Option OffsetPair
  | 0, _, _, _ => none
  | fuel+1, first, [], seen =>
    if first < bs.size then searchVM p bs fuel (first+1) [(p.start,first+1)] seen else none
  | fuel+1, first, st :: tail, seen =>
    if seen.contains st then searchVM p bs fuel first tail seen else
    let seen := seen.insert st
    let (pc,i) := st
    match p.code[pc]? with
    | some .accept => some (first,i)
    | some (.split a b) => searchVM p bs fuel first ((a,i) :: (b,i) :: tail) seen
    | some (.test g k) =>
      if testGuard bs i g then searchVM p bs fuel first ((k,i)::tail) seen
      else searchVM p bs fuel first tail seen
    | some (.read a k) =>
      match atomEnd bs a i with
      | some j => searchVM p bs fuel first ((k,j)::tail) seen
      | none => searchVM p bs fuel first tail seen
    | none => searchVM p bs fuel first tail seen

def countRun (a : Atom) (bs : Hay) : Nat → Nat → Nat → Nat × Nat
  | 0, i, n => (n,i)
  | fuel+1, i, n =>
    match atomEnd bs a i with
    | none => (n,i)
    | some j => countRun a bs fuel j (n+1)

-- Common CLI separators such as \s+, [,:] or \t need no search stack.
def searchRun (a : Atom) (lo : Nat) (hi : Option Nat) (greedy : Bool) (bs : Hay) :
    Nat → Nat → Option OffsetPair
  | 0, _ => none
  | fuel+1, i =>
    let remain := bs.size-i
    let limit := if greedy then min remain (hi.getD remain) else min remain lo
    let (n,j) := countRun a bs limit i 0
    if n ≥ lo then some (i,j) else
      if j == bs.size then none else searchRun a lo hi greedy bs fuel (j+1)

def findFrom (p : Pattern) (bs : Hay) (i : Nat) : Option OffsetPair :=
  if i > bs.size then none else
    let starts := bs.size-i+1
    match p.plan with
    | .emptyMatch => some (i,i)
    | .run a lo hi greedy => searchRun a lo hi greedy bs starts i
    | .general =>
      -- Each new configuration schedules at most two visits. Each possible
      -- start incurs at most one extra root visit and one empty-stack step.
      searchVM p bs (2 * starts * (p.code.size+1) + 1) i [(p.start,i)] {}

def isMatch (p : Pattern) (bs : Bytes) : Bool :=
  (findFrom p bs.toArray 0).isSome

def bytesBetween (arr : Hay) (a b : Nat) : Bytes := (arr.extract a b).toList

def splitLoop (p : Pattern) (bs : Hay) : Nat → Nat → Nat → Bool → List Bytes → List Bytes
  | 0, _, last, _, acc => (bytesBetween bs last bs.size :: acc).reverse
  | fuel+1, i, last, had, acc =>
    match findFrom p bs i with
    | none => (bytesBetween bs last bs.size :: acc).reverse
    | some (a,b) =>
      if a == b && had && b == last then splitLoop p bs fuel (b+1) last true acc
      else
        let next := if a == b then b+1 else b
        splitLoop p bs fuel next b true (bytesBetween bs last a :: acc)

def split (p : Pattern) (bs : Bytes) : List Bytes :=
  let arr := bs.toArray
  splitLoop p arr (arr.size+2) 0 0 false []

end Hck.Regex
