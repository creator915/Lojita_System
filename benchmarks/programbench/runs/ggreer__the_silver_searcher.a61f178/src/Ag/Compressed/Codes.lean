import Ag.Types
namespace Ag.Compressed.Codes

-- Positions in Reader are absolute bit offsets, including the wrapper header.
abbrev Reader (α : Type) := StateT Nat Option α

@[inline] def byteAt (data : ByteArray) (i : Nat) : UInt8 :=
  if h : i < data.size then data[i] else 0

-- Sixteen bits of lookahead can straddle three bytes. Zero extension is only
-- for lookup: a read commits its new offset after checking the real bit end.
private def look (data : ByteArray) (pos : Nat) : Nat :=
  let i := pos >>> 3
  let a := (byteAt data i).toNat
  let b := (byteAt data (i+1)).toNat
  let c := (byteAt data (i+2)).toNat
  (a ||| (b <<< 8) ||| (c <<< 16)) >>> (pos &&& 7)

def bits (data : ByteArray) (n : Nat) : Reader Nat := fun pos => do
  guard (n ≤ 16 && pos+n ≤ data.size*8)
  return ((look data pos) &&& ((1 <<< n)-1), pos+n)

inductive Tree where
  | empty
  | sym (s : Nat)
  | fork (zero one : Tree)
  deriving Inhabited

-- Canonical codewords, unlike integer fields, arrive most significant bit
-- first. Thus insertion descends from the top bit of the canonical number;
-- lookup descends from the first (low) bit of the input window.
private def insertCode (s code : Nat) : Nat → Tree → Option Tree
  | 0, .empty => some (.sym s)
  | 0, _ => none
  | n+1, tree => do
    let (l, r) ← match tree with
      | .fork l r => some (l, r)
      | .empty => some (Tree.empty, Tree.empty)
      | .sym _ => none
    if ((code >>> n) &&& 1) == 0 then
      return .fork (← insertCode s code n l) r
    else
      return .fork l (← insertCode s code n r)

private def walk : Tree → Nat → Nat → Option (Nat × Nat)
  | .empty, _, _ => none
  | .sym s, _, used => some (s, used)
  | .fork l r, w, used =>
    if (w &&& 1) == 0 then walk l (w >>> 1) (used+1)
    else walk r (w >>> 1) (used+1)

def symbol (data : ByteArray) (tree : Tree) : Reader Nat := fun pos => do
  let (s, n) ← walk tree (look data pos) 0
  guard (pos+n ≤ data.size*8)
  return (s, pos+n)

private inductive Alphabet where
  | precode
  | literals
  | distances
  deriving BEq

private def build (width : Nat) (kind : Alphabet) (lens : Array Nat) : Option Tree := do
  let mut count := Array.replicate (width+1) 0
  let mut used := 0
  for n in lens do
    if n != 0 then
      guard (n ≤ width)
      count := count.set! n (count[n]! + 1)
      used := used + 1
  if used == 0 then
    guard (kind == .distances)
    return .empty
  let mut next := Array.replicate (width+1) 0
  let mut first := 0
  for n in [1:width+1] do
    first := (first + count[n-1]!) * 2
    guard (first + count[n]! ≤ (1 <<< n))
    next := next.set! n first
  -- Only literal/distance alphabets allow a single one-bit code.
  guard (first + count[width]! == (1 <<< width) ||
    (kind != .precode && used == 1 && count[1]! == 1))
  let mut tree := Tree.empty
  for i in [:lens.size] do
    let n := lens[i]!
    if n != 0 then
      let code := next[n]!
      next := next.set! n (code+1)
      tree ← insertCode i code n tree
  return tree

def fixed : Option (Tree × Tree) := do
  let ll := (Array.range 288).map fun i =>
    if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8
  return (← build 15 .literals ll, ← build 15 .distances (Array.replicate 32 5))

private def order : Array Nat := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]

private def lengths (data : ByteArray) (precode : Tree) (total : Nat) :
    Nat → Array Nat → Reader (Array Nat)
  | fuel, acc => do
    if acc.size == total then return acc
    match fuel with
    | 0 => failure
    | k+1 =>
      let s ← symbol data precode
      let (v, reps) ← match s with
        | 16 => do
          let some prev := acc.back? | failure
          pure (prev, (← bits data 2) + 3)
        | 17 => do pure (0, (← bits data 3) + 3)
        | 18 => do pure (0, (← bits data 7) + 11)
        | n => do
          guard (n < 16)
          pure (n, 1)
      guard (acc.size + reps ≤ total)
      lengths data precode total k (acc ++ Array.replicate reps v)

def dynamic (data : ByteArray) : Reader (Tree × Tree) := do
  let nl := (← bits data 5) + 257
  let nd := (← bits data 5) + 1
  let nm := (← bits data 4) + 4
  guard (nl ≤ 286)
  let mut lens := Array.replicate 19 0
  for i in [:nm] do
    lens := lens.set! order[i]! (← bits data 3)
  let precode ← build 7 .precode lens
  let seq ← lengths data precode (nl+nd) (nl+nd) #[]
  guard (seq[256]! != 0)
  let lit ← build 15 .literals (seq.extract 0 nl)
  let dist ← build 15 .distances (seq.extract nl (nl+nd))
  return (lit, dist)

end Ag.Compressed.Codes

