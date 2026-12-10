import Grex.Types
import Grex.TokenUnicode
import Std.Data.HashSet
namespace Grex.Match

open Grex.Types

private def tab (n : Nat) (f : Nat → α) : Array α :=
  Array.ofFn fun i : Fin n => f i.val

-- Matcher positions index Unicode scalar values, not bytes of multibyte characters.
private inductive Input where
  | ascii (bs : ByteArray)
  | wide (cs : Array Char)

private def Input.ofString (s : String) : Input :=
  if s.utf8ByteSize == s.length then .ascii s.toUTF8 else .wide s.toList.toArray

private def Input.size : Input → Nat
  | .ascii bs => bs.size
  | .wide cs => cs.size

private def Input.atChar : Input → Nat → Char
  | .ascii bs, i => Char.ofNat (bs[i]?.getD 0).toNat
  | .wide cs, i => cs[i]?.getD default

private def asciiKinds :=
  tab 128 fun i => TokenUnicode.lexKind (TokenUnicode.flags (Char.ofNat i))

private def kind (c : Char) :=
  if c.toNat < 128 then asciiKinds[c.toNat]?.getD .other
  else TokenUnicode.lexKind (TokenUnicode.flags c)

private def shorthand (letter c : Char) : Bool :=
  let k := kind c
  match letter with
  | 'd' => k == .digit
  | 'D' => k != .digit
  | 's' => k == .space
  | 'S' => k != .space
  | 'w' => k == .word || k == .digit
  | 'W' => k != .word && k != .digit
  | _ => false

private def broadSpace (cfg : Config) (c : Char) : Bool :=
  cfg.verbose && !cfg.escape && c.toNat ≥ 128 && kind c == .space

-- Tables are continuations indexed by the next input position. For the outer
-- regex a result is 0 (failure) or end+1, and choice takes the first success.
-- For the body of a repetition we need all distinct ends, in priority order.
private structure Choice (α : Type) where
  miss : α
  alt : α → α → α
  follow : List Nat → Array α → α

private def firstEnd (js : List Nat) (k : Array Nat) : Nat :=
  match js with
  | [] => 0
  | i :: is =>
    let x := k[i]?.getD 0
    if x == 0 then firstEnd is k else x

private def best : Choice Nat :=
  ⟨0, fun x y => if x == 0 then y else x, firstEnd⟩

private def collectEnds (js : List Nat) (k : Array (List Nat)) : List Nat := Id.run do
  match js with
  | [] => return []
  | [j] => return k[j]?.getD []
  | _ =>
    let mut seen : Std.HashSet Nat := {}
    let mut out := #[]
    for j in js do
      for e in k[j]?.getD [] do
        if !seen.contains e then
          seen := seen.insert e
          out := out.push e
    return out.toList

private def ranked : Choice (List Nat) where
  miss := []
  alt xs ys := match xs, ys with
    | [], _ => ys
    | _, [] => xs
    | _, [y] => if xs.contains y then xs else xs ++ [y]
    | _, _ =>
      let seen := Std.HashSet.ofList xs
      xs ++ ys.filter fun y => !seen.contains y
  follow := collectEnds

private def charStep (v : Input) (o : Choice α) (k : Array α) (p : Char → Bool) : Array α :=
  tab (v.size+1) fun i =>
    if i < v.size && p (v.atChar i) then k[i+1]?.getD o.miss else o.miss

private def bytesAt (text pat : ByteArray) (i : Nat) : Bool := Id.run do
  for j in [:pat.size] do
    if text[i+j]?.getD 0 != pat[j]?.getD 0 then return false
  return true

private def charsAt (text : Input) (i : Nat) : List (Char × Bool) → Bool
  | [] => true
  | (p, ws) :: ps =>
    let c := text.atChar i
    (c == p || (ws && kind c == .space)) && charsAt text (i+1) ps

private def literal (cfg : Config) (v : Input) (s : String) (o : Choice α) (k : Array α) :
    Array α := Id.run do
  if s.isEmpty then return k
  let n := s.length
  if n > v.size then return Array.replicate (v.size+1) o.miss
  if let .ascii text := v then
    if s.utf8ByteSize == n then
      let pat := s.toUTF8
      if n == 1 then
        let b := pat[0]?.getD 0
        return tab (v.size+1) fun i =>
          if text[i]? == some b then k[i+1]?.getD o.miss else o.miss
      return tab (v.size+1) fun i =>
        if i+n ≤ text.size && bytesAt text pat i then k[i+n]?.getD o.miss else o.miss
  let pat := s.toList.map fun c => (c, broadSpace cfg c)
  return tab (v.size+1) fun i =>
    if i+n ≤ v.size && charsAt v i pat then k[i+n]?.getD o.miss else o.miss

private def charset (cfg : Config) (v : Input) (cs : List Char) (k : Array Nat) : Array Nat :=
  let ws := cs.any (broadSpace cfg)
  match v with
  | .ascii _ =>
    let mask := cs.foldl (fun m c => if c.toNat < 128 then m ||| (1 <<< c.toNat) else m) (0 : Nat)
    charStep v best k fun c => mask.testBit c.toNat || (ws && kind c == .space)
  | .wide _ =>
    let set := Std.HashSet.ofList cs
    charStep v best k fun c => set.contains c || (ws && kind c == .space)

private def iter [BEq α] (n : Nat) (t : Array α) (f : Array α → Array α) : Array α := Id.run do
  let mut a := t
  for _ in [:n] do
    let b := f a
    if a == b then break
    a := b
  return a

-- If the body has at most one end per start, exact powers are partial
-- functions. Binary lifting also handles the greedy interval in logarithmically
-- many passes: 'shorter' ranks powers d-1 .. 0 for the current block size d.
private def detRep (o : Choice α) (h : Array Nat) (lo hi : Nat) (k : Array α) : Array α := Id.run do
  let jump (p : Array Nat) (a : Array α) := p.map fun j => a[j]?.getD o.miss
  let square (p : Array Nat) := p.map fun j => p[j]?.getD p.size
  let mut a := k
  let mut shorter := k
  let mut pow := h
  let mut n := hi - lo
  for _ in [:n.log2+1] do
    if n == 0 then break
    if n % 2 == 1 then a := (jump pow a).zipWith o.alt shorter
    n := n / 2
    if n > 0 then
      shorter := (jump pow shorter).zipWith o.alt shorter
      pow := square pow
  pow := h
  n := lo
  for _ in [:n.log2+1] do
    if n == 0 then break
    if n % 2 == 1 then a := jump pow a
    n := n / 2
    if n > 0 then pow := square pow
  return a

private def piece (cfg : Config) (v : Input) (p : Piece) {α : Type} [BEq α]
    (o : Choice α) (k : Array α) : Array α :=
  match p with
  | .lit s => literal cfg v s o k
  | .cls c => charStep v o k (shorthand c)
  | .cluster body => piece cfg v body o k
  | .cat a b => piece cfg v a o (piece cfg v b o k)
  | .rep body lo hi =>
    if lo > hi then Array.replicate (v.size+1) o.miss
    else if hi == 0 then k
    else if hi == 1 then
      let t := piece cfg v body o k
      if lo == 0 then t.zipWith o.alt k else t
    else
      let rows := piece cfg v body ranked (tab (v.size+1) fun i => [i])
      if rows.all (fun js => js.tail.isEmpty) then
        detRep o (rows.map fun js => js.head?.getD rows.size) lo hi k
      else
        let step (a : Array α) := rows.map fun js => o.follow js a
        -- Try another copy before the stop branch, keeping the body order.
        let opt := iter (hi-lo) k fun a => (step a).zipWith o.alt k
        iter lo opt step
  termination_by structural p

private def run (cfg : Config) (v : Input) (r : Regex) (k : Array Nat) : Array Nat :=
  match r with
  | .eps => k
  | .atom p => piece cfg v p best k
  | .chars cs => charset cfg v cs k
  | .seq a b => run cfg v a (run cfg v b k)
  | .alt a b => (run cfg v a k).zipWith best.alt (run cfg v b k)
  | .opt a => (run cfg v a k).zipWith best.alt k
  | .word ps => ps.reverse.foldl (fun t p => piece cfg v p best t) k
  | .wrap a => run cfg v a k

private def rawPiece (p : Piece) (tail : List String) : Option (List String) :=
  match p with
  | .lit s => some (s :: tail)
  | .cat a b => (rawPiece b tail).bind (rawPiece a)
  | _ => none

private def raw (r : Regex) (tail : List String) : Option (List String) :=
  match r with
  | .eps => some tail
  | .atom p => rawPiece p tail
  | .seq a b => (raw b tail).bind (raw a)
  | .word ps => ps.reverse.foldlM (fun acc p => rawPiece p acc) tail
  | .wrap a => raw a tail
  | _ => none

-- Linear exact-literal search over UTF-8. A nonempty UTF-8 needle cannot
-- begin inside a scalar; resetting at a hit discards overlapping starts.
private def advance (pat : ByteArray) (border : Array Nat) (b : UInt8) (j : Nat) : Nat :=
  let rec go (j fuel : Nat) : Nat :=
    if pat[j]?.getD 0 == b then j+1 else
    match j, fuel with
    | k+1, f+1 => go (border[k]?.getD 0) f
    | _, _ => 0
  go j j

private def literalOnce (s needle : String) : Bool := Id.run do
  if needle.isEmpty then return s.isEmpty
  if needle.utf8ByteSize ≥ s.utf8ByteSize then return needle == s
  let pat := needle.toUTF8
  let mut border := #[0]
  let mut j := 0
  for i in [1:pat.size] do
    j := advance pat border (pat[i]?.getD 0) j
    border := border.push j
  let mut seen := false
  j := 0
  for b in s.toUTF8 do
    j := advance pat border b j
    if j == pat.size then
      if seen then return false
      seen := true
      j := 0
  return seen

/-- Exactly one leftmost-first, non-overlapping find of the unanchored AST.
    Text and literals are already case-normalized by the caller. -/
def oneMatch (cfg : Config) (r : Regex) (s : String) : Bool := Id.run do
  if let some lits := raw r [] then
    let needle := String.join lits
    if !cfg.verbose || needle.utf8ByteSize == needle.length || !needle.toList.any (broadSpace cfg) then
      return literalOnce s needle
  let v := Input.ofString s
  let ends := run cfg v r (tab (v.size+1) fun i => i+1)
  let mut prev : Option Nat := none
  for i in [:ends.size] do
    let x := ends[i]?.getD 0
    if x != 0 then
      match prev with
      | none => prev := some (x-1)
      | some e =>
        -- A new find can start AT the previous end, but if it also ends
        -- there Rust's find iterator suppresses it and advances one scalar.
        if i ≥ e && x != e+1 then return false
  return prev.isSome

end Grex.Match
