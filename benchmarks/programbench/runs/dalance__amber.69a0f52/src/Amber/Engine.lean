import Amber.Pattern
import Amber.Types
import LojitaCtx.Posix.Types
namespace Amber.Engine

open Amber.Pattern Amber.Types LojitaCtx.Posix

-- Replacement pieces are resolved once, not re-parsed at every hit.
private inductive Piece where
  | lit (bs : Bytes)
  | whole
  | cap (slot : Nat)

private def nameByte (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || b == 95

private def takeRef (afterDollar : Bytes) : Option (String × Bytes) := do
  match afterDollar with
  | 123 :: more =>
    let (id, rest) := more.span (· != 125)
    let _ :: tl := rest | none
    let name ← String.fromUTF8? id.toByteArray
    return (name, tl)
  | _ =>
    let (id, tl) := afterDollar.span nameByte
    if id.isEmpty then none
    else
      let name ← String.fromUTF8? id.toByteArray
      return (name, tl)

private def groupNum (names : List (String × Nat)) (name : String) : Option Nat :=
  match name.toNat? with
  | some n => some n
  | none => (names.find? fun p => p.1 == name).map Prod.snd

private def flushLit (rev : Bytes) (out : List Piece) : List Piece :=
  if rev.isEmpty then out else .lit rev.reverse :: out

private def rawPieces (rep : Bytes) (names : List (String × Nat)) : List Piece :=
  if !rep.contains 36 then [.lit rep] else walk rep.length rep [] []
where
  walk : Nat → Bytes → Bytes → List Piece → List Piece
    | 0, _, lit, acc => (flushLit lit acc).reverse
    | _ + 1, [], lit, acc => (flushLit lit acc).reverse
    | n + 1, 36 :: 36 :: tail, lit, acc => walk n tail (36 :: lit) acc
    | n + 1, 36 :: tail, lit, acc =>
      match takeRef tail with
      | none => walk n tail (36 :: lit) acc
      | some (name, rest) =>
        match groupNum names name with
        | none => walk n rest lit acc
        | some g =>
          let piece := if g == 0 then Piece.whole else Piece.cap g
          walk n rest [] (piece :: flushLit lit acc)
    | n + 1, x :: tail, lit, acc => walk n tail (x :: lit) acc

-- Assign two contiguous registers only to group ids used in the replacement.
private def slotOf (ids : List Nat) (id : Nat) : Option Nat := go ids 0
where
  go : List Nat → Nat → Option Nat
    | [], _ => none
    | n :: rest, i => if n == id then some i else go rest (i + 2)

private structure Template where
  ids : List Nat
  pieces : List Piece

private def template (rep : Bytes) (names : List (String × Nat)) : Template := Id.run do
  let raw := rawPieces rep names
  let ids := raw.foldl (fun ids p => match p with
    | .cap g => if ids.contains g then ids else g :: ids
    | _ => ids) ([] : List Nat)
  let pieces := raw.map fun p => match p with
    | .cap g => .cap ((slotOf ids g).getD 0)
    | _ => p
  return ⟨ids, pieces⟩

private inductive Op where
  | done
  | dead
  | eat (p : Char → Bool) (next : Nat)
  | look (p : Option Char → Option Char → Bool) (next : Nat)
  | save (slot next : Nat)
  | fork (first second : Nat)
  deriving Inhabited

private abbrev Code := Array Op
private abbrev Builder := Nat → Code → Nat × Code

private def emit (op : Op) (ops : Code) : Nat × Code :=
  (ops.size, ops.push op)

private def choice (greedy : Bool) (more stop : Nat) : Op :=
  if greedy then .fork more stop else .fork stop more

private def copies (one : Builder) : Nat → Builder
  | 0, k, ops => (k, ops)
  | n + 1, k, ops =>
    let (head, ops) := one k ops
    copies one n head ops

private def optionals (one : Builder) (greedy : Bool) (stop : Nat) : Nat → Builder
  | 0, k, ops => (k, ops)
  | n + 1, k, ops =>
    let (head, ops) := one k ops
    let (pc, ops) := emit (choice greedy head stop) ops
    optionals one greedy stop n pc ops

private def minWidth : Expr → Nat
  | .empty | .anchor _ => 0
  | .atom _ => 1
  | .seq a b => minWidth a + minWidth b
  | .alt a b => min (minWidth a) (minWidth b)
  | .group _ a => minWidth a
  | .repeat a m _ _ => m * minWidth a

private def zeroOnly : Expr → Bool
  | .empty | .anchor _ => true
  | .atom _ => false
  | .seq a b | .alt a b => zeroOnly a && zeroOnly b
  | .group _ a => zeroOnly a
  | .repeat a _ mx _ => mx == some 0 || zeroOnly a

-- Build backwards: k is the already compiled continuation. 0 and 1 are the
-- distinguished accepting and dead states. 'limit' is the haystack byte size.
private def build (ids : List Nat) (limit : Nat) : Expr → Builder
  | .empty, k, ops => (k, ops)
  | .atom f, k, ops => emit (.eat f k) ops
  | .anchor f, k, ops => emit (.look f k) ops
  | .seq a b, k, ops =>
    let (pc, ops) := build ids limit b k ops
    build ids limit a pc ops
  | .alt a b, k, ops =>
    let (bp, ops) := build ids limit b k ops
    let (ap, ops) := build ids limit a k ops
    emit (.fork ap bp) ops
  | .group g a, k, ops =>
    match slotOf ids g with
    | none => build ids limit a k ops
    | some slot =>
      let (post, ops) := emit (.save (slot + 1) k) ops
      let (body, ops) := build ids limit a post ops
      emit (.save slot body) ops
  | .repeat a m mx greedy, k, ops =>
    let one := build ids limit a
    let w := minWidth a
    if mx.any (· < m) || m * w > limit then (1, ops)
    else if mx == some 0 || w > limit then (k, ops)
    else if w == 0 && zeroOnly a then
      -- Repeating a pure assertion at one position cannot change its result.
      -- Any capture writes on its preferred path just reassign that offset.
      let (body, ops) := one k ops
      if m == 0 then emit (choice greedy body k) ops else (body, ops)
    else if mx.any (fun n => w == 0 || n < limit / w) then
      let (tailPc, ops) := optionals one greedy k (mx.getD m - m) k ops
      copies one m tailPc ops
    else
      -- When w > 0, an upper bound >= limit / w cannot rule out any run.
      -- Use the same small loop as for an unbounded repeat.
      -- A* is (A+)? with a distinct entry split. This matters when A can
      -- be empty: its preferred empty path gets a chance to save captures.
      let loopPc := ops.size
      let (body, ops) := one loopPc (ops.push .dead)
      let ops := ops.setIfInBounds loopPc (choice greedy body k)
      if m == 0 then emit (choice greedy body k) ops
      else copies one (m - 1) body ops

private def charAt (s : String) (off : Nat) : Option Char :=
  if off < s.utf8ByteSize then some ((⟨off⟩ : String.Pos.Raw).get s) else none

private structure Machine where
  entry : Nat
  code : Code
  zeros : Array Nat

private structure Thread where
  pc : Nat
  start : Nat
  regs : Array Nat

private structure Win where
  lo : Nat
  hi : Nat
  beforeHi : Option Char
  regs : Array Nat

private structure Step where
  nextRev : List Thread
  win : Option Win
  seen : Array Nat

-- Visit epsilon transitions in priority order. At a fixed position, later
-- threads at the same pc have identical possible futures and lose all ties.
-- Once a thread accepts, only consuming threads already in 'nextRev' can
-- supersede it. Registers are thread-local; predicates never inspect them.
private def settle (code : Code) (tick off : Nat) (prev cur : Option Char) :
    Nat → List Thread → List Thread → Option Win → Array Nat → Step
  | 0, _, next, win, seen => ⟨next, win, seen⟩
  | _ + 1, [], next, win, seen => ⟨next, win, seen⟩
  | n + 1, t :: todo, next, win, seen =>
    if seen[t.pc]?.getD 0 == tick then
      settle code tick off prev cur n todo next win seen
    else
      let seen := seen.setIfInBounds t.pc tick
      match code[t.pc]?.getD .dead with
      | .done => ⟨next, some ⟨t.start, off, prev, t.regs⟩, seen⟩
      | .dead => settle code tick off prev cur n todo next win seen
      | .eat p k =>
        let next := if cur.any p then { t with pc := k } :: next else next
        settle code tick off prev cur n todo next win seen
      | .look p k =>
        let todo := if p prev cur then { t with pc := k } :: todo else todo
        settle code tick off prev cur n todo next win seen
      | .save slot k =>
        let t := { t with pc := k, regs := t.regs.setIfInBounds slot off }
        settle code tick off prev cur n (t :: todo) next win seen
      | .fork a b =>
        settle code tick off prev cur n ({ t with pc := a } :: { t with pc := b } :: todo)
          next win seen

private structure SearchResult where
  win : Option Win
  tick : Nat
  seen : Array Nat

-- The bound for one closure is not a match/backtracking cutoff. There are at
-- most code.size prior consuming threads plus one fresh start; each distinct
-- instruction contributes at most two additional work items in this tick.
private def search (s : String) (vm : Machine) :
    Nat → Nat → Option Char → List Thread → Option Win → Nat → Array Nat → SearchResult
  | 0, _, _, _, win, tick, seen => ⟨win, tick, seen⟩
  | fuel + 1, off, prev, rev, win, tick, seen =>
    let cur := charAt s off
    let fresh := if win.isNone then [⟨vm.entry, off, vm.zeros⟩] else []
    let work := rev.reverseAux fresh
    let st := settle vm.code tick off prev cur (3 * vm.code.size + 2) work [] win seen
    let tick := tick + 1
    match cur with
    | none => ⟨st.win, tick, st.seen⟩
    | some c =>
      if st.nextRev.isEmpty && st.win.isSome then ⟨st.win, tick, st.seen⟩
      else search s vm fuel (off + c.utf8Size) (some c) st.nextRev st.win tick st.seen

private def expand (pieces : List Piece) (source : ByteArray) (m : Win) : Bytes :=
  match pieces with
  | [p] => value p
  | _ => pieces.flatMap value
where
  value : Piece → Bytes
    | .lit bs => bs
    | .whole => (source.extract m.lo m.hi).data.toList
    | .cap k => (source.extract (m.regs[k]?.getD 0) (m.regs[k + 1]?.getD 0)).data.toList

private def iterate (s : String) (source : ByteArray) (vm : Machine) (pieces : List Piece) :
    Nat → Nat → Option Char → Bool → List Hit → Nat → Array Nat → List Hit
  | 0, _, _, _, acc, _, _ => acc.reverse
  | fuel + 1, off, prev, suppress, acc, tick, seen =>
    let r := search s vm (source.size - off + 1) off prev [] none tick seen
    match r.win with
    | none => acc.reverse
    | some m =>
      let empty := m.hi == m.lo
      let acc := if suppress && empty && m.hi == off then acc
        else ⟨m.lo, m.hi, expand pieces source m⟩ :: acc
      if m.hi == source.size then acc.reverse
      else if empty then
        match charAt s m.hi with
        | none => acc.reverse
        | some c => iterate s source vm pieces fuel (m.hi + c.utf8Size) (some c) false
            acc r.tick r.seen
      else iterate s source vm pieces fuel m.hi m.beforeHi true acc r.tick r.seen

/-- Non-overlapping leftmost-first matches. Offsets, registers and replacement
slices are byte-based; consuming transitions step by one Unicode scalar. -/
def «matches» (pat : Parsed) (rep data : Bytes) : List Hit :=
  if data.isEmpty then [] else
    let source := data.toByteArray
    match String.fromUTF8? source with
    | none => []
    | some s =>
      let t := template rep pat.names
      let (entry, code) := build t.ids source.size pat.expr 0 #[.done, .dead]
      let vm : Machine := ⟨entry, code, Array.replicate (2 * t.ids.length) 0⟩
      iterate s source vm t.pieces (source.size + 1) 0 none false [] 1 (Array.replicate code.size 0)

end Amber.Engine
