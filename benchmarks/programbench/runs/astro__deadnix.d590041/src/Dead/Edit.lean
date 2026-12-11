import Dead.Types
import Std.Data.HashMap.Basic
namespace Dead.Edit

open Dead.Types

/-- Some reference edits overlap (two adjacent pattern fields sharing the last
    comma). The reference leaves the input file untouched in that case. -/
inductive EditError where
  | overlap (cursor nextStart : Nat)
  | missingBody
  deriving Inhabited, Repr, BEq

private structure Change where
  lo : Nat
  hi : Nat
  underscore : Bool := false
  deriving Inhabited

private structure Move where
  lo : Nat
  hi : Nat
  newLo : Nat
  newHi : Nat
  deriving Inhabited

private structure Written where
  bytes : ByteArray
  moves : Array Move

/-- Search a sorted array by a monotone index predicate. -/
private def lowerAux (left : Nat → Bool) (lo hi : Nat) : Nat → Nat
  | 0 => lo
  | k+1 =>
    if lo < hi then
      let m := (lo + hi) / 2
      if left m then lowerAux left (m+1) hi k else lowerAux left lo m k
    else lo

private def lower (size : Nat) (left : Nat → Bool) : Nat :=
  lowerAux left 0 size (size+1)

private def movePos (a : Array Move) (p : Nat) : Nat :=
  let i := lower a.size fun j => a[j]!.hi <= p
  match a[i]? with
  | some m =>
    if m.lo <= p then m.newLo else m.newLo - (m.lo - p)
  | none =>
    match a.back? with
    | some m => m.newHi + (p - m.hi)
    | none => p

private def render (src : ByteArray) (changes : List Change) : Except EditError Written := do
  if changes.isEmpty then return ⟨src, #[]⟩
  let ordered := changes.mergeSort fun a b =>
    a.lo < b.lo || (a.lo == b.lo && a.hi >= b.hi)
  let mut dst := ByteArray.empty
  let mut off := 0
  let mut moves : Array Move := #[]
  for c in ordered do
    if c.lo < c.hi && c.hi <= src.size then
      if c.lo < off then
        if c.hi > off then throw (.overlap off c.lo)
      else
        dst := dst ++ src.extract off c.lo
        let start := dst.size
        if c.underscore then dst := dst.push 95 ++ src.extract c.lo c.hi
        moves := moves.push ⟨c.lo, c.hi, start, dst.size⟩
        off := c.hi
  return ⟨dst ++ src.extract off src.size, moves⟩

private def lineEnd (b : ByteArray) (pos : Nat) : Nat → Nat
  | 0 => pos
  | k+1 => if b[pos]! == 10 then pos else lineEnd b (pos+1) k

private def blockEnd (b : ByteArray) (pos : Nat) : Nat → Nat
  | 0 => pos
  | k+1 =>
    if k > 0 && b[pos]! == 42 && b[pos+1]! == 47 then pos+2
    else blockEnd b (pos+1) k

/-- Between significant tokens every byte belongs to whitespace or a comment.
    Find the end of the last comment and the beginning of the first. Looking
    through LF for a line comment matters: spaces and CR before that LF are
    part of the comment, *not* trimmable whitespace. -/
private def gap (b : ByteArray) (stop : Nat) (pos last : Nat) (first : Option Nat) :
    Nat → Nat × Option Nat
  | 0 => (last, first)
  | k+1 =>
    if pos >= stop then (last, first)
    else if b[pos]! == 35 then
      let e := lineEnd b (pos+1) (b.size - (pos+1))
      gap b stop e e (some (first.getD pos)) k
    else if pos+1 < b.size && b[pos]! == 47 && b[pos+1]! == 42 then
      let e := blockEnd b (pos+2) (b.size - (pos+2))
      gap b stop e e (some (first.getD pos)) k
    else gap b stop (pos+1) last first k

private structure Item where
  orig : Tok
  lo : Nat
  hi : Nat
  before : Nat
  afterPrev : Nat
  deriving Inhabited

private structure Layout where
  items : Array Item
  bytes : ByteArray

private def layout (b : ByteArray) (ts : Array Tok) (move : Nat → Nat) : Layout := Id.run do
  let mut items : Array Item := #[]
  let mut pos := 0
  let mut last := 0
  let mut first : Option Nat := none
  for t in ts do
    let s := move t.start
    let e := move t.stop
    if s < e && e <= b.size && pos <= s then
      let (l, f) := gap b s pos last first (s-pos)
      if l <= s then
        items := items.push ⟨t, s, e, l, f.getD s⟩
        pos := e
        last := e
        first := none
      else
        -- A line comment now covers this token after deleting a newline.
        pos := l
        last := l
        first := f
  return ⟨items, b⟩

private def Layout.idx (l : Layout) (start : Nat) : Nat :=
  lower l.items.size fun i => l.items[i]!.orig.start < start

private def Layout.item? (l : Layout) (start : Nat) : Option Item := do
  let t ← l.items[l.idx start]?
  if t.orig.start == start then some t else none

private def Layout.prev? (l : Layout) (i : Nat) : Option Item :=
  if i == 0 then none else l.items[i-1]?

private abbrev Marks := Std.HashMap Nat Nat

private def marks (fs : List Finding) : Marks :=
  fs.foldl (fun m f =>
    if f.msg.startsWith "Unused " || f.msg.startsWith "Used " then m.insert f.start f.stop else m) {}

private def marked (m : Marks) (t : Tok) : Bool := m[t.start]? == some t.stop

private def beforeTok (l : Layout) (t : Tok) : Nat :=
  ((l.item? t.start).map Item.before).getD t.start

private def fieldChange (l : Layout) (t : Tok) (stop : Nat) : Change := Id.run do
  let i := l.idx t.start
  let lo := beforeTok l t
  if let some next := l.items[l.idx stop]? then
    if next.before == stop then
      if next.orig.val == "," then return ⟨lo, next.hi, false⟩
      if next.orig.val == "}" then
        if let some prev := l.prev? i then
          if prev.orig.val == "," && prev.hi == lo then
            return ⟨prev.lo, stop, false⟩
  return ⟨lo, stop, false⟩

private def aliasChange (l : Layout) (t : Tok) : Change := Id.run do
  let i := l.idx t.start
  if let some p := l.prev? i then
    if p.orig.val == "@" then return ⟨p.before, t.stop, false⟩
  if let some a := l.items[i+1]? then
    if a.orig.val == "@" then
      let e := ((l.items[i+2]?).map Item.afterPrev).getD a.hi
      return ⟨t.start, e, false⟩
  return ⟨t.start, t.stop, false⟩

-- A removed binding/default owns its whole subtree: do not emit its nested
-- edits. In an inherit, however, only individual names are first-pass edits.
mutual
private def collect (l : Layout) (m : Marks) (parent : Tag) (acc : List Change) :
    Node → List Change
  | .mk tag t stop cs =>
    if marked m t then
      match tag with
      | .bind => ⟨beforeTok l t, stop, false⟩ :: acc
      | .arg => ⟨t.start, t.stop, true⟩ :: acc
      | .alias => aliasChange l t :: acc
      | .field => fieldChange l t stop :: acc
      | .attr =>
        if parent == .inheritB then ⟨beforeTok l t, stop, false⟩ :: acc
        else collectList l m tag acc cs
      | _ => collectList l m tag acc cs
    else collectList l m tag acc cs

private def collectList (l : Layout) (m : Marks) (parent : Tag) (acc : List Change) :
    List Node → List Change
  | [] => acc
  | c :: cs => collectList l m parent (collect l m parent acc c) cs
end

private def identByte (c : UInt8) : Bool :=
  (65 <= c && c <= 90) || (97 <= c && c <= 122) || (48 <= c && c <= 57) ||
  c == 95 || c == 39 || c == 45

private def separate (l : Layout) (t : Item) : Bool :=
  !(t.lo > 0 && identByte l.bytes[t.lo-1]!) &&
  !(t.hi < l.bytes.size && identByte l.bytes[t.hi]!)

private def hasItems (l : Layout) (n : Node) : Bool :=
  match l.items[l.idx n.tok.start]? with
  | some t => t.orig.start < n.stop
  | none => false

private def nameless (l : Layout) (cs : List Node) : Bool :=
  cs.all fun c => c.tag == .fromExpr || !hasItems l c

private def inheritChange (l : Layout) (tok : Tok) (stop : Nat)
    (cs : List Node) : Option Change := do
  let kw ← l.item? tok.start
  let semi ← l.prev? (l.idx stop)
  if kw.orig.val == "inherit" && separate l kw && semi.orig.val == ";" &&
      semi.orig.stop == stop && nameless l cs then
    return ⟨kw.before, semi.hi, false⟩
  else none

private def gone (l : Layout) (n : Node) : Bool :=
  !hasItems l n || (n.tag == .inheritB &&
    (inheritChange l n.tok n.stop n.children).isSome)

/-- Structural cleanup is intentionally *after* the first splices. For example
    deleting the binding in `let a=1;in 3` produces the identifier `letin`,
    not an empty let. Old byte coordinates locate nodes; Item.lo/hi/before all
    refer to the resulting, already spliced text. -/
private def letChange (l : Layout) (t : Tok) (stop : Nat) (cs : List Node) :
    Except EditError (Option Change) := do
  let some kw := l.item? t.start | return none
  if kw.orig.val != "let" || !separate l kw then return none
  let bs := cs.dropLast
  let afterBs := (bs.getLast?.map Node.stop).getD t.stop
  let i := l.idx afterBs
  let inTok := l.items[i]?
  if bs.all (gone l) then
    if let some k := inTok then
      if k.orig.start < stop && k.orig.val == "in" && separate l k then
        if let some b := l.items[i+1]? then
          if b.orig.start < stop then return some ⟨kw.lo, b.lo, false⟩
        throw .missingBody
    -- The last binding's removal can let a preceding # comment absorb both
    -- `in` and the body. No expression exists to substitute for this let.
    let next := l.items[l.idx t.stop]?
    if !((next.map fun k => decide (k.orig.start < stop)).getD false) then
      throw .missingBody
  else if inTok.isNone &&
      bs.all (fun b => gone l b || (b.tag == .inheritB && nameless l b.children)) then
    throw .missingBody
  return none

/-- A removed separator can turn a let keyword into a longer identifier. In
    that case the old binding's LHS may still parse as a selection/application,
    but the old RHS and subsequent bindings do not belong to that expression.
    Likewise a bare let/if/with/assert is not an application argument. -/
private def childLimit (l : Layout) (kw : Tok) (cs : List Node) (lim : Nat) : Nat := Id.run do
  let i := l.idx kw.start
  let some t := l.items[i]? | return lim
  if t.orig.start != kw.start || t.orig.val != "let" then return lim
  let some n := l.items[i+1]? | return lim
  if t.hi != n.lo || !identByte l.bytes[n.lo]! then return lim
  if n.orig.val == "in" then
    if let some b := l.items[i+2]? then
      if ["let", "with", "assert", "if", "!"].contains b.orig.val then
        return min lim b.orig.start
  else if let some b := cs.find? (fun c => c.tok.start == n.orig.start) then
    if b.tag == .bind then
      return min lim ((b.children.getLast?.map (fun c => c.tok.start)).getD b.stop)
    if b.tag == .inheritB then return min lim b.stop
  return lim

mutual
private def clean (l : Layout) (lim : Nat) (acc : List Change) : Node → Except EditError (List Change)
  | .mk tag t stop cs => do
    if t.start >= lim then return acc
    match tag with
    | .letIn =>
      let opt ← letChange l t stop cs
      if let some c := opt then
        cleanLast l lim (c :: acc) cs
      else cleanList l (childLimit l t cs lim) acc cs
    | .inheritB =>
      if let some c := inheritChange l t stop cs then return c :: acc
      else cleanList l lim acc cs
    | _ => cleanList l lim acc cs

private def cleanList (l : Layout) (lim : Nat) (acc : List Change) :
    List Node → Except EditError (List Change)
  | [] => .ok acc
  | c :: cs => do cleanList l lim (← clean l lim acc c) cs

private def cleanLast (l : Layout) (lim : Nat) (acc : List Change) :
    List Node → Except EditError (List Change)
  | [] => .ok acc
  | [c] => clean l lim acc c
  | _ :: d :: ds => cleanLast l lim acc (d :: ds)
end

private def stringOf (b : ByteArray) (fallback : String) : String :=
  (String.fromUTF8? b).getD fallback

private def firstPass (l : Layout) (p : Parsed) (fs : List Finding) :
    Except EditError Written :=
  render l.bytes (if fs.isEmpty then [] else collect l (marks fs) .group [] p.tree)

private def finish (l : Layout) (p : Parsed) (fallback : String) :
    Except EditError String := do
  let changes ← clean l (p.tree.stop+1) [] p.tree
  return stringOf (← render l.bytes changes).bytes fallback

/-- Byte-range edit with an explicit failure result for overlapping edits. -/
def applyChecked (src : String) (p : Parsed) (fs : List Finding) : Except EditError String := do
  if !p.errors.isEmpty then return src
  let l := layout src.toUTF8 p.toks id
  let out ← firstPass l p fs
  if out.moves.isEmpty then finish l p src
  else finish (layout out.bytes p.toks (movePos out.moves)) p src

/-- Optional two-parse variant for callers that already have a parser. No
    parser dependency or system effects are needed by the editing module. -/
def applyWithParserChecked (parse : String → Parsed) (src : String)
    (p : Parsed) (fs : List Finding) : Except EditError String := do
  if !p.errors.isEmpty then return src
  let l := layout src.toUTF8 p.toks id
  let out ← firstPass l p fs
  if out.moves.isEmpty then finish l p src
  else
    let s := stringOf out.bytes src
    let reparsed := parse s
    finish (layout out.bytes reparsed.toks id) reparsed s

/-- Return the transformed UTF-8 source; preserve the file on an edit error. -/
def apply (src : String) (p : Parsed) (fs : List Finding) : String :=
  match applyChecked src p fs with
  | .ok s => s
  | .error _ => src

/-- Parse errors are non-mutating even if stale findings were supplied. -/
theorem apply_with_errors (src : String) (tree : Node) (ts : Array Tok)
    (error : String) (es : List String) (fs : List Finding) :
    apply src ⟨tree, ts, error :: es⟩ fs = src := rfl

end Dead.Edit

