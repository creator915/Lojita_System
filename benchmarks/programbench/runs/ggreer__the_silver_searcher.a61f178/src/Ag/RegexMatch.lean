import Ag.Types
import Ag.RegexBase
namespace Ag.RegexMatch
open Ag.Types Ag.RegexBase

structure Subject where
  data : ByteArray
  lo : Nat
  hi : Nat
  deriving Inhabited

@[inline] def Subject.boundary (v : Subject) (i : Nat) : Bool :=
  let left := i > v.lo && wordByte (byteAt v.data (i-1))
  let right := i < v.hi && wordByte (byteAt v.data i)
  left != right

def Subject.mark (v : Subject) (origin i : Nat) : Mark → Bool
  | .bos => i == v.lo
  | .eos => i == v.hi
  | .origin => i == origin
  | .bol m => i == v.lo || (m && i < v.hi && i > v.lo && byteAt v.data (i-1) == 10)
  | .eol m => i == v.hi || (byteAt v.data i == 10 && (m || i+1 == v.hi))
  | .beforeLastLF => i == v.hi || (i+1 == v.hi && byteAt v.data i == 10)
  | .boundary b => v.boundary i == b

structure Cursor where
  pos : Nat
  start : Nat
  caps : Array (Option Span)
  deriving Inhabited

abbrev Result := Option Cursor
abbrev Kont := Cursor → Result
abbrev Runner := Cursor → Kont → Result

def readCap (c : Cursor) (names : Names) : Key → Option Span
  | .num n => (c.caps[n]?).join
  | .name s => names.findSome? fun (name,n) => if name == s then (c.caps[n]?).join else none

def refEq (d : ByteArray) (ci : Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n+1, i, j =>
    let a := byteAt d i
    let b := byteAt d j
    if a == b || (ci && lower a == lower b) then refEq d ci n (i+1) (j+1) else false

def needsCaps : Rx → Bool
  | .ref _ _ | .cond _ _ _ => true
  | .many _ _ _ r | .capture _ r | .atomic r | .look _ r => needsCaps r
  | .cat a b | .alt a b => needsCaps a || needsCaps b
  | _ => false

def simplify (keep : Bool) : Rx → Rx
  | .cat a b =>
    match simplify keep a, simplify keep b with
    | .eps, y => y
    | x, .eps => x
    | x, y => .cat x y
  | .alt a b =>
    match simplify keep a, simplify keep b with
    | .atom x, .atom y => .atom (.set (makeTable fun n => x.accept n || y.accept n))
    | x, y => .alt x y
  | .capture n a => if keep then .capture n (simplify keep a) else simplify keep a
  | .cond key a b => .cond key (simplify keep a) (simplify keep b)
  | .many lo hi g a => .many lo hi g (simplify keep a)
  | .look b a => .look b (simplify keep a)
  | .atomic a => .atomic (simplify keep a)
  | r => r

def atomList : Rx → List Atom → Option (List Atom)
  | .atom a, tail => some (a::tail)
  | .cat a b, tail => do atomList a (← atomList b tail)
  | _, _ => none

def chunkOk (d : ByteArray) (atoms : List Atom) (i : Nat) : Bool :=
  match atoms with
  | [] => true
  | a :: rest => if a.accept (byteAt d i) then chunkOk d rest (i+1) else false

def eat (test : Nat → Bool) (stride : Nat) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if test i then eat test stride n (i+stride) else i

def back (k : Kont) (s : Cursor) (stride : Nat) : Nat → Nat → Result
  | 0, i => k {s with pos := i}
  | n+1, i => match k {s with pos := i} with
    | some t => some t
    | none => back k s stride n (i-stride)

def forward (test : Nat → Bool) (k : Kont) (s : Cursor) (stride : Nat) : Nat → Nat → Result
  | 0, i => k {s with pos := i}
  | n+1, i => match k {s with pos := i} with
    | some t => some t
    | none => if test i then forward test k s stride n (i+stride) else none

/-- Tight loops for repetition of a single atom or a fixed sequence. In
    particular greedy .* does not allocate a frame per subject byte. -/
def fixedMany (v : Subject) (lo : Nat) (hi : Option Nat) (greedy : Bool)
    (stride : Nat) (test : Nat → Bool) (s : Cursor) (k : Kont) : Result :=
  let room := (v.hi - s.pos) / stride
  let limit := min room (hi.getD room)
  if lo > limit then none else
  let first := s.pos + lo * stride
  let j := eat test stride (if greedy then limit else lo) s.pos
  if j < first then none else
  if greedy then back k s stride ((j-first)/stride) j
  else forward test k s stride (limit-lo) first

/-- Backtrack on the most recent choice first. A successful empty iteration
    may satisfy a lower bound, but never makes an unbounded recursive call. -/
def iter (body : Runner) (lo : Nat) (hi : Option Nat) (greedy : Bool) (k : Kont) :
    Nat → Nat → Cursor → Result
  | 0, n, s => if n ≥ lo then k s else none
  | fuel+1, n, s =>
    let more := fun (_ : Unit) =>
      if hi.any (· ≤ n) then none else
      body s fun t =>
        if t.pos == s.pos && n+1 ≥ lo then k t
        else iter body lo hi greedy k fuel (n+1) t
    if n < lo then more () else
    if greedy then match more () with
      | some t => some t
      | none => k s
    else match k s with
      | some t => some t
      | none => more ()

def run (v : Subject) (names : Names) (origin : Nat) : Rx → Runner
  | .eps, s, k => k s
  | .fail, _, _ => none
  | .atom a, s, k => if s.pos < v.hi && a.accept (byteAt v.data s.pos)
    then k {s with pos := s.pos+1} else none
  | .mark m, s, k => if v.mark origin s.pos m then k s else none
  | .cat a b, s, k => run v names origin a s (fun t => run v names origin b t k)
  | .alt a b, s, k => match run v names origin a s k with
    | some t => some t
    | none => run v names origin b s k
  | .atomic a, s, k => (run v names origin a s some).bind k
  | .capture slot a, s, k => run v names origin a s fun t =>
    k {t with caps := t.caps.setIfInBounds slot (some ⟨s.pos,t.pos⟩)}
  | .cond key a b, s, k => if (readCap s names key).isSome then run v names origin a s k
    else run v names origin b s k
  | .ref key ci, s, k => do
    let span ← readCap s names key
    let len := span.stop - span.start
    if s.pos + len ≤ v.hi && refEq v.data ci len span.start s.pos then k {s with pos := s.pos+len}
    else none
  | .look positive a, s, k =>
    match run v names origin a s some with
    | some t => if positive then k {s with caps := t.caps} else none
    | none => if positive then none else k s
  | .rewind w, s, k => if v.lo+w ≤ s.pos then k {s with pos := s.pos-w} else none
  | .resetStart, s, k => k {s with start := s.pos}
  | .many lo hi g a, s, k =>
    match a with
    | .atom atest => fixedMany v lo hi g 1 (fun i => atest.accept (byteAt v.data i)) s k
    | _ => match atomList a [] with
      | some (t::ts) => fixedMany v lo hi g (ts.length+1) (chunkOk v.data (t::ts)) s k
      | _ => iter (run v names origin a) lo hi g k (v.hi-s.pos+lo+1) 0 s

def minWidth : Rx → Nat
  | .atom _ => 1
  | .cat a b => minWidth a + minWidth b
  | .alt a b | .cond _ a b => min (minWidth a) (minWidth b)
  | .many n _ _ a => n * minWidth a
  | .capture _ a | .atomic a => minWidth a
  | _ => 0

def firstByte : Rx → Option Atom
  | .atom a => some a
  | .cat a b => if width a == some 0 then firstByte b else firstByte a
  | .alt a b | .cond _ a b => do
    let x ← firstByte a
    let y ← firstByte b
    return .set (makeTable fun n => x.accept n || y.accept n)
  | .many n _ _ a => if n > 0 then firstByte a else none
  | .capture _ a | .atomic a => firstByte a
  | _ => none

def required : Rx → Option (Nat × Bool)
  | .atom (.byte b ci) => some (b,ci)
  | .cat a b => (required b).orElse (fun _ => required a)
  | .alt a b | .cond _ a b =>
    let r := required a
    if r == required b then r else none
  | .many n _ _ a => if n > 0 then required a else none
  | .capture _ a | .atomic a => required a
  | _ => none

structure Recipe where
  tree : Rx
  names : Names
  initCaps : Array (Option Span)
  minLen : Nat
  initial : Option Atom
  need : Option (Nat × Bool)
  deriving Inhabited

def prepare (parsed : Parsed) (word : Bool) : Recipe := Id.run do
  let keep := needsCaps parsed.tree
  let raw := simplify keep parsed.tree
  let tree := if word then Rx.cat (.mark (.boundary true)) (.cat raw (.mark (.boundary true))) else raw
  return {tree, names := parsed.names, initCaps := if keep then Array.replicate (parsed.slots+1) none else #[],
          minLen := minWidth tree, initial := firstByte tree, need := required tree}

structure Hits where
  rev : List Span := []
  count : Nat := 0
  deriving Inhabited

@[inline] def Hits.add (a : Hits) (l h : Nat) : Hits := ⟨⟨l,h⟩ :: a.rev,a.count+1⟩
@[inline] def Hits.full (a : Hits) (maxCount : Nat) : Bool := maxCount > 0 && a.count ≥ maxCount

def lastPossible (v : Subject) (need : Option (Nat × Bool)) : Option Nat :=
  match need with
  | none => some v.hi
  | some (n,ci) =>
    let rec go : Nat → Nat → Option Nat
      | 0, _ => none
      | k+1, j =>
        let b := byteAt v.data (j-1)
        if (if ci then lower b else b) == n then some (j-1) else go k (j-1)
    go (v.hi-v.lo) v.hi

/-- A search can discover an end assertion at EOF, but the next search is
    *not started* at EOF. Advance one byte on an empty match. -/
def search (pat : Recipe) (v : Subject) (maxCount : Nat) (out : Hits) : Hits := Id.run do
  if v.lo ≥ v.hi || out.full maxCount then return out
  let some last := lastPossible v pat.need | return out
  let rec loop : Nat → Nat → Nat → Hits → Hits
    | 0, _, _, acc => acc
    | left+1, i, origin, acc =>
      if origin ≥ v.hi || i > last || i+pat.minLen > v.hi then acc else
      let result := if pat.initial.any (fun a => i ≥ v.hi || !a.accept (byteAt v.data i)) then none
        else run v pat.names origin pat.tree ⟨i,i,pat.initCaps⟩ some
      match result with
      | none => loop left (i+1) origin acc
      | some t =>
        let next := if t.pos > t.start then t.pos else t.pos+1
        let ns := acc.add t.start t.pos
        if ns.full maxCount then ns else loop left next next ns
  return loop (v.hi-v.lo+1) v.lo v.lo out

end Ag.RegexMatch

