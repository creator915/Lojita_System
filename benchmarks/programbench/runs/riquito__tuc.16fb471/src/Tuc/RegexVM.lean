import Std.Data.HashSet.Basic
import Tuc.Types
import Tuc.RegexUnicode
namespace Tuc.RegexVM
open Tuc.Types

inductive WordPos where
  | change | same | start | stop | startHalf | stopHalf

inductive Guard where
  | bol (multiline crlf : Bool)
  | eol (multiline crlf : Bool)
  | boundary (kind : WordPos) (unicode : Bool)

inductive Expr where
  | eps
  | atom (unicode : Bool) (test : Nat → Bool)
  | guard (g : Guard)
  | seq (left right : Expr)
  | alt (left right : Expr)
  | rep (body : Expr) (least : Nat) (most : Option Nat) (greedy : Bool)
  | capture (group : Nat) (body : Expr)

inductive Inst where
  | hit
  | consume (unicode : Bool) (test : Nat → Bool) (dest : Nat)
  | guard (g : Guard) (dest : Nat)
  | split (first second : Nat)
  | save (slot dest : Nat)
  deriving Inhabited

structure Program where
  entry : Nat
  code : Array Inst

-- Check the expansion cost before emitting counted loops.
private def limit := 250000

private def cost : Expr → Nat
  | .eps | .atom .. | .guard .. => 1
  | .seq l r | .alt l r => min (limit+1) (1 + cost l + cost r)
  | .capture _ x => min (limit+1) (2 + cost x)
  | .rep x lo hi _ =>
    let body := cost x
    match hi with
    | none => min (limit+1) (2 + (max 1 lo)*body)
    | some n => min (limit+1) (1 + n*body + (n-lo))

private def fork (greedy : Bool) (take stop : Nat) : Inst :=
  if greedy then .split take stop else .split stop take

private abbrev Fragment := Nat × Array Inst
private abbrev Emitter := Nat → Array Inst → Fragment

private def mandatory (body : Emitter) : Nat → Fragment → Fragment
  | 0, v => v
  | n+1, (k, p) => mandatory body n (body k p)

private def optionalCopies (body : Emitter) (g : Bool) (stop : Nat) : Nat → Fragment → Fragment
  | 0, v => v
  | n+1, (k, p) =>
    let (kid, p) := body k p
    optionalCopies body g stop n (p.size, p.push (fork g kid stop))

private def emit : Expr → Emitter
  | .eps, k, p => (k, p)
  | .atom u t, k, p => (p.size, p.push (.consume u t k))
  | .guard g, k, p => (p.size, p.push (.guard g k))
  | .seq l r, k, p =>
    let (kid, p) := emit r k p
    emit l kid p
  | .alt l r, k, p =>
    let (a, p) := emit l k p
    let (b, p) := emit r k p
    (p.size, p.push (.split a b))
  | .capture id x, k, p =>
    -- Slots 0 and 1 are implicit: the search carries the whole match span.
    let endPc := p.size
    let (kid, p) := emit x endPc (p.push (.save (2*id+1) k))
    (p.size, p.push (.save (2*id) kid))
  | .rep x lo hi g, k, p =>
    match hi with
    | some n => mandatory (emit x) lo (optionalCopies (emit x) g k (n-lo) (k, p))
    | none =>
      let loopPc := p.size
      let (kid, p) := emit x loopPc (p.push .hit)
      let p := p.set! loopPc (fork g kid k)
      -- Separate first entry for star: a successful empty iteration has
      -- priority over the body's remaining alternatives at this offset.
      if lo == 0 then (p.size, p.push (fork g kid k))
      else mandatory (emit x) (lo-1) (kid, p)

def compile (e : Expr) : Except String Program :=
  if cost e > limit then
    .error "tuc: runtime error. The regular expression is malformed. Compiled regex exceeds size limit of 10485760 bytes.\n"
  else
    let (entry, code) := emit e 0 #[.hit]
    .ok ⟨entry, code⟩

private def byte (s : ByteArray) (i : Nat) : Nat :=
  match s[i]? with
  | some b => b.toNat
  | none => 256

private def cont (b : Nat) : Bool := 128 <= b && b < 192

-- Width zero means invalid (or no scalar). Never treats invalid input as
-- U+FFFD, and never silently consumes part of a scalar in Unicode mode.
private def rune (s : ByteArray) (i : Nat) : Nat × Nat :=
  let b := byte s i
  if b < 128 then (b, 1) else
  if b < 194 || b > 244 then (0, 0) else
  let c := byte s (i+1)
  if !cont c then (0, 0) else
  let bc := (b % 32)*64 + c-128
  if b < 224 then (bc, 2) else
  let d := byte s (i+2)
  if !cont d then (0, 0) else
  let bcd := (bc % 1024)*64 + d-128
  if b < 240 then
    if bcd < 2048 || (55296 <= bcd && bcd <= 57343) then (0, 0) else (bcd, 3)
  else
    let e := byte s (i+3)
    let cp := (bcd % 32768)*64 + e-128
    if !cont e || cp < 65536 || cp > 1114111 then (0, 0) else (cp, 4)

-- Return the scalar ending exactly at i (not an arbitrary preceding one).
private def before (s : ByteArray) (i : Nat) : Nat × Nat :=
  if i == 0 then (0, 0) else
  let b := byte s (i-1)
  if b < 128 then (b, 1) else if !cont b then (0, 0) else
  let w := if i >= 2 && !cont (byte s (i-2)) then 2
           else if i >= 3 && !cont (byte s (i-3)) then 3 else 4
  if i < w then (0, 0) else
  let r := rune s (i-w)
  if r.2 == w then r else (0, 0)

private def allows (s : ByteArray) (i : Nat) : Guard → Bool
  | .bol m r => i == 0 || (m &&
    (byte s (i-1) == 10 || (r && byte s (i-1) == 13 && byte s i != 10)))
  | .eol m r => i == s.size || (m &&
    ((byte s i == 10 && (!r || i == 0 || byte s (i-1) != 13)) || (r && byte s i == 13)))
  | .boundary kind unicode =>
    let (l, vl) := if unicode then
        let a := before s i
        (a.2 != 0 && Tuc.RegexUnicode.word a.1, a.2 != 0 || i == 0)
      else (i != 0 && Tuc.RegexUnicode.asciiWord (byte s (i-1)), true)
    let (r, vr) := if unicode then
        let a := rune s i
        (a.2 != 0 && Tuc.RegexUnicode.word a.1, a.2 != 0 || i == s.size)
      else (Tuc.RegexUnicode.asciiWord (byte s i), true)
    match kind with
    | .change => l != r
    | .same => vl && vr && l == r
    | .start => !l && r
    | .stop => l && !r
    | .startHalf => vl && !l
    | .stopHalf => vr && !r

private structure Thread (α : Type) where
  pc : Nat
  delay : Nat
  payload : α

-- Ordered, lockstep Thompson simulation. A predicate consumes exactly one
-- byte at a time on the outside; validated multibyte atoms carry a short
-- delay, so byte-mode and Unicode branches share one priority queue.
-- The first visit of (pc, delay) dominates later visits, including their
-- capture histories: the captures of the highest-priority path must win.
private def column {α : Type} (prog : Program) (s : ByteArray) (pos : Nat)
    (save : α → Nat → Nat → α) :
    Nat → List (Thread α) → Std.HashSet Nat → List (Thread α) → Option (α × Nat) →
      List (Thread α) × Option (α × Nat)
  | 0, _, _, out, best => (out, best)
  | _+1, [], _, out, best => (out, best)
  | fuel+1, t::rest, seen, out, best =>
    let key := t.pc*4+t.delay
    if seen.contains key then column prog s pos save fuel rest seen out best else
    let seen := seen.insert key
    if t.delay != 0 then
      column prog s pos save fuel rest seen ({t with delay := t.delay-1}::out) best
    else match prog.code[t.pc]?.getD .hit with
    | .hit => (out, some (t.payload, pos))
    | .split a b =>
      column prog s pos save fuel ({t with pc := a} :: {t with pc := b} :: rest) seen out best
    | .guard g k =>
      let todo := if allows s pos g then {t with pc := k} :: rest else rest
      column prog s pos save fuel todo seen out best
    | .consume u pred k =>
      let (c, w) := if u then rune s pos else (byte s pos, if pos < s.size then 1 else 0)
      let out := if w != 0 && pred c then ⟨k, w-1, t.payload⟩ :: out else out
      column prog s pos save fuel rest seen out best
    | .save slot k =>
      let t := {t with pc := k, payload := save t.payload slot pos}
      column prog s pos save fuel (t::rest) seen out best

private def findFrom {α : Type} (p : Program) (s : ByteArray) (offset : Nat)
    (initial : Nat → α) (save : α → Nat → Nat → α) : Option (α × Nat) :=
  scan (s.size+1-offset) offset [] none
where
  scan : Nat → Nat → List (Thread α) → Option (α × Nat) → Option (α × Nat)
    | 0, _, _, best => best
    | fuel+1, pos, rev, best =>
      let starts := if best.isSome then [] else [⟨p.entry, 0, initial pos⟩]
      let work := rev.reverseAux starts
      -- Each previously unseen pc pushes at most two epsilon successors.
      let (next, best) := column p s pos save (work.length+2*p.code.size+1) work {} [] best
      if next.isEmpty && best.isSome then best
      else scan fuel (pos+1) next best

private def foldHits {α β : Type} (p : Program) (s : ByteArray) (initial : Nat → α)
    (save : α → Nat → Nat → α) (start : α → Nat) (visit : β → α → Nat → β) :
    Nat → Nat → Option Nat → β → β
  | 0, _, _, acc => acc
  | fuel+1, i, prev, acc => match findFrom p s i initial save with
    | none => acc
    | some (a, hi) =>
      if start a == hi then
        let acc := if prev == some hi then acc else visit acc a hi
        foldHits p s initial save start visit fuel (hi+1) (some hi) acc
      else foldHits p s initial save start visit fuel hi (some hi) (visit acc a hi)

-- The delimiter compiler elides capture nodes. Its threads only carry the
-- original Nat start position, and execute no register writes.
def matcher (p : Program) : Matcher := fun input =>
  let s := input.toByteArray
  let spans := foldHits p s id (fun x _ _ => x) id (fun acc lo hi => (lo,hi)::acc)
    (s.size+1) 0 none []
  spans.reverse

structure Captures where
  lo : Nat
  hi : Nat
  slots : Array (Option Nat)

def Captures.span (caps : Captures) (group : Nat) : Option (Nat × Nat) := do
  if group == 0 then return (caps.lo, caps.hi)
  let lo ← caps.slots[group*2]?.join
  let hi ← caps.slots[group*2+1]?.join
  return (lo, hi)

private structure Path where
  start : Nat
  slots : Array (Option Nat)

-- Register snapshots are branch-local; a later iteration overwrites the
-- registers it actually visits. Each new search start uses all-unset slots.
def foldCaptures {β : Type} (p : Program) (groups : Nat) (s : ByteArray)
    (visit : β → Captures → β) (init : β) : β :=
  let empty : Array (Option Nat) := Array.replicate (2*(groups+1)) none
  let enter := fun i => Path.mk i empty
  let record := fun (a : Path) (slot pos : Nat) =>
    { a with slots := a.slots.setIfInBounds slot (some pos) }
  foldHits p s enter record Path.start (fun acc a hi => visit acc ⟨a.start, hi, a.slots⟩)
    (s.size+1) 0 none init

end Tuc.RegexVM
