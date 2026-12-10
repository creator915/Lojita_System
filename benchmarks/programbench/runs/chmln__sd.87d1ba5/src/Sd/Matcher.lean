import Std.Data.HashMap.Basic
import Sd.Types
import Sd.Unicode
namespace Sd.Matcher

open Sd.Types

-- Left edge first in a split. No instructions inspect captures, so threads at
-- the same (byte offset, ready PC) have identical possible futures.
private inductive Atom where
  | byte (n : Nat)
  | foldedByte (c : Char)
  | rune (c : Char)
  | foldedRune (c : Char)
  | cls (test : Char → Bool) (unicode : Bool)
  | dot (f : Flags)

private inductive Inst where
  | take (a : Atom) (dst : Nat)
  | test (a : PosTest) (f : Flags) (dst : Nat)
  | split (first second : Nat)
  | enter (idx dst : Nat)
  | leave (idx dst : Nat)
  | accept
  | dead
  deriving Inhabited

private abbrev Code := Array Inst
private abbrev Build := StateM Code

private def emit (op : Inst) : Build Nat := do
  let a ← get
  let pc := a.size
  set (a.push op)
  return pc

-- Lower bound, in bytes; it need not be exact for a multi-byte literal.
private def minBytes : Rx → Nat
  | .lit .. | .cls .. | .dot .. => 1
  | .epsilon | .pos .. => 0
  | .cat a b => minBytes a + minBytes b
  | .alt a b => min (minBytes a) (minBytes b)
  | .rep a n _ _ => minBytes a * n
  | .group _ a => minBytes a

private def branch (greedy : Bool) (body exitPC : Nat) : Inst :=
  if greedy then .split body exitPC else .split exitPC body

private def copies (body : Nat → Build Nat) (n k : Nat) : Build Nat := do
  let mut p := k
  for _ in [:n] do p ← body p
  return p

private def quant (body : Nat → Build Nat) (width sz n : Nat) (mx : Option Nat)
    (greedy : Bool) (k : Nat) : Build Nat := do
  if sz < n * width then return ← emit .dead
  -- No match on this haystack can use more than sz/width positive-width
  -- iterations. In that case a large upper bound requires no unrolling.
  let mx := mx.bind fun m => if width * m > sz then none else some m
  match mx with
  | some m =>
    if m < n then return ← emit .dead
    let mut p := k
    for _ in [:m-n] do
      let h ← body p
      p ← emit (branch greedy h k)
    copies body n p
  | none =>
    let loopPC ← emit .dead
    let h ← body loopPC
    let choose := branch greedy h k
    modify (fun p => p.setIfInBounds loopPC choose)
    if n == 0 then
      -- For nullable x, compile x* as (x+)? with two DISTINCT splits.
      -- Otherwise marking the entry visited would erase the captures and
      -- priority of a successful empty first iteration.
      if width == 0 then emit choose else return loopPC
    else copies body (n-1) h

private def literal (c : Char) (f : Flags) : Atom :=
  if f.insensitive && f.unicode then .foldedRune (Sd.Unicode.fold c)
  else if c.toNat < 128 then
    if f.insensitive then .foldedByte c.toLower else .byte c.toNat
  else .rune c -- even in byte mode, an unescaped literal is UTF-8 text

-- Case-fold the primitive sets before composing them, in particular
-- before complement. Named property lookup happens at compile time.
private def memberFold (f : Flags) (p : Char → Bool) : Char → Bool :=
  if !f.insensitive then p
  else if f.unicode then fun c => p c || (Sd.Unicode.variants c).any p
  else fun c => p c || (c.toNat < 128 && (p c.toLower || p c.toUpper))

private def classTest (f : Flags) : Cls → Char → Bool
  | .empty => fun _ => false
  | .single a =>
    if !f.insensitive then fun c => c == a
    else if f.unicode then
      let v := Sd.Unicode.fold a
      fun c => Sd.Unicode.fold c == v
    else if a.toNat < 128 then
      let v := a.toLower
      fun c => c.toNat < 128 && c.toLower == v
    else fun c => c == a
  | .range a b => memberFold f (fun x => a ≤ x && x ≤ b)
  | .prop n => memberFold f (Sd.Unicode.predicate n f.unicode)
  | .neg a =>
    let p := classTest f a
    fun c => !p c
  | .union a b =>
    let p := classTest f a; let q := classTest f b
    fun c => p c || q c
  | .inter a b =>
    let p := classTest f a; let q := classTest f b
    fun c => p c && q c
  | .diff a b =>
    let p := classTest f a; let q := classTest f b
    fun c => p c && !q c
  | .symDiff a b =>
    let p := classTest f a; let q := classTest f b
    fun c => p c != q c

-- Continuation-passing compilation. PC 0 is the distinguished accept.
private def compile (sz : Nat) : Rx → Nat → Build Nat
  | .epsilon, k => pure k
  | .lit c f, k => emit (.take (literal c f) k)
  | .cls s f, k => emit (.take (.cls (classTest f s) f.unicode) k)
  | .dot f, k => emit (.take (.dot f) k)
  | .pos a f, k => emit (.test a f k)
  | .cat a b, k => do
    let tail ← compile sz b k
    compile sz a tail
  | .alt a b, k => do
    let x ← compile sz a k
    let y ← compile sz b k
    emit (.split x y)
  | .rep a n mx g, k => quant (compile sz a) (minBytes a) sz n mx g k
  | .group idx a, k => do
    let out ← emit (.leave idx k)
    let inner ← compile sz a out
    emit (.enter idx inner)

-- 256 is a sentinel outside the byte alphabet. A zero rune width denotes
-- absent/ill-formed UTF-8, NOT a one-byte replacement character.
private structure Place where
  pos : Nat
  byte : Nat
  ch : Char
  width : Nat

private def byteAt (input : ByteArray) (i : Nat) : Nat :=
  if h : i < input.size then input[i].toNat else 256

private def place (input : ByteArray) (i : Nat) : Place :=
  let b := byteAt input i
  if b < 128 then ⟨i, b, Char.ofNat b, 1⟩
  else if b == 256 then ⟨i, b, default, 0⟩
  else match Sd.Unicode.runeAt input i with
    | none => ⟨i, b, default, 0⟩
    | some (c, w) => ⟨i, b, c, w⟩

-- Number of bytes consumed, or 0 for a mismatch.
private def consume (h : Place) : Atom → Nat
  | .byte b => if h.byte == b then 1 else 0
  | .foldedByte c => if h.byte < 128 && h.ch.toLower == c then 1 else 0
  | .rune c => if h.ch == c then h.width else 0
  | .foldedRune c => if h.width != 0 && Sd.Unicode.fold h.ch == c then h.width else 0
  | .dot f =>
    if h.byte == 256 || (!f.dotAll && (h.byte == 10 || (f.crlf && h.byte == 13))) then 0
    else if f.unicode then h.width else 1
  | .cls test u =>
    if u then
      if h.width != 0 && test h.ch then h.width else 0
    else if h.byte != 256 && test (Char.ofNat h.byte) then 1 else 0

private def prevByte (input : ByteArray) (i : Nat) : Nat :=
  if i == 0 then 256 else byteAt input (i-1)

private def wordTest (a : PosTest) (u : Bool) (input : ByteArray) (h : Place) : Bool :=
  let b := prevByte input h.pos
  let l := if b == 256 then none else if !u || b < 128 then some (Char.ofNat b)
           else Sd.Unicode.runeBefore input h.pos
  let r := if h.byte == 256 then none else if !u then some (Char.ofNat h.byte)
           else if h.width != 0 then some h.ch else none
  let left := l.any (Sd.Unicode.prop "w" u)
  let right := r.any (Sd.Unicode.prop "w" u)
  -- Unicode non-boundary/half assertions must not treat an undecodable
  -- scalar on the tested side as a successfully decoded non-word scalar.
  let validL := b == 256 || l.isSome
  let validR := h.byte == 256 || r.isSome
  match a with
  | .boundary => left != right
  | .nonBoundary => validL && validR && left == right
  | .wordStart => !left && right
  | .wordEnd => left && !right
  | .startHalf => validL && !left
  | .endHalf => validR && !right
  | _ => false

private def passes (input : ByteArray) (h : Place) (f : Flags) : PosTest → Bool
  | .start => h.pos == 0
  | .finish => h.byte == 256
  | .lineStart =>
    h.pos == 0 || (f.multi && (let b := prevByte input h.pos
      b == 10 || (f.crlf && b == 13 && h.byte != 10)))
  | .lineEnd =>
    h.byte == 256 || (f.multi &&
      ((h.byte == 10 && (!f.crlf || prevByte input h.pos != 13)) || (f.crlf && h.byte == 13)))
  | a => wordTest a f.unicode input h

-- Necessary conditions for STARTING a match. Used only to skip positions
-- when no prior thread needs stepping (never to choose between paths).
private inductive Lead where
  | any | firstByte (b : UInt8) | bof | eof
  deriving BEq

private def utf8First (c : Char) : UInt8 :=
  let n := c.toNat
  (if n < 128 then n else if n < 2048 then 192 + n/64
   else if n < 65536 then 224 + n/4096 else 240 + n/262144).toUInt8

private def lead : Rx → Lead
  | .lit c f => if f.insensitive then .any else .firstByte (utf8First c)
  | .cls (.single c) f =>
    if f.insensitive then .any
    else .firstByte (if f.unicode then utf8First c else c.toNat.toUInt8)
  | .pos .start _ => .bof
  | .pos .finish _ => .eof
  | .pos .lineStart f => if f.multi then .any else .bof
  | .pos .lineEnd f => if f.multi then .any else .eof
  | .cat .epsilon b => lead b
  | .cat a _ | .group _ a => lead a
  | .rep a n _ _ => if n == 0 then .any else lead a
  | .alt a b => let h := lead a; if h == lead b then h else .any
  | _ => .any

private def scanByte (input : ByteArray) (b : UInt8) : Nat → Nat → Nat
  | 0, _ => input.size+1
  | n+1, i => if h : i < input.size then
                if input[i] == b then i else scanByte input b n (i+1)
              else input.size+1

private def skipTo (input : ByteArray) (i : Nat) : Lead → Nat
  | .any => i
  | .firstByte b => scanByte input b (input.size-i) i
  | .bof => if i == 0 then 0 else input.size+1
  | .eof => input.size

private def permits (h : Place) : Lead → Bool
  | .any => true
  | .firstByte b => h.byte == b.toNat
  | .bof => h.pos == 0
  | .eof => h.byte == 256

private abbrev Caps := Array (Option Span)

private structure Thread where
  pc : Nat
  delay : Nat
  lo : Nat
  caps : Caps

private structure Round where
  seen : Array Nat
  nextRev : List Thread
  hit : Option Hit

-- Walk one ordered epsilon closure depth-first. 'todo' and 'next' share no
-- PCs table across byte offsets: a new stamp is used at every tick. Each ready
-- PC expands at most once; delayed threads are already on deterministic paths
-- to a later byte and cannot be merged with a ready PC.
private def expand (code : Code) (input : ByteArray) (h : Place) (stamp : Nat) :
    Nat → List Thread → List Thread → Array Nat → Round
  | 0, _, next, seen => ⟨seen, next, none⟩
  | _+1, [], next, seen => ⟨seen, next, none⟩
  | fuel+1, t :: todo, next, seen =>
    match t.delay with
    | n+1 => expand code input h stamp fuel todo ({t with delay := n} :: next) seen
    | 0 =>
      if seen[t.pc]?.getD stamp == stamp then expand code input h stamp fuel todo next seen
      else
        let seen := seen.setIfInBounds t.pc stamp
        match code[t.pc]?.getD .dead with
        | .dead => expand code input h stamp fuel todo next seen
        | .accept =>
          -- Discard all LOWER-priority alternatives, but the already-emitted
          -- 'next' threads may still improve this provisional match.
          ⟨seen, next, some ⟨t.lo, h.pos, t.caps⟩⟩
        | .split x y =>
          expand code input h stamp fuel ({t with pc := x} :: {t with pc := y} :: todo) next seen
        | .test a f dst =>
          let todo := if passes input h f a then {t with pc := dst} :: todo else todo
          expand code input h stamp fuel todo next seen
        | .enter idx dst =>
          let caps := t.caps.setIfInBounds idx (some (h.pos, h.pos))
          expand code input h stamp fuel ({t with pc := dst, caps} :: todo) next seen
        | .leave idx dst =>
          let lo := match t.caps[idx]?.join with
                    | some (l, _) => l
                    | none => h.pos
          let caps := t.caps.setIfInBounds idx (some (lo, h.pos))
          expand code input h stamp fuel ({t with pc := dst, caps} :: todo) next seen
        | .take a dst =>
          match consume h a with
          | 0 => expand code input h stamp fuel todo next seen
          | n+1 => expand code input h stamp fuel todo ({t with pc := dst, delay := n} :: next) seen

-- A delayed thread's continuation is exactly its ready PC at pos+delay.
-- Neither capture values nor where the match began can affect reachability.
private abbrev Key := Nat × Nat
private abbrev Failures := Std.HashMap Key Unit
private def frontierKey (i : Nat) (t : Thread) : Key := (i+t.delay, t.pc)

private structure Found where
  hit : Option Hit
  nextStamp : Nat
  seen : Array Nat
  failed : List Key

-- Unanchored search is ONE simultaneous simulation, not a separate anchored
-- attempt from every suffix. New starts are always lower priority than every
-- existing thread. Contending variable-width paths advance in byte lockstep.
private def seek (code : Code) (entry : Nat) (blanks : Caps) (input : ByteArray)
    (head : Lead) (dead : Failures) (stride : Nat) (learn : Bool) :
    Nat → Nat → List Thread → Option Hit → Nat → Array Nat → List Key → Found
  | 0, _, _, best, stamp, seen, pending => ⟨best, stamp, seen, pending⟩
  | steps+1, i, oldRev, best, stamp, seen, pending =>
    let i := if oldRev.isEmpty && best.isNone then skipTo input i head else i
    let h := place input i
    let starts := if best.isSome || !permits h head then [] else [⟨entry, 0, i, blanks⟩]
    let todo := oldRev.reverseAux starts
    -- A greedy alternative can look very far past its eventual fallback
    -- match. Save sparse frontiers AFTER the last provisional accept. If any
    -- better accept occurs, discard these tentative failure certificates.
    let sample := (!dead.isEmpty || (learn && best.isSome)) && i % stride == 0
    let todo := if sample && !dead.isEmpty then
                  todo.filter fun t => !dead.contains (frontierKey i t)
                else todo
    let pending := if sample && learn && best.isSome then
                     todo.foldl (fun ks t => frontierKey i t :: ks) pending
                   else pending
    -- Every pop uses one unit. Only previously unseen PCs push to 'todo',
    -- at most two each; delay steps push solely into the NEXT byte's list.
    let budget := todo.length + 2 * code.size
    let r := expand code input h stamp budget todo [] seen
    let pending := if r.hit.isSome then [] else pending
    let best := match r.hit with | some h => some h | none => best
    if i >= input.size || (r.nextRev.isEmpty && best.isSome) then ⟨best, stamp+1, r.seen, pending⟩
    else seek code entry blanks input head dead stride learn steps (i+1) r.nextRev best
      (stamp+1) r.seen pending

private def collect {α : Type} (visit : α → Hit → α) (code : Code) (entry : Nat) (blanks : Caps) (input : ByteArray) (head : Lead) (stride : Nat) :
    Nat → Nat → Nat → Bool → Nat → Array Nat → Failures → α → α
  | 0, _, _, _, _, _, _, acc => acc
  | steps+1, i, quota, suppressHere, stamp, seen, dead, acc =>
    if quota == 0 || i > input.size then acc
    else
      let r := seek code entry blanks input head dead stride (quota > 1)
        (input.size-i+1) i [] none stamp seen []
      match r.hit with
      | none => acc
      | some h =>
        -- No new starts, priority cuts or accepts occurred AFTER h.hi. Every
        -- continuation recorded past it was exhausted by the simulation (or
        -- merged into another exhausted path). It cannot accept in any later
        -- search either. Each speculative crossing of a sampled frontier
        -- beyond a returned hit must thus pay for at least one new key.
        let dead := r.failed.foldl (fun m k => m.insert k ()) dead
        let empty := h.lo == h.hi
        let j := if empty then h.hi+1 else h.hi
        if empty && suppressHere && h.hi == i then
          collect visit code entry blanks input head stride steps j quota false r.nextStamp r.seen dead acc
        else
          let hit := { h with caps := h.caps.setIfInBounds 0 (some (h.lo, h.hi)) }
          collect visit code entry blanks input head stride steps j (quota-1) (!empty) r.nextStamp r.seen dead (visit acc hit)

/-- Ordered, non-overlapping byte spans and capture slots (including slot 0).
    A zero limit means all matches. Empty matches advance by one *byte*. -/
def foldHits {α : Type} (pat : Pat) (input : ByteArray) (limit : Nat) (init : α) (visit : α → Hit → α) : α :=
  if minBytes pat.expr > input.size then init
  else
    let (entry, code) := (compile input.size pat.expr 0).run #[.accept]
    let blanks := Array.replicate (pat.groups+1) none
    let steps := input.size+1
    -- At most four delay values per PC per sample. Spacing samples at
    -- least code.size bytes apart bounds cache storage by O(input+code).
    collect visit code entry blanks input (lead pat.expr) (max 32 code.size) steps 0 (if limit == 0 then steps else limit)
      false 1 (Array.replicate code.size 0) {} init

def findAll (pat : Pat) (input : ByteArray) (limit : Nat) : List Hit :=
  (foldHits pat input limit [] (fun acc h => h :: acc)).reverse

end Sd.Matcher
