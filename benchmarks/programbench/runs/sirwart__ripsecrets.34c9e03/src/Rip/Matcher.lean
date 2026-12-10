import Rip.Types
import Std.Data.HashSet.Basic
namespace Rip.Matcher
open Rip.Types

private abbrev Caps := List (Nat × Nat × Nat)

-- Keep only participating groups, in capture-id order; no allocation by id.
private def putCap (id lo hi : Nat) : Caps → Caps
  | [] => [(id, lo, hi)]
  | x :: xs =>
    if id < x.1 then (id, lo, hi) :: x :: xs
    else if id == x.1 then (id, lo, hi) :: xs
    else x :: putCap id lo hi xs

private def closeCap (id hi : Nat) : Caps → Caps
  | [] => []
  | x :: xs =>
    if id == x.1 then (id, x.2.1, hi) :: xs
    else if id < x.1 then x :: xs
    else x :: closeCap id hi xs

private def overlay (l r : Caps) : Caps :=
  if l.isEmpty then r else r.foldl (fun acc (id, lo, hi) => putCap id lo hi acc) l

private structure Hit where
  pos : Nat
  caps : Caps := []
  halted : Bool := false
  deriving Inhabited, BEq

private abbrev Row := List Hit
private abbrev Table := Array Row

inductive Inst where
  | accept
  | dead
  | eat (p : Char → Bool) (next : Nat)
  | byteP (p : Char → Bool) (next : Nat)
  | test (p : Option Char → Option Char → Bool) (next : Nat)
  | span (rows : Table) (next : Nat)
  | split (first second : Nat)
  | enter (id next : Nat)
  | leave (id next : Nat)
  deriving Inhabited

/-- Oversized counted expressions are retained, not truncated or silently rejected. -/
inductive Prog where
  | nfa (entry : Nat) (code : Array Inst)
  | counted (expr : Re)
  deriving Inhabited

def instructionLimit : Nat := 32768

-- Upper bound on construction work as well as emitted instructions. In particular
-- we count copies of epsilon, even though they do not allocate instructions.
private def cost : Re → Nat
  | .eps | .charP _ | .octet _ | .check _ => 1
  | .cat a b | .alt a b => min (instructionLimit + 1) (cost a + cost b + 1)
  | .capture _ a => min (instructionLimit + 1) (cost a + 2)
  | .rep a lo hi _ =>
    if (hi.any (· < lo)) || hi == some 0 then 1
    else
      let copies := min (instructionLimit + 1) (hi.getD (max 1 lo))
      min (instructionLimit + 1) (copies * (cost a + 1) + 2)

private abbrev Build := Nat × Array Inst

private def add (s : Array Inst) (i : Inst) : Build := (s.size, s.push i)

private def fork (greedy : Bool) (body exit : Nat) : Inst :=
  if greedy then .split body exit else .split exit body

private def times (f : Build → Build) : Nat → Build → Build
  | 0, s => s
  | n + 1, s => times f n (f s)

private abbrev Emitter := Nat → Array Inst → Build

private def copies (body : Emitter) (lo : Nat) (g : Bool) : Option Nat → Emitter
  | some hi, k, s =>
    if hi < lo then add s .dead
    else
      let tail := times (fun (e, t) =>
        let (b, t) := body e t
        add t (fork g b k)) (hi - lo) (k, s)
      times (fun (e, t) => body e t) lo tail
  | none, k, s =>
    let loop := s.size
    let (b, s) := body loop (s.push .dead)
    let s := s.set! loop (fork g b k)
    -- Use (a+)? for a*. Separate entry and loop choices preserve the first
    -- nullable iteration (including its captures and alternation priority).
    if lo == 0 then add s (fork g b k)
    else times (fun (e, t) => body e t) (lo - 1) (b, s)

-- Continuation-passing construction. The skip edge of a bounded optional copy
-- goes to the common exit, not another optional copy.
private def emit : Re → Nat → Array Inst → Build
  | .eps, k, s => (k, s)
  | .charP p, k, s => add s (.eat p k)
  | .octet p, k, s => add s (.byteP p k)
  | .check p, k, s => add s (.test p k)
  | .capture id a, k, s =>
    let (e, s) := add s (.leave id k)
    let (b, s) := emit a e s
    add s (.enter id b)
  | .cat a b, k, s =>
    let (b', s) := emit b k s
    emit a b' s
  | .alt a b, k, s =>
    let (b', s) := emit b k s
    let (a', s) := emit a k s
    add s (.split a' b')
  | .rep a lo hi g, k, s => copies (emit a) lo g hi k s

def compile (r : Re) : Prog :=
  if cost r < instructionLimit then
    let (entry, code) := emit r 0 #[.accept]
    if code.size <= instructionLimit then .nfa entry code else .counted r
  else .counted r

def Prog.instructionCount : Prog → Nat
  | .nfa _ code => code.size
  | .counted _ => 0

theorem compile_size (r : Re) : (compile r).instructionCount ≤ instructionLimit := by
  unfold compile
  split
  · dsimp only
    split
    · assumption
    · exact Nat.zero_le _
  · exact Nat.zero_le _

-- Like a byte regex engine, an empty match can advance one byte even
-- inside a scalar. Scalar predicates still consume whole UTF-8 characters.
private structure Tape where
  chars : Array Char
  owner : Array Nat
  encoded : ByteArray
  left : Option Char := none

private def mkTape (xs : Array Char) : Tape := Id.run do
  if xs.all (fun c => c.toNat < 128) then return ⟨xs, #[], ByteArray.empty, none⟩
  let mut owner : Array Nat := #[]
  let mut i := 0
  for c in xs do
    for _ in [:c.utf8Size] do owner := owner.push i
    i := i+1
  return ⟨xs, owner, (String.ofList xs.toList).toUTF8, none⟩

private def Tape.size (l : Tape) := if l.owner.isEmpty then l.chars.size else l.owner.size
private def Tape.index (l : Tape) (p : Nat) :=
  if l.owner.isEmpty then p else l.owner.getD p l.chars.size

private def Tape.boundary (l : Tape) (p : Nat) :=
  l.owner.isEmpty || p == 0 || l.index p != l.index (p-1)

private def neighbors (l : Tape) (p : Nat) : Option Char × Option Char :=
  if !l.boundary p then (some '�',some '�') else
    let i := l.index p
    (if i == 0 then l.left else l.chars[i-1]?, l.chars[i]?)

private def Tape.byteAt (l : Tape) (p : Nat) : Option Char :=
  if l.owner.isEmpty then l.chars[p]? else l.encoded[p]?.map fun b => Char.ofNat b.toNat

private def Tape.project (l : Tape) (m : Found) : Found :=
  ⟨l.index m.start, l.index m.stop, m.caps.map fun (i,a,b) => (i,l.index a,l.index b)⟩

private def reportedEnd (caps : Caps) (fallback : Nat) : Nat :=
  ((caps.find? (fun x => x.1 > 1)).map (fun x => x.2.2)).getD fallback

private structure Thread where
  pc : Nat
  pos : Nat
  caps : Caps

private def step (line : Tape) (t : Thread) (todo : List Thread) : Inst → List Thread
  | .dead | .accept => todo
  | .split a b => {t with pc := a} :: {t with pc := b} :: todo
  | .enter id k => ⟨k, t.pos, putCap id t.pos t.pos t.caps⟩ :: todo
  | .leave id k => ⟨k, t.pos, closeCap id t.pos t.caps⟩ :: todo
  | .test p k =>
    let (a,b) := neighbors line t.pos
    if p a b then {t with pc := k} :: todo else todo
  | .eat p k =>
    if !line.boundary t.pos then todo else
    match line.chars[line.index t.pos]? with
    | some c => if p c then ⟨k, t.pos + c.utf8Size, t.caps⟩ :: todo else todo
    | none => todo
  | .byteP p k => match line.byteAt t.pos with
    | some c => if p c then ⟨k, t.pos + 1, t.caps⟩ :: todo else todo
    | none => todo
  | .span rows k => (rows.getD t.pos []).foldr (fun h rest =>
      ⟨k, h.pos, overlay t.caps h.caps⟩ :: rest) todo

private abbrev Seen := Array (Std.HashSet Nat)

private def clearRows : Nat → Nat → Seen → Seen
  | 0, _, s => s
  | n + 1, i, s => clearRows n (i + 1) (s.set! i {})

/-- Ordered Thompson graph search using an explicit DFS stack and sparse memo
rows. At a fixed (instruction, offset) every continuation is independent of the
capture registers. The first visit therefore dominates all subsequent visits.

Past a successful endpoint all previously visited states are failures: input
positions never decrease on an edge. Drop rows covering the matched span;
the next search may revisit its suffix if a subgroup supplied the value. -/
private def scan (entry : Nat) (code : Array Inst) (line : Tape) :
    Nat → Nat → Bool → List Thread → Seen → List Found → List Found
  | 0, _, _, _, _, out => out.reverse
  | fuel + 1, start, adj, work, seen, out =>
    match work with
    | [] =>
      if start >= line.size then out.reverse
      else scan entry code line fuel (start + 1) false [⟨entry, start + 1, []⟩]
             (seen.set! start {}) out
    | t :: todo =>
      if (seen.getD t.pos {}).contains t.pc then
        scan entry code line fuel start adj todo seen out
      else
        let seen := seen.modify t.pos (fun bucket => bucket.insert t.pc)
        match code.getD t.pc .dead with
        | .accept =>
          let empty := start == t.pos
          let out := if empty && adj then out else ⟨start, t.pos, t.caps⟩ :: out
          let next := max (start+1) (reportedEnd t.caps t.pos)
          if next >= line.size then out.reverse
          else
            let seen := clearRows (t.pos - start + 1) start seen
            scan entry code line fuel next (!empty) [⟨entry, next, []⟩] seen out
        | op => scan entry code line fuel start adj (step line t todo op) seen out

private def runNFA (entry : Nat) (code : Array Inst) (line : Tape) (wide := false) : List Found :=
  -- Ordinary instructions push at most two states. A compact count can push
  -- at most one per endpoint. Also allow roots and empty-stack transitions.
  let fanout := if wide then max 2 (line.size + 1) else 2
  -- Resuming at a subgroup end can revisit a suffix once per output hit.
  let fuel := (line.size + 1) * (line.size + 1) * (2 * fanout * code.size + 8) + 1
  scan entry code line fuel 0 false [⟨entry, 0, []⟩] (Array.replicate (line.size + 1) {}) []

-- For a counted program, first specialize the expression to the available
-- length. This often recovers a small NFA (e.g. x{999999999}|ok, or x{0,M}).
private structure Info where
  expr : Re
  least : Nat
  zeroWidth : Bool

private def fit (n : Nat) : Re → Option Info
  | .eps => some ⟨.eps, 0, true⟩
  | .check p => some ⟨.check p, 0, true⟩
  | .charP p => if n == 0 then none else some ⟨.charP p, 1, false⟩
  | .octet p => if n == 0 then none else some ⟨.octet p, 1, false⟩
  | .capture id a => (fit n a).map fun i => {i with expr := .capture id i.expr}
  | .alt a b =>
    match fit n a, fit n b with
    | some i, some j => some ⟨.alt i.expr j.expr, min i.least j.least, i.zeroWidth && j.zeroWidth⟩
    | i, none | none, i => i
  | .cat a b => do
    let i ← fit n a
    let j ← fit n b
    let w := i.least + j.least
    if w > n then none else some ⟨.cat i.expr j.expr, w, i.zeroWidth && j.zeroWidth⟩
  | .rep a lo hi g =>
    if hi.any (· < lo) then none
    else if hi == some 0 then some ⟨.eps, 0, true⟩
    else match fit n a with
      | none => if lo == 0 then some ⟨.eps, 0, true⟩ else none
      | some i =>
        if i.zeroWidth then
          if lo != 0 then some i
          else some ⟨if g then .alt i.expr .eps else .eps, 0, true⟩
        else if i.least != 0 && lo > n / i.least then none
        else
          let hi := if i.least != 0 && hi.any (· >= n / i.least) then none else hi
          some ⟨.rep i.expr lo hi g, lo * i.least, false⟩

-- Exact counted fallback. A row lists distinct endpoints in priority order,
-- each with the capture writes of its first path. Concatenation is ordered
-- relation composition: paths which reach the same offset have identical
-- remaining tests. Exponentiation by squaring does not unroll a count.
private def indices (n : Nat) (f : Nat → Row) : Table := (Array.range (n + 1)).map f

private def unitTable (n : Nat) := indices n fun i => [⟨i, [], false⟩]

private def firsts (hits : Row) : Row := Id.run do
  let mut out := []
  let mut seen : Std.HashSet Nat := {}
  for h in hits do
    let key := 2 * h.pos + (if h.halted then 1 else 0)
    if !seen.contains key then
      seen := seen.insert key
      out := h :: out
  return out.reverse

-- Deduplicate as we compose, before allocating capture updates. A dense row
-- can have many intermediate paths but only O(line length) distinct exits.
private def compRows (l : Row) (r : Table) : Row := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out := []
  for x in l do
    if x.halted then
      let key := 2 * x.pos + 1
      if !seen.contains key then
        seen := seen.insert key
        out := x :: out
    else
      for y in r.getD x.pos [] do
        let key := 2 * y.pos + (if y.halted then 1 else 0)
        if !seen.contains key then
          seen := seen.insert key
          out := { y with caps := overlay x.caps y.caps } :: out
  return out.reverse

private def comp (l r : Table) : Table := l.map (compRows · r)

private def appendPower (acc : Option Table) (base : Table) :=
  match acc with
  | none => base
  | some x => comp x base

private def powerAux (n : Nat) (base : Table) (k : Nat) (acc : Option Table) : Table :=
  if k = 0 then acc.getD (unitTable n)
  else if k = 1 then appendPower acc base
  else
    let sq := comp base base
    if sq == base then appendPower acc base
    else
      let acc := if k % 2 == 0 then acc else some (appendPower acc base)
      powerAux n sq (k / 2) acc
termination_by k
decreasing_by omega

private def power (n : Nat) (r : Table) (k : Nat) : Table := powerAux n r k none

private def optionalPower (n : Nat) (r : Table) (g : Bool) (k : Nat) : Table :=
  if k == 0 then unitTable n
  else
    -- A skip ends the *whole* repetition. Keep it distinct from an empty
    -- iteration until all powers have been composed (important for lazy order).
    let step := indices n fun i =>
      let stop : Hit := ⟨i, [], true⟩
      let b := r.getD i []
      if g then b ++ [stop] else stop :: b
    (power n step k).map fun row => firsts (row.map fun h => { h with halted := false })

-- Only needed if specializing huge counts to the line did not already give a
-- small ordinary program. Keep real Thompson splits for unbounded loops, even
-- nullable nested ones. A compact finite-count instruction enumerates its legal
-- spans in order, computed by composing the actual ordered body relation.
private structure Frag where
  size : Nat
  build : Emitter

private def enumWalk (code : Array Inst) (line : Tape) :
    Nat → List Thread → Std.HashSet Nat → Row → Row
  | 0, _, _, out => out.reverse
  | _ + 1, [], _, out => out.reverse
  | fuel + 1, t :: todo, seen, out =>
    let key := t.pos * code.size + t.pc
    if seen.contains key then enumWalk code line fuel todo seen out
    else
      let seen := seen.insert key
      match code.getD t.pc .dead with
      | .accept => enumWalk code line fuel todo seen (⟨t.pos, t.caps, false⟩ :: out)
      | op => enumWalk code line fuel (step line t todo op) seen out

private def tabulate (line : Tape) (a : Frag) : Table :=
  let (k, code) := a.build 0 #[.accept]
  let fuel := max 2 (line.size + 1) * code.size * (line.size + 1) + 2
  indices line.size fun i => enumWalk code line fuel [⟨k, i, []⟩] {} []

private def atom (r : Table) : Frag := ⟨1, fun k s => add s (.span r k)⟩
private def shrink (line : Tape) (a : Frag) : Frag := atom (tabulate line a)

private def pairFit (line : Tape) (a b : Frag) : Frag × Frag :=
  if a.size + b.size + 1 < instructionLimit then (a, b)
  else
    (if a.size > instructionLimit / 2 - 2 then shrink line a else a,
     if b.size > instructionLimit / 2 - 2 then shrink line b else b)

private def sequenceF (line : Tape) (left right : Frag) : Frag :=
  let (a, b) := pairFit line left right
  ⟨a.size + b.size + 1, fun k s =>
    let (e, s) := b.build k s
    a.build e s⟩

private def countedF (line : Tape) (a : Frag) (lo : Nat) (hi : Option Nat) (g : Bool) : Frag :=
  let n := line.size
  let bound := min instructionLimit (hi.getD (max 1 lo)) * (a.size + 1) + 2
  if bound < instructionLimit then ⟨bound, copies a.build lo g hi⟩
  else match hi with
    | some h =>
      let r := tabulate line a
      if h == lo then atom (power n r lo)
      else
        let tail := optionalPower n r g (h - lo)
        atom (if lo == 0 then tail else comp (power n r lo) tail)
    | none =>
      let body := if a.size + 3 < instructionLimit then a else shrink line a
      let loop : Frag := ⟨body.size + 3, copies body.build (min 1 lo) g none⟩
      if lo <= 1 then loop
      else sequenceF line (atom (power n (tabulate line a) (lo - 1))) loop

private def compact (line : Tape) : Re → Frag
  | .eps => ⟨1, emit .eps⟩
  | .check p => ⟨1, emit (.check p)⟩
  | .charP p => ⟨1, emit (.charP p)⟩
  | .octet p => ⟨1, emit (.octet p)⟩
  | .cat a b => sequenceF line (compact line a) (compact line b)
  | .alt a b =>
    let (a, b) := pairFit line (compact line a) (compact line b)
    ⟨a.size + b.size + 1, fun k s =>
      let (b', s) := b.build k s
      let (a', s) := a.build k s
      add s (.split a' b')⟩
  | .capture id a =>
    let b := compact line a
    let b := if b.size + 2 < instructionLimit then b else shrink line b
    ⟨b.size + 2, fun k s =>
      let (e, s) := add s (.leave id k)
      let (x, s) := b.build e s
      add s (.enter id x)⟩
  | .rep a lo hi g =>
    if hi.any (· < lo) then ⟨1, fun _ s => add s .dead⟩
    else if hi == some 0 then ⟨1, emit .eps⟩
    else countedF line (compact line a) lo hi g

private def searchTape (prog : Prog) (line : Tape) : List Found :=
  match prog with
  | .nfa k code => runNFA k code line
  | .counted r =>
    match fit line.size r with
    | none => []
    | some i =>
      match compile i.expr with
      | .nfa k code => runNFA k code line
      | .counted s =>
        let (k, code) := (compact line s).build 0 #[.accept]
        runNFA k code line true

def findAll (prog : Prog) (line : Array Char) (left : Option Char := none) : List Found :=
  let tape := {mkTape line with left := left}
  let hits := searchTape prog tape
  if tape.owner.isEmpty then hits else hits.map tape.project

end Rip.Matcher
