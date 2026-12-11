import Ztool.Types
import Ztool.Entropy
namespace Ztool.Sequences

open Ztool.Types Ztool.Entropy

structure Tables where
  ll : Fse := {}
  off : Fse := {}
  ml : Fse := {}
  deriving Inhabited

structure Reps where
  a : Nat := 1
  b : Nat := 4
  c : Nat := 8
  deriving Inhabited

def defaultLL : Result Fse := buildFse 6 <| (Array.range 36).map fun s =>
  if s == 0 then 4 else if s == 1 || s == 25 then 3
  else if s ≥ 32 then -1 else if s ≤ 12 || (16 ≤ s && s ≤ 26) then 2 else 1

def defaultOff : Result Fse := buildFse 5 <| (Array.range 29).map fun s =>
  if s ≥ 24 then -1 else if 6 ≤ s && s ≤ 8 then 2 else 1

def defaultML : Result Fse := buildFse 6 <| (Array.range 53).map fun s =>
  if s == 1 then 4 else if s == 2 then 3 else if 3 ≤ s && s ≤ 8 then 2
  else if s ≥ 46 then -1 else 1

private def useTable (d : Data) (p stop mode maxLog maxSym : Nat)
    (predef : Result Fse) (prev : Fse) : Result (Fse × Nat) := do
  match mode with
  | 0 => return (← predef,p)
  | 1 =>
    let sym := octet d p
    if p ≥ stop || sym > maxSym then throw formatError
    return (Fse.one sym,p+1)
  | 2 => readFse d p stop maxLog maxSym
  | _ =>
    if prev.cells.isEmpty then throw formatError
    return (prev,p)

private def llCode (s : Nat) : Nat × Nat :=
  if s < 16 then (s,0)
  else if s < 20 then (16+2*(s-16),1)
  else if s < 22 then (24+4*(s-20),2)
  else if s < 24 then (32+8*(s-22),3)
  else if s == 24 then (48,4)
  else (1 <<< (s-19),s-19)

private def mlCode (s : Nat) : Nat × Nat :=
  if s < 32 then (3+s,0)
  else if s < 36 then (35+2*(s-32),1)
  else if s < 38 then (43+4*(s-36),2)
  else if s < 40 then (51+8*(s-38),3)
  else if s < 42 then (67+16*(s-40),4)
  else if s == 42 then (99,5)
  else (3+(1 <<< (s-36)),s-36)

-- The front of the updated history is the effective distance, not the
-- encoded value. With zero literals the three repeat selectors shift by one.
def resolve (r : Reps) (value litLen : Nat) : Reps :=
  if value > 3 then ⟨value-3,r.a,r.b⟩ else
  match value + (if litLen == 0 then 1 else 0) with
  | 1 => r
  | 2 => ⟨r.b,r.a,r.c⟩
  | 3 => ⟨r.c,r.a,r.b⟩
  | _ => ⟨r.a-1,r.a,r.b⟩

def copyRange (dst src : Data) (start stop : Nat) : Data := Id.run do
  let mut out := dst
  for i in [start:stop] do out := out.push (src[i]?.getD 0)
  return out

private def copyMatch (dst dict : Data) (dictStart dist n window : Nat) : Result Data := do
  if dist == 0 then throw formatError
  let mut out := dst
  let mut count := n
  if dist > out.size then
    -- A match starting in the dictionary may extend into frame output.
    let back := dist-out.size
    if out.size > window || back > dict.size-dictStart then throw formatError
    let k := min back count
    let j := dict.size-back
    out := copyRange out dict j (j+k)
    count := count-k
  else if dist > window then throw formatError
  -- Read from the growing destination so overlaps (including distance 1)
  -- generate new history for the remainder of this very match.
  for _ in [:count] do
    let b := out[out.size-dist]?.getD 0
    out := out.push b
  return out

private def numSequences (d : Data) (p stop : Nat) : Result (Nat × Nat) := do
  if p ≥ stop then throw formatError
  let b := octet d p
  if b < 128 then return (b,p+1)
  if b < 255 then
    if p+2 > stop then throw formatError
    return ((b-128)*256 + octet d (p+1),p+2)
  if p+3 > stop then throw formatError
  return (32512+getLE d (p+1) 2,p+3)

def memError : String := "Frame requires too much memory for decoding"

-- limit bounds this block (and declared content size); budget bounds retained
-- output across all frames. Neither is an allocation request from the input.
def readSequences (d : Data) (p stop : Nat) (lits dst dict : Data)
    (window limit budget : Nat) (prev : Tables) (hist : Reps) (dictStart : Nat := 0) :
    Result (Data × Tables × Reps) := do
  let (num,q) ← numSequences d p stop
  let minEnd := dst.size + lits.size + 3*num
  if minEnd > limit then throw formatError
  if minEnd > budget then throw memError
  if num == 0 then
    if q != stop then throw formatError
    return (copyRange dst lits 0 lits.size,prev,hist)
  if q ≥ stop then throw formatError
  let modes := octet d q
  if modes % 4 != 0 then throw formatError
  let (ll,q) ← useTable d (q+1) stop (modes/64) 9 35 defaultLL prev.ll
  let (off,q) ← useTable d q stop (modes/16%4) 8 31 defaultOff prev.off
  let (ml,q) ← useTable d q stop (modes/4%4) 9 52 defaultML prev.ml
  let r ← reverseStream d q stop
  let (s₁,r) ← r.take ll.log
  let (s₂,r) ← r.take off.log
  let (s₃,r) ← r.take ml.log
  let mut sl := s₁
  let mut so := s₂
  let mut sm := s₃
  let mut cur := r
  let mut pos := 0
  let mut reps := hist
  let mut out := dst
  for i in [:num] do
    let l ← ll.lookup sl
    let o ← off.lookup so
    let m ← ml.lookup sm
    let (lenL,bitsL) := llCode l.symbol
    let (lenM,bitsM) := mlCode m.symbol
    let (vO,r) ← cur.take o.symbol
    let (vM,r) ← r.take bitsM
    let (vL,r) ← r.take bitsL
    let nl := lenL+vL
    let nm := lenM+vM
    let last := out.size+nl+nm
    if last > limit || pos+nl > lits.size then throw formatError
    if last > budget then throw memError
    out := copyRange out lits pos (pos+nl)
    pos := pos+nl
    reps := resolve reps ((1 <<< o.symbol)+vO) nl
    out ← copyMatch out dict dictStart reps.a nm window
    cur := r
    if i+1 < num then
      let (x,r) ← cur.take l.bits
      let (y,r) ← r.take m.bits
      let (z,r) ← r.take o.bits
      sl := l.base+x
      sm := m.base+y
      so := o.base+z
      cur := r
  let last := out.size+(lits.size-pos)
  if cur.left != 0 || last > limit then throw formatError
  if last > budget then throw memError
  return (copyRange out lits pos lits.size,⟨ll,off,ml⟩,reps)

end Ztool.Sequences
