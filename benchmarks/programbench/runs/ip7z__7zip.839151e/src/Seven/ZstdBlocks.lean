import Seven.ZstdEntropy
import Seven.ZstdLiterals
namespace Seven.ZstdBlocks
open Seven.ZstdEntropy Seven.ZstdLiterals

-- RFC 8878 section 3.1.1.3.2.2 distributions (encoded as probability+1).
def llDefault : Result Fse := makeFse 6 ((Array.range 36).map fun i =>
  if i == 0 then 5 else if i == 1 || i == 25 then 4 else
  if i ≤ 12 || (16 ≤ i && i ≤ 24) || i == 26 then 3 else
  if i < 32 then 2 else 0)

def mlDefault : Result Fse := makeFse 6 ((Array.range 53).map fun i =>
  if i == 1 then 5 else if i == 2 then 4 else if 3 ≤ i && i ≤ 8 then 3
  else if i < 46 then 2 else 0)

def ofDefault : Result Fse := makeFse 5 ((Array.range 29).map fun i =>
  if 6 ≤ i && i ≤ 8 then 3 else if i < 24 then 2 else 0)

def seqTable (a : Array UInt8) (p stop mode maxLog count : Nat)
    (standard : Result Fse) (prev : Option Fse) : Result (Fse × Nat) := do
  match mode with
  | 0 => return (← standard, p)
  | 1 =>
    let s ← field a p 1 stop
    if s ≥ count then return ← invalid
    return (Fse.constant s, p+1)
  | 2 => readFse a p stop maxLog count
  | 3 => match prev with
         | some t => pure (t,p)
         | none => invalid
  | _ => invalid

def llRange (c : Nat) : Nat × Nat :=
  if c < 16 then (c,0) else if c < 20 then (16+(c-16)*2,1) else
  if c < 22 then (24+(c-20)*4,2) else if c < 24 then (32+(c-22)*8,3) else
  if c == 24 then (48,4) else (1 <<< (c-19), c-19)

def mlRange (c : Nat) : Nat × Nat :=
  if c < 32 then (c+3,0) else if c < 36 then (35+(c-32)*2,1) else
  if c < 38 then (43+(c-36)*4,2) else if c < 40 then (51+(c-38)*8,3) else
  if c < 42 then (67+(c-40)*16,4) else if c == 42 then (99,5) else
  ((1 <<< (c-36))+3, c-36)

structure Offsets where
  a : Nat := 1
  b : Nat := 4
  c : Nat := 8
  deriving Inhabited

def Offsets.select (r : Offsets) (v ll : Nat) : Offsets :=
  if v > 3 then ⟨v-3, r.a, r.b⟩ else
  match v + (if ll == 0 then 1 else 0) with
  | 1 => r
  | 2 => ⟨r.b, r.a, r.c⟩
  | 3 => ⟨r.c, r.a, r.b⟩
  | _ => ⟨r.a-1, r.a, r.b⟩

structure History where
  huff : Option Huff := none
  ll : Option Fse := none
  offt : Option Fse := none
  ml : Option Fse := none
  recent : Offsets := {}
  deriving Inhabited

def appendBytes (out : ByteArray) (a : Array UInt8) (p n : Nat) : ByteArray := Id.run do
  let mut buf := out
  for i in [:n] do buf := buf.push a[p+i]!
  return buf

def seqCount (a : Array UInt8) (p stop : Nat) : Result (Nat × Nat) := do
  let b ← field a p 1 stop
  if b < 128 then return (b,p+1)
  if b < 255 then return ((b-128)*256 + (← field a (p+1) 1 stop), p+2)
  return (0x7f00 + (← field a (p+1) 2 stop), p+3)

-- frameStart prevents references across frame boundaries. endOut is an
-- absolute exclusive write boundary, including the frame's block size limit.
def inflateBlock (a : Array UInt8) (p stop frameStart window endOut : Nat)
    (h : History) (out : ByteArray) : Result (History × ByteArray) := do
  let lits ← readLiterals a p stop (endOut-out.size) h.huff
  let h := {h with huff := lits.tree}
  let (n,s0) ← seqCount a lits.next stop
  if n == 0 then
    if s0 != stop then return ← invalid
    return (h, appendBytes out lits.data 0 lits.data.size)
  if out.size+lits.data.size+3*n > endOut then return ← invalid
  let mode ← field a s0 1 stop
  if mode%4 != 0 then return ← invalid
  let (lt,s1) ← seqTable a (s0+1) stop (mode/64) 9 36 llDefault h.ll
  let (ot,s2) ← seqTable a s1 stop (mode/16%4) 8 32 ofDefault h.offt
  let (mt,s3) ← seqTable a s2 stop (mode/4%4) 9 53 mlDefault h.ml
  let r ← Rev.start a s3 stop
  let (ls,r) ← r.take a lt.log
  let (os,r) ← r.take a ot.log
  let (ms,r) ← r.take a mt.log
  let mut ls := ls
  let mut os := os
  let mut ms := ms
  let mut bits := r
  let mut recent := h.recent
  let mut buf := out
  let mut lp := 0
  for i in [:n] do
    let lc ← lt.cell ls
    let oc ← ot.cell os
    let mc ← mt.cell ms
    let (mb, mn) := mlRange mc.symbol
    let (lb, ln) := llRange lc.symbol
    let (od,rr) ← bits.take a oc.symbol
    let (md,rr) ← rr.take a mn
    let (ld,rr) ← rr.take a ln
    bits := rr
    let ml := mb+md
    let ll := lb+ld
    if lp+ll > lits.data.size || buf.size+ll+ml > endOut then return ← invalid
    buf := appendBytes buf lits.data lp ll
    lp := lp+ll
    recent := recent.select ((1 <<< oc.symbol)+od) ll
    let dist := recent.a
    if dist == 0 || dist > window || frameStart+dist > buf.size then return ← invalid
    let refPos := buf.size-dist
    -- The source can overlap the destination; read from the growing output.
    for j in [:ml] do buf := buf.push buf[refPos+j]!
    if i+1 != n then
      let (x,rr) ← advance a bits lc
      let (y,rr) ← advance a rr mc
      let (z,rr) ← advance a rr oc
      ls := x
      ms := y
      os := z
      bits := rr
  if bits.left != 0 || buf.size + (lits.data.size-lp) > endOut then return ← invalid
  return (⟨lits.tree,some lt,some ot,some mt,recent⟩,
          appendBytes buf lits.data lp (lits.data.size-lp))

end Seven.ZstdBlocks
