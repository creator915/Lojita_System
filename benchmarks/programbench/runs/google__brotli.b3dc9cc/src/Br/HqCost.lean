import Br.EncodeCommand
namespace Br.HqCost

open Br.EncodeCommand

-- Costs are in sixteenths of a bit. Fractional log by interpolation inside a
-- dyadic interval; eager tables are small and independent of the static words.
def log16 (v : Nat) : Nat :=
  let k := v.log2
  k*16 + (((v - (1 <<< k)) <<< 4) >>> k)

private def literalEstimate (total f : Nat) : Nat :=
  let plain := log16 (max 1 total) - log16 (max 1 f) + 1
  (if plain < 16 then 8 + plain / 2 else plain) + (if total < 2000 then 4 else 0)

private def adapt (prior total f : Nat) : Nat :=
  if total == 0 then prior
  else if f == 0 then min (prior+52) (max (prior+10) (log16 (total+1)+8))
  else
    let w := min total 80
    (prior*8 + w * max 6 (log16 total - log16 f)) / (w+8)

private def bump (a : Array Nat) (i : Nat) : Array Nat := a.modify i (·+1)

def countBytes (src : Array UInt8) (lo hi : Nat) : Array Nat := Id.run do
  let mut a := Array.replicate 256 0
  for i in [lo:hi] do a := bump a src[i]!.toNat
  return a

structure Rates where
  lit : Array Nat
  cmd : Array Nat
  dst : Array Nat
  deriving Inhabited

private def firstCmd : Array Nat := (Array.range 704).map fun i =>
  log16 (11+i)

private def firstDst : Array Nat := (Array.range 64).map fun i =>
  log16 (20+i)

def initial (counts : Array Nat) (n : Nat) : Rates :=
  ⟨counts.map (fun f => literalEstimate n f), firstCmd, firstDst⟩

/-- Avoid the expensive word probes on a large, nearly uniform byte tile.
    This alone never suppresses the raw dictionary or history match search. -/
def noiseLike (freq : Array Nat) (n : Nat) : Bool :=
  n ≥ 4096 && freq.all (fun f => f ≤ n/128 + 8) &&
    freq.foldl (fun c f => if f == 0 then c else c+1) 0 ≥ 250

def prefixCosts (r : Rates) (src : Array UInt8) (lo hi : Nat) : Array Nat := Id.run do
  let mut a := (Array.emptyWithCapacity (hi-lo+1)).push 0
  let mut sum := 0
  for i in [lo:hi] do
    sum := sum + r.lit[src[i]!.toNat]!
    a := a.push sum
  return a

private def smallIns : Array Nat := (Array.range 256).map fun i =>
  (getLength insBases insWidths i).sym
private def smallCopy : Array Nat := (Array.range 256).map fun i =>
  (getLength copyBases copyWidths i).sym

@[inline] def insSym (x : Nat) : Nat :=
  if x < 256 then smallIns[x]! else (getLength insBases insWidths x).sym

@[inline] def copySym (x : Nat) : Nat :=
  if x < 256 then smallCopy[x]! else (getLength copyBases copyWidths x).sym

def distanceCost (r : Rates) (dc : Nat) : Nat :=
  let d := ({} : Params).pack dc
  r.dst[d.sym]! + d.width*16

def tailCost (r : Rates) (len : Nat) : Nat :=
  if len == 0 then 0 else
    let i := insSym len
    r.cmd[commandSymbol i 2 false]! + 16*insWidths[i]!

structure Sample where
  lits : Array Nat
  cmds : Array Nat
  dists : Array Nat
  extra : Nat
  deriving Inhabited

/-- Train on emitted literal bytes, NOT on the bytes inside copies. clipLo
    omits the fixed, already-accounted-for literal carry from an earlier tile. -/
def sample (src : Array UInt8) (start clipLo stop : Nat) (h : Cache) (cs : Array Command) : Sample := Id.run do
  let (ts,_) := tokens cs start h
  let mut lits := Array.replicate 256 0
  let mut cmds := Array.replicate 704 0
  let mut dists := Array.replicate 64 0
  let mut extra := 0
  for t in ts do
    for i in [max t.literalStart clipLo:min stop (t.literalStart+t.insertLen)] do
      lits := bump lits src[i]!.toNat
    cmds := bump cmds t.symbol
    extra := extra+t.ins.width+t.copy.width
    if let some dc := t.dist then
      let d := ({} : Params).pack dc
      dists := bump dists d.sym
      extra := extra + d.width
  return ⟨lits,cmds,dists,extra⟩

private def update (prior counts : Array Nat) : Array Nat :=
  let total := counts.foldl (·+·) 0
  (Array.range prior.size).map (fun i => adapt prior[i]! total counts[i]!)

def trained (prior : Rates) (s : Sample) : Rates :=
  ⟨update prior.lit s.lits, update prior.cmd s.cmds, update prior.dst s.dists⟩

-- Entropy + a small tree description estimate to compare complete paths. In
-- particular a single used prefix symbol has zero payload bits, not one.
private def treeScore (a : Array Nat) : Nat := Id.run do
  let total := a.foldl (·+·) 0
  let logTotal := log16 total
  let mut used := 0
  let mut sum := 0
  for f in a do
    if f != 0 then
      used := used+1
      sum := sum + f*(logTotal - log16 f)
  let header := if used == 0 then 0 else if used ≤ 4 then 4+used*(a.size-1).log2.succ
                else 22 + 3*used
  return sum + header*16

def score (s : Sample) : Nat := treeScore s.lits + treeScore s.cmds + treeScore s.dists + 16*s.extra

end Br.HqCost


