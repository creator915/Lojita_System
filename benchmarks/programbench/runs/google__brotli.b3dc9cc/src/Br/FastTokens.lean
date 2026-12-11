import Br.Types
namespace Br.FastTokens

open Br.Types

def insertBits : Array Nat := #[0,0,0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,12,14,24]
def copyBits : Array Nat := #[0,0,0,0,0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,24]
def bases (w : Array Nat) (start : Nat) : Array Nat := Id.run do
  let mut base := start
  let mut out := #[]
  for k in w do
    out := out.push base
    base := base + (1 <<< k)
  return out
def insBase := bases insertBits 0
def copyBase := bases copyBits 2

def lengthCode (base : Array Nat) (v : Nat) : Nat := Id.run do
  for i in [1:base.size] do
    if base[i]! > v then return i-1
  return base.size-1

structure Cmd where
  symbol : Nat
  insAt : Nat
  nLit : Nat
  width : Nat
  extra : Nat
  ds : Nat
  dw : Nat
  dx : Nat
  deriving Inhabited, Repr

-- dist=0 denotes last distance; absent means the meta-block ends with literals.
def command (atPos nLit nCopy : Nat) (implicitDist : Bool) (dist : Option Nat) : Cmd := Id.run do
  let i := lengthCode insBase nLit
  let c := lengthCode copyBase nCopy
  let grp := if implicitDist then c/8 else (#[2,3,6,4,5,8,7,9,10] : Array Nat)[(i/8)*3+c/8]!
  let sym := grp*64 + i%8*8 + c%8
  let wI := insertBits[i]!
  let width := wI + copyBits[c]!
  let extra := nLit-insBase[i]! + ((nCopy-copyBase[c]!) <<< wI)
  let mut ds := 64
  let mut dw := 0
  let mut dx := 0
  if !implicitDist then
    if let some d := dist then
      if d == 0 then ds := 0
      else
        dw := (d+3).log2-1
        let half := ((d+3) >>> dw) &&& 1
        ds := 16 + (dw-1)*2 + half
        dx := (d+3) % (1 <<< dw)
  return ⟨sym,atPos,nLit,width,extra,ds,dw,dx⟩

def hashAt (a : Octets) (p ml lg : Nat) : Nat := Id.run do
  let mut bytes := a[p]!.toUInt64 ||| (a[p+1]!.toUInt64 <<< 8) |||
    (a[p+2]!.toUInt64 <<< 16) ||| (a[p+3]!.toUInt64 <<< 24)
  if ml >= 5 then bytes := bytes ||| (a[p+4]!.toUInt64 <<< 32)
  if ml >= 6 then bytes := bytes ||| (a[p+5]!.toUInt64 <<< 40)
  let top := bytes <<< (64-ml*8).toUInt64
  return ((top * 0x1e35a7bd) >>> (64-lg).toUInt64).toNat

def agrees (a : Octets) (p cand ml : Nat) : Bool := Id.run do
  if p <= cand || p-cand > 262128 then return false
  for j in [0:ml] do
    if a[p+j]! != a[cand+j]! then return false
  return true

def matchLength (a : Octets) (p cand ml limit : Nat) : Nat := Id.run do
  for j in [ml:limit-p] do
    if a[p+j]! != a[cand+j]! then return j
  return limit-p

def tableLog (q n : Nat) : Nat :=
  let sz := max 8 ((n-1).log2 + 1)
  if q == 0 then min 15 (sz ||| 1) else min 17 sz

structure Scan where
  table : Array Nat
  cmds : Array Cmd
  cut : Nat := 0

-- Fast profiles probe a single candidate slot per hash, with an increasing
-- stride on misses. The short-prefix pass and long-prefix pass seed the
-- slots at a match boundary differently.
def scan (a : Octets) (q base stop frameEnd lg : Nat) (table : Array Nat)
    (litStart blockStart : Nat) (costly : Bool := false) : Scan := Id.run do
  let ml := if q == 0 then 5 else if lg < 16 then 4 else 6
  let lim := min (frameEnd-16) (stop-ml)
  let mut slots := table
  let mut out := #[]
  let mut p := base+1
  let mut lit := litStart
  let mut last := 0
  let mut skip := 32
  let mut phase := 0
  for _ in [base:stop] do
    if p >= lim then break
    if phase == 0 && p+skip/32 > lim then break
    if phase != 0 then
      if q == 1 && ml == 4 && phase == 1 then
        slots := slots.set! (hashAt a (p-2) ml lg) (p-2)
        slots := slots.set! (hashAt a (p-3) ml lg) (p-1)
      else
        let back := if ml == 6 then 5 else 3
        for i in [0:back] do
          let k := p-(back-i)
          slots := slots.set! (hashAt a k ml lg) k
    let h := hashAt a p ml lg
    let cand := if phase == 0 && 0 < last && last <= p && agrees a p (p-last) ml
      then p-last else slots[h]!
    slots := slots.set! h p
    if agrees a p cand ml then
      if costly && phase == 0 && p-lit >= 6210 && p-lit >= (lit-blockStart)*50 then
        return ⟨slots,out,p⟩
      let d := p-cand
      let m := matchLength a p cand ml stop
      if phase == 0 then
        out := out.push (command lit (p-lit) 2 false (some (if d == last then 0 else d)))
        out := out.push (command 0 0 (m-2) (m-2 < 70) (some 0))
        phase := 1
      else
        out := out.push (command 0 0 m false (some d))
        phase := 2
      last := d
      p := p+m
      lit := p
    else
      if phase == 0 then
        p := p+skip/32
        skip := skip+1
      else
        phase := 0
        p := p+1
        skip := 32
  if lit < stop then out := out.push (command lit (stop-lit) 2 false none)
  return ⟨slots,out,0⟩

end Br.FastTokens

