import LojitaCtx.Posix.Types
namespace Xsv.RowRandom

-- HC-128, with the argument encoded at the low end of the 32-byte key/IV
-- seed. All table additions and rotations are on wrapping 32-bit words.
structure Stream where
  p : Array UInt32
  q : Array UInt32
  pos : Nat
  deriving Inhabited

private def ror (x r : UInt32) : UInt32 := (x >>> r) ||| (x <<< (32-r))

private def f1 (x : UInt32) : UInt32 := ror x 7 ^^^ ror x 18 ^^^ (x >>> 3)
private def f2 (x : UInt32) : UInt32 := ror x 17 ^^^ ror x 19 ^^^ (x >>> 10)

private def stepHalf (p q : Array UInt32) (i : Nat) (first init : Bool) : UInt32 × Array UInt32 :=
  let x := p[(i+509)%512]?.getD 0
  let y := p[(i+502)%512]?.getD 0
  let z := p[(i+1)%512]?.getD 0
  let v := p[(i+500)%512]?.getD 0
  let t := if first then (ror x 10 ^^^ ror z 23) + ror y 8
           else (ror x 22 ^^^ ror z 9) + ror y 24
  let val := (p[i]?.getD 0) + t
  let h := (q[(v &&& 255).toNat]?.getD 0) + (q[256+((v >>> 16) &&& 255).toNat]?.getD 0)
  let out := val ^^^ h
  (out, p.setIfInBounds i (if init then out else val))

def seeded (seed : UInt64) : Stream := Id.run do
  let lo := seed.toUInt32
  let hi := (seed >>> 32).toUInt32
  let mut w : Array UInt32 := #[lo,hi,0,0,lo,hi,0,0,0,0,0,0,0,0,0,0]
  for i in [16:1280] do
    let v := f2 (w[i-2]?.getD 0) + (w[i-7]?.getD 0) + f1 (w[i-15]?.getD 0) +
             (w[i-16]?.getD 0) + UInt32.ofNat i
    w := w.push v
  let mut p := w.extract 256 768
  let mut q := w.extract 768 1280
  for i in [0:512] do
    p := (stepHalf p q i true true).2
  for i in [0:512] do
    q := (stepHalf q p i false true).2
  return ⟨p,q,0⟩

def next32 (g : Stream) : UInt32 × Stream :=
  if g.pos < 512 then
    let (v, p) := stepHalf g.p g.q g.pos true false
    (v, ⟨p, g.q, g.pos+1⟩)
  else
    let (v, q) := stepHalf g.q g.p (g.pos%512) false false
    (v, ⟨g.p, q, (g.pos+1)%1024⟩)

def next64 (g : Stream) : UInt64 × Stream :=
  let (lo, g) := next32 g
  let (hi, g) := next32 g
  ((hi.toUInt64 <<< 32) ||| lo.toUInt64, g)

-- Bounded sampling by widening multiply. The one-shot integer distribution
-- rejects products whose low word lies above the leading-zeros zone.
private def reject (range zone fuel : Nat) (g : Stream) : Nat × Stream :=
  let (x, g') := next64 g
  let w := x.toNat * range
  let hi := w >>> 64
  match fuel with
  | 0 => (hi, g')
  | f+1 =>
    if (w &&& 0xffffffffffffffff) ≤ zone then (hi, g')
    else reject range zone f g'

def uniform (g : Stream) (range : Nat) : Nat × Stream :=
  if range == 0 then (0, g)
  else if range >= 0x10000000000000000 then
    let (v, s) := next64 g
    (v.toNat, s)
  else reject range ((range <<< (63 - range.log2)) - 1) 1024 g

-- Reservoir slots retain their order; replacement does not shuffle them.
private def fill {α : Type} (k i : Nat) (slots : Array α) (g : Stream) : List α → List α
  | [] => slots.toList
  | x::xs =>
    let (j, g) := uniform g (i+1)
    let slots := if j < k then slots.setIfInBounds j x else slots
    fill k (i+1) slots g xs

def reservoir {α : Type} (seed : UInt64) (k : Nat) (xs : List α) : List α :=
  if k == 0 then []
  else
    let (front, tail) := xs.splitAt k
    if tail.isEmpty then front else fill k k front.toArray (seeded seed) tail

end Xsv.RowRandom
