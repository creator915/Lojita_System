import Std
namespace Arena.Twist

structure Gen where
  mt : Array UInt32
  idx : Nat

def init (seed : Nat) : Gen := Id.run do
  let mut x := UInt32.ofNat seed
  let mut a := (Array.emptyWithCapacity 624).push x
  for i in [1:624] do
    x := (1812433253 : UInt32) * (x ^^^ (x >>> 30)) + UInt32.ofNat i
    a := a.push x
  return ⟨a, 0⟩

-- Twist one word at a time; wrapped reads see already updated words.
def next (g : Gen) : Nat × Gen :=
  let a := g.mt
  let i := g.idx
  let j := (i + 1) % 624
  let y := (a[i]?.getD 0 &&& 0x80000000) ||| (a[j]?.getD 0 &&& 0x7fffffff)
  let x := a[(i + 397) % 624]?.getD 0 ^^^ (y >>> 1) ^^^
    (if y &&& 1 == 0 then 0 else 0x9908b0df)
  let t := x ^^^ (x >>> 11)
  let t := t ^^^ ((t <<< 7) &&& 0x9d2c5680)
  let t := t ^^^ ((t <<< 15) &&& 0xefc60000)
  ((t ^^^ (t >>> 18)).toNat, ⟨a.setIfInBounds i x, j⟩)

def radix : Nat := 4294967296

-- A deterministic sampler need never try more than a full MT period:
-- revisiting the same state after only rejections would loop forever.
def retry (draw : Gen → Option Nat × Gen) (n : Nat) (g : Gen) : Nat × Gen :=
  match draw g with
  | (some x, s) => (x, s)
  | (none, s) =>
    match n with
    | 0 => (0, s)
    | k + 1 => retry draw k s

def budget : Nat := 2 ^ 19937

-- Modern libstdc++: multiply-high with rejection, or concatenate
-- a bounded high part and a full low word for wider ranges.
def uniform (g : Gen) (size : Nat) : Nat × Gen :=
  if size == 0 then (0, g)
  else if h : size ≤ radix then
    retry (fun s =>
      let (x, s) := next s
      let p := x * size
      (if p % radix < radix % size then none else some (p / radix), s))
      budget g
  else
    retry (fun s =>
      let (hi, s) := uniform s ((size - 1) / radix + 1)
      let (lo, s) := next s
      let x := hi * radix + lo
      (if x < size then some x else none, s))
      budget g
termination_by size
decreasing_by
  have h₁ : 1 < radix := by decide
  have h₂ := Nat.div_lt_self (n := size - 1) (by omega) h₁
  omega

-- generate_canonical<double, 53>: the first word is least significant.
def real (g : Gen) : Float × Gen :=
  let (lo, g) := next g
  let (hi, g) := next g
  let x := ((UInt64.ofNat hi).toFloat * 4294967296.0 + (UInt64.ofNat lo).toFloat)
    / 18446744073709551616.0
  (if x < 1.0 then x else 1.0 - 1.0 / 9007199254740992.0, g)

end Arena.Twist

