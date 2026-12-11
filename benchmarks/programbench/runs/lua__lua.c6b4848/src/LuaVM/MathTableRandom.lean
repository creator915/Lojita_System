import LuaVM.Types
import LuaVM.MathTableArgs
namespace LuaVM.MathTableRandom

open LuaVM.Types LuaVM.MathTableArgs

-- xoshiro256**. VM.rng is also the storage boundary; its high marker
-- distinguishes a saved state from an initial scalar supplied by the VM.
structure Gen where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

def rotate (x n : UInt64) : UInt64 := (x <<< n) ||| (x >>> (64 - n))

def advance (s : Gen) : UInt64 × Gen :=
  let r := rotate (s.b * 5) 7 * 9
  let t := s.b <<< 17
  let c := s.c ^^^ s.a
  let d := s.d ^^^ s.b
  (r, ⟨s.a ^^^ d, s.b ^^^ c, c ^^^ t, rotate d 45⟩)

def warm : Nat → Gen → Gen
  | 0, s => s
  | n+1, s => warm n (advance s).2

def seeded (a b : UInt64) : Gen := warm 16 ⟨a, 255, b, 0⟩

def stateMark : Nat := 2^256

def encode (s : Gen) : Nat :=
  stateMark ||| s.a.toNat ||| (s.b.toNat <<< 64) ||| (s.c.toNat <<< 128) ||| (s.d.toNat <<< 192)

def decode (n : Nat) : Gen :=
  if n < stateMark then seeded n.toUInt64 0
  else ⟨n.toUInt64, (n >>> 64).toUInt64, (n >>> 128).toUInt64, (n >>> 192).toUInt64⟩

def word (i : Int) : UInt64 := (i % wordSize).toNat.toUInt64
def signed (w : UInt64) : Int := wrapInt (Int.ofNat w.toNat)

def nextWord : M UInt64 := do
  let (r, s) := advance (decode (← get).rng)
  modify fun v => {v with rng := encode s}
  return r

def reseed (c : Call) : M (List Val) := do
  let (a, b) ←
    if c.args.isEmpty then do
      -- No external entropy source inside M. Return the chosen seed pair
      -- just as for an explicitly seeded stream, so it can be replayed.
      let a ← nextWord
      let b ← nextWord
      pure (signed a, signed b)
    else do
      let a ← c.integer 1
      let b ← c.optInt 2 0
      pure (a, b)
  modify fun v => {v with rng := encode (seeded (word a) (word b))}
  return [.int a, .int b]

-- Smallest low-bits mask covering [0,delta], including the full word.
def maskFor (delta : UInt64) : UInt64 :=
  let m := delta ||| (delta >>> 1)
  let m := m ||| (m >>> 2)
  let m := m ||| (m >>> 4)
  let m := m ||| (m >>> 8)
  let m := m ||| (m >>> 16)
  m ||| (m >>> 32)

def project (delta mask : UInt64) : Nat → UInt64 → M UInt64
  | 0, _ => pure 0
  | n+1, r => do
    let x := r &&& mask
    if x <= delta then return x
    project delta mask n (← nextWord)

def interval (c : Call) (r : UInt64) (lower upper : Int) : M (List Val) := do
  if upper < lower then c.badArg 1 "interval is empty" else
    let delta := (upper - lower).toNat.toUInt64
    -- Bound by the entire state space, not by a retry budget tied to range size.
    let m ← project delta (maskFor delta) stateMark r
    return [.int (lower + Int.ofNat m.toNat)]

def sample (c : Call) : M (List Val) := do
  let r ← nextWord
  match c.args with
  | [] => return [.float ((r >>> 11).toFloat / 9007199254740992.0)]
  | [_] =>
    let u ← c.integer 1
    if u == 0 then return [.int (signed r)] else interval c r 1 u
  | [_, _] =>
    let l ← c.integer 1
    let u ← c.integer 2
    interval c r l u
  | _ => c.err "wrong number of arguments"

end LuaVM.MathTableRandom
