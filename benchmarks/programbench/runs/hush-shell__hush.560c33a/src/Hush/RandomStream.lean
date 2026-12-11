import Std.Tactic
namespace Hush.RandomStream

-- PCG32 is used only to expand the low 64 bits of the seed to a 256-bit
-- key. Emit after advancing the LCG; the first emitted word is key word 0.
private def seedKey : Nat → UInt64 → Nat
  | 0, _ => 0
  | n + 1, state =>
    let s := state * 6364136223846793005 + 11634580027462260723
    let x := (((s >>> 18) ^^^ s) >>> 27).toUInt32
    let r := (s >>> 59).toUInt32
    let w := (x >>> r) ||| (x <<< (32 - r))
    w.toNat ||| ((seedKey n s) <<< 32)

private structure Four where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

private structure Block where
  r0 : Four
  r1 : Four
  r2 : Four
  r3 : Four

private def rol (w n : UInt32) : UInt32 := (w <<< n) ||| (w >>> (32 - n))

private def quarter (a b c d : UInt32) : Four :=
  let a := a + b
  let d := rol (d ^^^ a) 16
  let c := c + d
  let b := rol (b ^^^ c) 12
  let a := a + b
  let d := rol (d ^^^ a) 8
  let c := c + d
  let b := rol (b ^^^ c) 7
  ⟨a, b, c, d⟩

private def doubleRound (x : Block) : Block :=
  let p := quarter x.r0.a x.r1.a x.r2.a x.r3.a
  let q := quarter x.r0.b x.r1.b x.r2.b x.r3.b
  let r := quarter x.r0.c x.r1.c x.r2.c x.r3.c
  let s := quarter x.r0.d x.r1.d x.r2.d x.r3.d
  let i := quarter p.a q.b r.c s.d
  let j := quarter q.a r.b s.c p.d
  let k := quarter r.a s.b p.c q.d
  let l := quarter s.a p.b q.c r.d
  ⟨⟨i.a, j.a, k.a, l.a⟩, ⟨l.b, i.b, j.b, k.b⟩,
   ⟨k.c, l.c, i.c, j.c⟩, ⟨j.d, k.d, l.d, i.d⟩⟩

private def rowOfNat (n : Nat) : Four :=
  ⟨n.toUInt32, (n >>> 32).toUInt32, (n >>> 64).toUInt32, (n >>> 96).toUInt32⟩

-- Feed forward in UInt32 (wrapping), then pack little-endian words.
private def finishRow (x base : Four) : Nat :=
  (x.a + base.a).toNat ||| ((x.b + base.b).toNat <<< 32) |||
    ((x.c + base.c).toNat <<< 64) ||| ((x.d + base.d).toNat <<< 96)

private def blockBits (key : Nat) (counter : UInt64) : Nat :=
  let base : Block :=
    ⟨⟨0x61707865, 0x3320646e, 0x79622d32, 0x6b206574⟩,
     rowOfNat key, rowOfNat (key >>> 128),
     ⟨counter.toUInt32, (counter >>> 32).toUInt32, 0, 0⟩⟩
  let x := doubleRound (doubleRound (doubleRound (doubleRound base)))
  finishRow x.r0 base.r0 ||| ((finishRow x.r1 base.r1) <<< 128) |||
    ((finishRow x.r2 base.r2) <<< 256) ||| ((finishRow x.r3 base.r3) <<< 384)

-- State packs key (256 bits), next block counter (64), count of unread
-- u64s (3), then the unread u64s, least-significant word first.
private def pack (key : Nat) (counter : UInt64) (left buf : Nat) : Nat :=
  key ||| (counter.toNat <<< 256) ||| (left <<< 320) ||| (buf <<< 323)

/-- Start a stream. For signed seeds, pass the residue modulo 2^64. -/
def initial (seed : Nat) : Nat := seedKey 8 seed.toUInt64

/-- Consume one u64 and return (word, next opaque state). -/
def draw (state : Nat) : Nat × Nat :=
  let key := state % (2^256)
  let counter := (state >>> 256).toUInt64
  let left := (state >>> 320) % 8
  if left = 0 then
    let buf := blockBits key counter
    (buf.toUInt64.toNat, pack key (counter + 1) 7 (buf >>> 64))
  else
    let buf := state >>> 323
    (buf.toUInt64.toNat, pack key counter (left - 1) (buf >>> 64))

/-- Interpret a drawn u64 as a double in [0,1) using its high 53 bits. -/
def unitFloat (word : Nat) : Float :=
  (word.toUInt64 >>> 11).toFloat / 9007199254740992.0

/-- Convenience wrapper retaining the state after the float draw. -/
def drawFloat (state : Nat) : Float × Nat :=
  let (w, s) := draw state
  (unitFloat w, s)

end Hush.RandomStream
