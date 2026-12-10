import CapsLog.Types
import LojitaCtx.Posix.Types
namespace CapsLog.Crypto
open LojitaCtx.Posix
open CapsLog.Types (bytes)

-- SHA-256 processes eight words at a time, with wrapping UInt32 arithmetic.
-- The PBKDF2 inner loop never builds lists, indexes a schedule or rehashes pads.
private structure Words where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32

private def initial : Words :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

private def addWords (x y : Words) : Words :=
  ⟨x.w0 + y.w0, x.w1 + y.w1, x.w2 + y.w2, x.w3 + y.w3, x.w4 + y.w4, x.w5 + y.w5, x.w6 + y.w6, x.w7 + y.w7⟩

private def xorWords (x y : Words) : Words :=
  ⟨x.w0 ^^^ y.w0, x.w1 ^^^ y.w1, x.w2 ^^^ y.w2, x.w3 ^^^ y.w3, x.w4 ^^^ y.w4, x.w5 ^^^ y.w5, x.w6 ^^^ y.w6, x.w7 ^^^ y.w7⟩

@[inline] private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
@[inline] private def small0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
@[inline] private def small1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)
@[inline] private def big0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
@[inline] private def big1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
@[inline] private def choose (e f g : UInt32) : UInt32 := g ^^^ (e &&& (f ^^^ g))
@[inline] private def maj (a b c : UInt32) : UInt32 := (a &&& b) ^^^ (c &&& (a ^^^ b))

-- W[t] = W[t-16] + sigma0(W[t-15]) + W[t-7] + sigma1(W[t-2]).
private def expand8 (lo hi : Words) : Words :=
  let n0 := lo.w0 + small0 lo.w1 + hi.w1 + small1 hi.w6
  let n1 := lo.w1 + small0 lo.w2 + hi.w2 + small1 hi.w7
  let n2 := lo.w2 + small0 lo.w3 + hi.w3 + small1 n0
  let n3 := lo.w3 + small0 lo.w4 + hi.w4 + small1 n1
  let n4 := lo.w4 + small0 lo.w5 + hi.w5 + small1 n2
  let n5 := lo.w5 + small0 lo.w6 + hi.w6 + small1 n3
  let n6 := lo.w6 + small0 lo.w7 + hi.w7 + small1 n4
  let n7 := lo.w7 + small0 hi.w0 + n0 + small1 n5
  ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩

private def round8 (s k w : Words) : Words :=
  let t0 := s.w7 + big1 s.w4 + choose s.w4 s.w5 s.w6 + k.w0 + w.w0
  let a0 := t0 + big0 s.w0 + maj s.w0 s.w1 s.w2
  let e0 := s.w3 + t0
  let t1 := s.w6 + big1 e0 + choose e0 s.w4 s.w5 + k.w1 + w.w1
  let a1 := t1 + big0 a0 + maj a0 s.w0 s.w1
  let e1 := s.w2 + t1
  let t2 := s.w5 + big1 e1 + choose e1 e0 s.w4 + k.w2 + w.w2
  let a2 := t2 + big0 a1 + maj a1 a0 s.w0
  let e2 := s.w1 + t2
  let t3 := s.w4 + big1 e2 + choose e2 e1 e0 + k.w3 + w.w3
  let a3 := t3 + big0 a2 + maj a2 a1 a0
  let e3 := s.w0 + t3
  let t4 := e0 + big1 e3 + choose e3 e2 e1 + k.w4 + w.w4
  let a4 := t4 + big0 a3 + maj a3 a2 a1
  let e4 := a0 + t4
  let t5 := e1 + big1 e4 + choose e4 e3 e2 + k.w5 + w.w5
  let a5 := t5 + big0 a4 + maj a4 a3 a2
  let e5 := a1 + t5
  let t6 := e2 + big1 e5 + choose e5 e4 e3 + k.w6 + w.w6
  let a6 := t6 + big0 a5 + maj a5 a4 a3
  let e6 := a2 + t6
  let t7 := e3 + big1 e6 + choose e6 e5 e4 + k.w7 + w.w7
  let a7 := t7 + big0 a6 + maj a6 a5 a4
  let e7 := a3 + t7
  ⟨a7, a6, a5, a4, e7, e6, e5, e4⟩

private def compress (iv m0 m1 : Words) : Words :=
  let s := round8 iv ⟨0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5⟩ m0
  let s := round8 s ⟨0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174⟩ m1
  let m2 := expand8 m0 m1
  let s := round8 s ⟨0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da⟩ m2
  let m3 := expand8 m1 m2
  let s := round8 s ⟨0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967⟩ m3
  let m4 := expand8 m2 m3
  let s := round8 s ⟨0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85⟩ m4
  let m5 := expand8 m3 m4
  let s := round8 s ⟨0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070⟩ m5
  let m6 := expand8 m4 m5
  let s := round8 s ⟨0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3⟩ m6
  let m7 := expand8 m5 m6
  let s := round8 s ⟨0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2⟩ m7
  addWords iv s

private def byteAt (b : ByteArray) (i : Nat) : UInt8 := b[i]?.getD 0

private def wordAt (b : ByteArray) (i : Nat) : UInt32 :=
  ((byteAt b i).toUInt32 <<< 24) ||| ((byteAt b (i+1)).toUInt32 <<< 16) |||
  ((byteAt b (i+2)).toUInt32 <<< 8) ||| (byteAt b (i+3)).toUInt32

private def wordsAt (b : ByteArray) (i : Nat) : Words :=
  ⟨wordAt b i, wordAt b (i+4), wordAt b (i+8), wordAt b (i+12),
   wordAt b (i+16), wordAt b (i+20), wordAt b (i+24), wordAt b (i+28)⟩

private def wordBytes (w : UInt32) : Bytes :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

private def digestBytes (d : Words) : Bytes :=
  wordBytes d.w0 ++ wordBytes d.w1 ++ wordBytes d.w2 ++ wordBytes d.w3 ++
  wordBytes d.w4 ++ wordBytes d.w5 ++ wordBytes d.w6 ++ wordBytes d.w7

private def compressAt (s : Words) (b : ByteArray) (i : Nat) : Words :=
  compress s (wordsAt b i) (wordsAt b (i+32))

-- Finish a hash from a block-aligned midstate; encode the *total* bit length.
private def hashFrom (s : Words) (prefixBytes : Nat) (msg : Bytes) : Words :=
  let data := msg.toByteArray
  let bits := ((prefixBytes + data.size) * 8).toUInt64
  let tail := [(0x80 : UInt8)] ++ List.replicate ((119 - data.size % 64) % 64) (0 : UInt8) ++
              wordBytes (bits >>> 32).toUInt32 ++ wordBytes bits.toUInt32
  let padded := data ++ tail.toByteArray
  let rec go : Nat → Nat → Words → Words
    | 0, _, st => st
    | n+1, i, st => go n (i+64) (compressAt st padded i)
  go (padded.size / 64) 0 s

private structure Pads where
  inner : Words
  outer : Words

private def hmacPads (key : Bytes) : Pads :=
  let k := if key.length > 64 then digestBytes (hashFrom initial 0 key) else key
  let block := k ++ List.replicate (64 - k.length) 0
  let start (x : UInt8) := compressAt initial (block.map (· ^^^ x)).toByteArray 0
  ⟨start 0x36, start 0x5c⟩

-- The next digest is exactly 32 bytes; the existing pad block was 64 bytes.
private def finishDigest (st d : Words) : Words :=
  compress st d ⟨0x80000000, 0, 0, 0, 0, 0, 0, 768⟩

private def hmac (p : Pads) (msg : Bytes) : Words :=
  finishDigest p.outer (hashFrom p.inner 64 msg)

-- PBKDF2-HMAC-SHA-256 with dkLen=32: U1 xor ... xor U(1+extra).
private def pbkdf (password salt : Bytes) (extra : Nat) : Words :=
  let p := hmacPads password
  let u1 := hmac p (salt ++ [0, 0, 0, 1])
  let rec go : Nat → Words → Words → Words
    | 0, _, acc => acc
    | n+1, u, acc =>
      let v := finishDigest p.outer (finishDigest p.inner u)
      go n v (xorWords acc v)
  go extra u1 u1

-- AES works on four column-major, big-endian UInt32 columns. Each byte
-- lane of a word is a separate element of GF(2^8) modulo x^8+x^4+x^3+x+1.
-- The algebraic S-box uses no secret-indexed lookup table.
private structure Block where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32

private def blockAt (data : ByteArray) : Block :=
  ⟨wordAt data 0, wordAt data 4, wordAt data 8, wordAt data 12⟩

private def blockBytes (b : Block) : Bytes :=
  wordBytes b.a ++ wordBytes b.b ++ wordBytes b.c ++ wordBytes b.d

private def xorBlock (s k : Block) : Block :=
  ⟨s.a ^^^ k.a, s.b ^^^ k.b, s.c ^^^ k.c, s.d ^^^ k.d⟩

@[inline] private def xtime4 (x : UInt32) : UInt32 :=
  ((x <<< 1) &&& (0xfefefefe : UInt32)) ^^^ (((x >>> 7) &&& (0x01010101 : UInt32)) * 0x1b)

@[inline] private def select4 (x bits : UInt32) : UInt32 :=
  x &&& ((bits &&& (0x01010101 : UInt32)) * 0xff)

private def mul4 (x y : UInt32) : UInt32 :=
  let x1 := xtime4 x
  let x2 := xtime4 x1
  let x3 := xtime4 x2
  let x4 := xtime4 x3
  let x5 := xtime4 x4
  let x6 := xtime4 x5
  let x7 := xtime4 x6
  select4 x y ^^^ select4 x1 (y >>> 1) ^^^ select4 x2 (y >>> 2) ^^^
  select4 x3 (y >>> 3) ^^^ select4 x4 (y >>> 4) ^^^ select4 x5 (y >>> 5) ^^^
  select4 x6 (y >>> 6) ^^^ select4 x7 (y >>> 7)

private def square4 (x : UInt32) : UInt32 :=
  let bit (i : UInt32) : UInt32 := (x >>> i) &&& (0x01010101 : UInt32)
  bit 0 ^^^ (bit 1 * 4) ^^^ (bit 2 * 16) ^^^ (bit 3 * 64) ^^^
  (bit 4 * 0x1b) ^^^ (bit 5 * 0x6c) ^^^ (bit 6 * 0xab) ^^^ (bit 7 * 0x9a)

private def subWord (x : UInt32) : UInt32 :=
  -- Per-byte exponentiation to 254 gives inv(x) and maps zero to zero.
  let x2 := square4 x
  let x3 := mul4 x2 x
  let x12 := square4 (square4 x3)
  let x15 := mul4 x12 x3
  let x240 := square4 (square4 (square4 (square4 x15)))
  let y := mul4 (mul4 x240 x12) x2
  let r1 : UInt32 := ((y <<< 1) &&& (0xfefefefe : UInt32)) ||| ((y >>> 7) &&& (0x01010101 : UInt32))
  let r2 : UInt32 := ((y <<< 2) &&& (0xfcfcfcfc : UInt32)) ||| ((y >>> 6) &&& (0x03030303 : UInt32))
  let r3 : UInt32 := ((y <<< 3) &&& (0xf8f8f8f8 : UInt32)) ||| ((y >>> 5) &&& (0x07070707 : UInt32))
  let r4 : UInt32 := ((y <<< 4) &&& (0xf0f0f0f0 : UInt32)) ||| ((y >>> 4) &&& (0x0f0f0f0f : UInt32))
  y ^^^ r1 ^^^ r2 ^^^ r3 ^^^ r4 ^^^ 0x63636363

@[inline] private def rotWord (x : UInt32) : UInt32 := (x <<< 8) ||| (x >>> 24)

private def mixColumn (w : UInt32) : UInt32 :=
  let v := w ^^^ rotWord w
  let all := v ^^^ ((v <<< 16) ||| (v >>> 16))
  w ^^^ all ^^^ xtime4 v

private def mix (s : Block) : Block := ⟨mixColumn s.a, mixColumn s.b, mixColumn s.c, mixColumn s.d⟩

private def subShift (s : Block) : Block :=
  let a := subWord s.a
  let b := subWord s.b
  let c := subWord s.c
  let d := subWord s.d
  let col (p q r t : UInt32) : UInt32 :=
    (p &&& (0xff000000 : UInt32)) ||| (q &&& (0x00ff0000 : UInt32)) ||| (r &&& (0x0000ff00 : UInt32)) ||| (t &&& (0xff : UInt32))
  ⟨col a b c d, col b c d a, col c d a b, col d a b c⟩

private structure RoundKeys where
  first : Block
  middle : List Block
  last : Block

private def nextKey (prev : Block) (t : UInt32) : Block :=
  let a := prev.a ^^^ t
  let b := prev.b ^^^ a
  let c := prev.c ^^^ b
  ⟨a, b, c, prev.d ^^^ c⟩

private def schedule (key : Words) : RoundKeys :=
  let lo : Block := ⟨key.w0, key.w1, key.w2, key.w3⟩
  let hi : Block := ⟨key.w4, key.w5, key.w6, key.w7⟩
  let rec pairs : Nat → UInt32 → Block → Block → List Block × Block
    | 0, rc, l, h => ([h], nextKey l (subWord (rotWord h.d) ^^^ rc))
    | n+1, rc, l, h =>
      let even := nextKey l (subWord (rotWord h.d) ^^^ rc)
      let odd := nextKey h (subWord even.d)
      let (middle, last) := pairs n (rc <<< 1) even odd
      (h :: even :: middle, last)
  let (middle, last) := pairs 6 0x01000000 lo hi
  ⟨lo, middle, last⟩

private def encryptBlock (rk : RoundKeys) (counter : Block) : Block :=
  let s := rk.middle.foldl (fun x k => xorBlock (mix (subShift x)) k) (xorBlock counter rk.first)
  xorBlock (subShift s) rk.last

-- Increment the entire public 128-bit counter, big endian, modulo 2^128.
private def incCounter (x : Block) : Block :=
  let d := x.d + 1
  if d != 0 then { x with d }
  else
    let c := x.c + 1
    if c != 0 then { x with c, d }
    else
      let b := x.b + 1
      ⟨if b == 0 then x.a + 1 else x.a, b, c, d⟩

private structure Stream where
  counter : Block
  remaining : Bytes

private def nextByte (rk : RoundKeys) (st : Stream) : UInt8 × Stream :=
  match st.remaining with
  | y :: ys => (y, ⟨st.counter, ys⟩)
  | [] =>
    let b := encryptBlock rk st.counter
    ((b.a >>> 24).toUInt8, ⟨incCounter st.counter, (blockBytes b).drop 1⟩)

private def ctrLoop (rk : RoundKeys) : Bytes → Stream → Bytes → Bytes
  | [], _, rev => rev.reverse
  | x :: xs, st, rev =>
    let (y, st') := nextByte rk st
    ctrLoop rk xs st' ((x ^^^ y) :: rev)

private def crypt (rk : RoundKeys) (iv msg : Bytes) : Bytes :=
  ctrLoop rk msg ⟨blockAt iv.toByteArray, []⟩ []

-- Reference form for reasoning only. The production CTR loop above is
-- tail recursive; this model exposes that keystream state is independent
-- of the bytes fed to it.
private def ctrSpec (rk : RoundKeys) : Bytes → Stream → Bytes
  | [], _ => []
  | x :: xs, st =>
    let step := nextByte rk st
    (x ^^^ step.1) :: ctrSpec rk xs step.2

private theorem ctrLoop_spec (rk : RoundKeys) (xs : Bytes) (st : Stream) (rev : Bytes) :
    ctrLoop rk xs st rev = rev.reverse ++ ctrSpec rk xs st := by
  induction xs generalizing st rev with
  | nil => simp [ctrLoop, ctrSpec]
  | cons x xs ih =>
    cases h : nextByte rk st with
    | mk y st' => simp [ctrLoop, ctrSpec, h, ih, List.append_assoc]

private theorem ctrSpec_twice (rk : RoundKeys) (xs : Bytes) (st : Stream) :
    ctrSpec rk (ctrSpec rk xs st) st = xs := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => simp [ctrSpec, ih, UInt8.xor_assoc]

private theorem crypt_twice (rk : RoundKeys) (iv xs : Bytes) :
    crypt rk iv (crypt rk iv xs) = xs := by
  simp [crypt, ctrLoop_spec, ctrSpec_twice]

/-- Number of PBKDF2-HMAC-SHA-256 iterations for envelope version 1.
The password is encoded as UTF-8, dkLen is 32, and the block index is 1 (BE).
Neither the number of iterations nor a cost multiplier comes from the file. -/
def iterations : Nat := 600000

private def marker : Bytes := 0x89 :: bytes "CAPSLOG"
private def v1 : Bytes := marker ++ [1]

/-- Recognize a complete marker (even with unknown version) or a truncated
nonempty prefix. No valid UTF-8 Markdown starts with 0x89. The zero-byte
file remains a valid empty plaintext; it cannot be identified as encrypted. -/
def isEncrypted (contents : Bytes) : Bool :=
  let seen := contents.take marker.length
  !seen.isEmpty && seen == marker.take seen.length

/-- Return the *untrusted* salt only from a structurally complete v1 envelope.
It is for initial key derivation, not evidence that the password/file is valid. -/
def saltOf? (contents : Bytes) : Option Bytes :=
  if contents.take 9 == v1 && !(contents.drop 72).isEmpty then
    some ((contents.drop 9).take 16)
  else none

private structure Material where
  repoSalt : Bytes
  cipher : RoundKeys
  auth : Pads

private def fromMaster (salt : Bytes) (master : Words) : Material :=
  let root := hmacPads (digestBytes master)
  let enc := hmac root (bytes "CapsLog/v1/AES-256-CTR")
  let mac := hmac root (bytes "CapsLog/v1/HMAC-SHA-256")
  ⟨salt, schedule enc, hmacPads (digestBytes mac)⟩

private def deriveMaterial (password : String) (salt : Bytes) : Material :=
  fromMaster salt (pbkdf (bytes password) salt (iterations - 1))

-- Full-length comparison: control flow depends on list spines, not on byte
-- values or the position of a mismatch. Both tags have 32 bytes after framing.
private def tagDiff : Bytes → Bytes → UInt8 → UInt8
  | [], [], d => d
  | a :: as, b :: bs, d => tagDiff as bs (d ||| (a ^^^ b))
  | _, _, _ => 0xff


private theorem tagDiff_zero (xs ys : Bytes) (d : UInt8) :
    tagDiff xs ys d = 0 ↔ xs = ys ∧ d = 0 := by
  induction xs generalizing ys d with
  | nil => cases ys <;> simp [tagDiff]
  | cons a as ih =>
    cases ys with
    | nil => simp [tagDiff]
    | cons b bs =>
      simp only [tagDiff, ih, List.cons.injEq]
      constructor
      · intro ⟨ht, hw⟩
        have hd : d = 0 ∧ a ^^^ b = 0 := by
          exact UInt8.or_eq_zero_iff.mp hw
        exact ⟨⟨UInt8.xor_eq_zero_iff.mp hd.2, ht⟩, hd.1⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        simp

private def sealMaterial (k : Material) (salt iv plaintext : Bytes) : Option Bytes :=
  if salt.length == 16 && iv.length == 16 && salt == k.repoSalt then
    let signed := v1 ++ salt ++ iv ++ crypt k.cipher iv plaintext
    some (signed ++ digestBytes (hmac k.auth signed))
  else none

private def openMaterial (k : Material) (contents : Bytes) : Option Bytes := do
  let salt ← saltOf? contents
  if salt != k.repoSalt then none else
    let n := contents.length - 32
    let signed := contents.take n
    let tag := contents.drop n
    let expected := digestBytes (hmac k.auth signed)
    if tagDiff expected tag 0 == 0 then
      some (crypt k.cipher ((signed.drop 25).take 16) (signed.drop 41))
    else none


private theorem digest_length (w : Words) : (digestBytes w).length = 32 := by
  simp [digestBytes, wordBytes]

private theorem v1_length : v1.length = 9 := rfl

private theorem take_front (xs ys : Bytes) {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  subst n
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem drop_front (xs ys : Bytes) {n : Nat} (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  subst n
  rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]

private theorem long_enough (bs : Bytes) (h : 73 ≤ bs.length) :
    (bs.drop 72).isEmpty = false := by
  cases e : bs.drop 72 with
  | nil =>
    have bad := congrArg List.length e
    simp only [List.length_drop, List.length_nil] at bad
    omega
  | cons => rfl

private theorem saltOf_frame (s iv c t : Bytes) (hs : s.length = 16)
    (hi : iv.length = 16) (ht : t.length = 32) :
    saltOf? ((v1 ++ s ++ iv ++ c) ++ t) = some s := by
  simp only [List.append_assoc]
  have enough : 73 ≤ (v1 ++ (s ++ (iv ++ (c ++ t)))).length := by
    simp only [List.length_append, v1_length, hs, hi, ht]
    omega
  simp only [saltOf?, take_front v1 _ v1_length, beq_self_eq_true,
    long_enough _ enough, Bool.not_false, Bool.and_self, if_true,
    drop_front v1 _ v1_length, take_front s _ hs]

private theorem open_material_seal (k : Material) (s iv msg : Bytes)
    (hk : s = k.repoSalt) (hs : s.length = 16) (hi : iv.length = 16) :
    openMaterial k ((sealMaterial k s iv msg).getD v1) = some msg := by
  let c := crypt k.cipher iv msg
  let body := v1 ++ s ++ iv ++ c
  let t := digestBytes (hmac k.auth body)
  have saltOK : (s == k.repoSalt) = true := by simp [hk]
  have produced : sealMaterial k s iv msg = some (body ++ t) := by
    simp [sealMaterial, hs, hi, saltOK, body, t, c]
  rw [produced]
  change openMaterial k (body ++ t) = some msg
  have ht : t.length = 32 := digest_length _
  have parsed : saltOf? (body ++ t) = some s := saltOf_frame s iv c t hs hi ht
  have n : (body ++ t).length - 32 = body.length := by simp [ht]
  have fullTag : tagDiff (digestBytes (hmac k.auth body)) t 0 = 0 :=
    (tagDiff_zero _ _ _).mpr ⟨rfl, rfl⟩
  have h25 : (v1 ++ s).length = 25 := by simp [v1_length, hs]
  have h41 : (v1 ++ s ++ iv).length = 41 := by simp [h25, hi, v1_length, hs]
  have readIv : (body.drop 25).take 16 = iv := by
    change (((v1 ++ s ++ iv) ++ c).drop 25).take 16 = iv
    rw [List.append_assoc (v1 ++ s), drop_front _ _ h25, take_front _ _ hi]
  have readCipher : body.drop 41 = c := drop_front _ _ h41
  simp [openMaterial, parsed, hk, ht, n, take_front body t rfl, drop_front body t rfl,
    fullTag, readIv, readCipher, c, crypt_twice]


-- Authentication of an arbitrary input, not just ciphertext made by seal.
private theorem exact_tag (k : Material) (body tag m : Bytes) (ht : tag.length = 32)
    (accepted : openMaterial k (body ++ tag) = some m) :
    tag = digestBytes (hmac k.auth body) := by
  by_cases h : tagDiff (digestBytes (hmac k.auth body)) tag 0 = 0
  · exact ((tagDiff_zero _ _ _).mp h).1.symm
  · cases parsed : saltOf? (body ++ tag) with
    | none => simp [openMaterial, parsed] at accepted
    | some s =>
      by_cases saltMatch : s = k.repoSalt
      · simp [openMaterial, parsed, saltMatch, ht, take_front body tag rfl,
          drop_front body tag rfl, h] at accepted
      · simp [openMaterial, parsed, saltMatch] at accepted

private theorem reject_new_tag (k : Material) (body tag other m : Bytes)
    (ht : tag.length = 32) (ho : other.length = 32) (change : other ≠ tag)
    (accepted : openMaterial k (body ++ tag) = some m) : openMaterial k (body ++ other) = none := by
  cases h : openMaterial k (body ++ other) with
  | none => rfl
  | some m' =>
    exact False.elim (change ((exact_tag k body other m' ho h).trans (exact_tag k body tag m ht accepted).symm))

-- An opaque package, rather than public field projections or a printable
-- record of secret bytes. Clients can cache a Keys value but cannot unpack it.
private structure Suite where
  Key : Type
  init : String → Bytes → Key
  encrypt : Key → Bytes → Bytes → Bytes → Option Bytes
  decrypt : Key → Bytes → Option Bytes

  roundTrip : ∀ (password : String) (s iv m : Bytes), s.length = 16 → iv.length = 16 →
    decrypt (init password s) ((encrypt (init password s) s iv m).getD v1) = some m
  unframed : ∀ (k : Key) (bs : Bytes), saltOf? bs = none → decrypt k bs = none

  noRetag : ∀ (k : Key) (body tag other m : Bytes), tag.length = 32 → other.length = 32 →
    other ≠ tag → decrypt k (body ++ tag) = some m → decrypt k (body ++ other) = none

@[irreducible] private def suite : Suite where
  Key := Material
  init := deriveMaterial
  encrypt := sealMaterial
  decrypt := openMaterial
  roundTrip := fun pw s iv m hs hi => open_material_seal (deriveMaterial pw s) s iv m rfl hs hi
  unframed := fun k bs h => by simp [openMaterial, h]
  noRetag := reject_new_tag

def Keys : Type := suite.Key

/-- Call once for a repository, after obtaining its first untrusted v1 salt
or generating the new repository's 16 random bytes. Reuse for all entries. -/
def derive (password : String) (salt : Bytes) : Keys := suite.init password salt

/-- Checked sealing. The caller obtains 16 fresh random IV bytes on *each*
write, including rewrites, and aborts on entropy or parameter failure. -/
def seal? (k : Keys) (salt iv plaintext : Bytes) : Option Bytes :=
  suite.encrypt k salt iv plaintext

/-- v1 = 89 || "CAPSLOG" || 01 || salt[16] || IV[16] || CTR ciphertext
|| HMAC-SHA-256[32]. The HMAC covers all preceding bytes. No padding.
Requires the key's own 16-byte salt and a fresh 16-byte IV. If the input
contract is violated, return a deliberately incomplete encrypted header,
never a plaintext, valid envelope or silently repaired IV. Prefer seal?
when lengths or salt association have not already been checked. -/
def «seal» (k : Keys) (salt iv plaintext : Bytes) : Bytes :=
  (seal? k salt iv plaintext).getD v1

/-- Authenticate before invoking AES; malformed, mixed-salt, wrong-password
and modified entries return none, not an unauthenticated plaintext prefix. -/
def openLog (k : Keys) (contents : Bytes) : Option Bytes := suite.decrypt k contents

/-- All byte strings, including empty and partial final blocks, round-trip.
The preconditions constrain only the two public field lengths. -/
theorem open_seal (password : String) (salt iv plaintext : Bytes)
    (hs : salt.length = 16) (hi : iv.length = 16) :
    let k := derive password salt
    openLog k (Crypto.seal k salt iv plaintext) = some plaintext :=
  suite.roundTrip password salt iv plaintext hs hi

theorem unframed_rejected (k : Keys) (contents : Bytes) (h : saltOf? contents = none) :
    openLog k contents = none :=
  suite.unframed k contents h

/-- No different 32-byte tag can be accepted for an already authenticated body. -/
theorem changed_tag_rejected (k : Keys) (body tag other plaintext : Bytes)
    (ht : tag.length = 32) (ho : other.length = 32) (h : other ≠ tag)
    (ok : openLog k (body ++ tag) = some plaintext) : openLog k (body ++ other) = none :=
  suite.noRetag k body tag other plaintext ht ho h ok

-- Closed answers test the byte interface (not just an internal state).
def hashKnownAnswers : Bool :=
  digestBytes (hashFrom initial 0 []) ==
    [0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55] &&
  digestBytes (hashFrom initial 0 (bytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) ==
    [0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39, 0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67, 0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1] &&
  -- RFC 4231 cases 1 and 6; include a key longer than the SHA block.
  digestBytes (hmac (hmacPads (List.replicate 20 0x0b)) (bytes "Hi There")) ==
    [0xb0, 0x34, 0x4c, 0x61, 0xd8, 0xdb, 0x38, 0x53, 0x5c, 0xa8, 0xaf, 0xce, 0xaf, 0x0b, 0xf1, 0x2b, 0x88, 0x1d, 0xc2, 0x00, 0xc9, 0x83, 0x3d, 0xa7, 0x26, 0xe9, 0x37, 0x6c, 0x2e, 0x32, 0xcf, 0xf7] &&
  digestBytes (hmac (hmacPads (List.replicate 131 0xaa))
    (bytes "Test Using Larger Than Block-Size Key - Hash Key First")) ==
    [0x60, 0xe4, 0x31, 0x59, 0x1e, 0xe0, 0xb6, 0x7f, 0x0d, 0x8a, 0x26, 0xaa, 0xcb, 0xf5, 0xb7, 0x7f, 0x8e, 0x0b, 0xc6, 0x21, 0x37, 0x28, 0xc5, 0x14, 0x05, 0x46, 0x04, 0x0f, 0x0e, 0xe3, 0x7f, 0x54] &&
  -- RFC 7914 §11, first 32 bytes of the c=1 vector.
  digestBytes (pbkdf (bytes "passwd") (bytes "salt") 0) ==
    [0x55, 0xac, 0x04, 0x6e, 0x56, 0xe3, 0x08, 0x9f, 0xec, 0x16, 0x91, 0xc2, 0x25, 0x44, 0xb6, 0x05, 0xf9, 0x41, 0x85, 0x21, 0x6d, 0xde, 0x04, 0x65, 0xe6, 0x8b, 0x9d, 0x57, 0xc2, 0x0d, 0xac, 0xbc] &&
  -- c=2 exercises the optimized HMAC(digest) and XOR accumulation.
  digestBytes (pbkdf (bytes "password") (bytes "salt") 1) ==
    [0xae, 0x4d, 0x0c, 0x95, 0xaf, 0x6b, 0x46, 0xd3, 0x2d, 0x0a, 0xdf, 0xf9, 0x28, 0xf0, 0x6d, 0xd0, 0x2a, 0x30, 0x3f, 0x8e, 0xf3, 0xc2, 0x51, 0xdf, 0xd6, 0xe2, 0xd8, 0x5a, 0x95, 0x47, 0x4c, 0x43]

-- NIST SP 800-38A F.5.5: all four CTR-AES256 blocks, including a carry
-- in the low counter byte.
def aesKnownAnswer : Bool :=
  let key : Words := ⟨0x603deb10, 0x15ca71be, 0x2b73aef0, 0x857d7781,
                      0x1f352c07, 0x3b6108d7, 0x2d9810a3, 0x0914dff4⟩
  let iv : Bytes := [0xf0, 0xf1, 0xf2, 0xf3, 0xf4, 0xf5, 0xf6, 0xf7, 0xf8, 0xf9, 0xfa, 0xfb, 0xfc, 0xfd, 0xfe, 0xff]
  let p : Bytes := [0x6B, 0xC1, 0xBE, 0xE2, 0x2E, 0x40, 0x9F, 0x96, 0xE9, 0x3D, 0x7E, 0x11, 0x73, 0x93, 0x17, 0x2A, 0xAE, 0x2D, 0x8A, 0x57, 0x1E, 0x03, 0xAC, 0x9C, 0x9E, 0xB7, 0x6F, 0xAC, 0x45, 0xAF, 0x8E, 0x51, 0x30, 0xC8, 0x1C, 0x46, 0xA3, 0x5C, 0xE4, 0x11, 0xE5, 0xFB, 0xC1, 0x19, 0x1A, 0x0A, 0x52, 0xEF, 0xF6, 0x9F, 0x24, 0x45, 0xDF, 0x4F, 0x9B, 0x17, 0xAD, 0x2B, 0x41, 0x7B, 0xE6, 0x6C, 0x37, 0x10]
  let c : Bytes := [0x60, 0x1E, 0xC3, 0x13, 0x77, 0x57, 0x89, 0xA5, 0xB7, 0xA7, 0xF5, 0x04, 0xBB, 0xF3, 0xD2, 0x28, 0xF4, 0x43, 0xE3, 0xCA, 0x4D, 0x62, 0xB5, 0x9A, 0xCA, 0x84, 0xE9, 0x90, 0xCA, 0xCA, 0xF5, 0xC5, 0x2B, 0x09, 0x30, 0xDA, 0xA2, 0x3D, 0xE9, 0x4C, 0xE8, 0x70, 0x17, 0xBA, 0x2D, 0x84, 0x98, 0x8D, 0xDF, 0xC9, 0xC5, 0x8D, 0xB6, 0x7A, 0xAD, 0xA6, 0x13, 0xC2, 0xDD, 0x08, 0x45, 0x79, 0x41, 0xA6]
  crypt (schedule key) iv p == c

end CapsLog.Crypto
