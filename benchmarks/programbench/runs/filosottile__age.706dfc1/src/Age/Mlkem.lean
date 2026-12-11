import Age.Types
import Age.Keccak
namespace Age.Mlkem

open Age.Types

-- FIPS 203, fixed parameter set ML-KEM-768. No randomness is generated here.
-- The caller supplies d || z for key generation and a fresh m for encapsulation.

def q : UInt32 := 3329

-- For 0 <= x < 2q, the top bit of x-q is the unsigned borrow.
private def reduceOnce (x : UInt32) : UInt32 :=
  let t := x - q
  t + (q &&& ((0 : UInt32) - (t >>> 31)))

-- 1290167 = floor(2^32/q). For any UInt32, this estimates floor(x/q)
-- from below with error at most one; the wide product does not overflow.
private def approxQuot (x : UInt32) : UInt32 :=
  ((x.toUInt64 * 1290167) >>> 32).toUInt32

def plusQ (a b : UInt32) : UInt32 := reduceOnce (a + b)
def minusQ (a b : UInt32) : UInt32 := reduceOnce (a + q - b)
def timesQ (a b : UInt32) : UInt32 :=
  let x := a * b
  reduceOnce (x - approxQuot x * q)

-- d is 1, 4, or 10. Integer nearest rounding; a half rounds up.
def compress (d : Nat) (a : UInt32) : UInt32 :=
  let x := (a <<< d.toUInt32) + (1664 : UInt32)
  let k := approxQuot x
  let r := x - k * q
  (k + (1 : UInt32) - ((r - q) >>> 31)) &&& (((1 : UInt32) <<< d.toUInt32) - 1)

def decompress (d : Nat) (a : UInt32) : UInt32 :=
  (q * a + ((1 : UInt32) <<< (d - 1).toUInt32)) >>> d.toUInt32

-- The two representations have the same storage but different types.
inductive Form | coeff | ntt
structure Poly (f : Form) where
  c : Vector UInt32 256
  deriving Inhabited, BEq

abbrev Triple (f : Form) := Vector (Poly f) 3
abbrev Matrix := Vector (Triple .ntt) 3

def addPoly (a b : Poly f) : Poly f :=
  ⟨Vector.ofFn fun i => plusQ (a.c.get i) (b.c.get i)⟩

def subPoly (a b : Poly f) : Poly f :=
  ⟨Vector.ofFn fun i => minusQ (a.c.get i) (b.c.get i)⟩

-- Public NTT constants derived from the primitive root, not copied tables.
def bitRev7 (i : Nat) : Nat :=
  (List.range 7).foldl (fun r j => 2*r + ((i >>> j) &&& 1)) 0

def zetas : Vector UInt32 128 := Vector.ofFn fun i =>
  ((17 ^ bitRev7 i.val) % 3329 : Nat).toUInt32

def gammas : Vector UInt32 128 := Vector.ofFn fun i =>
  let z := zetas.get i
  timesQ 17 (timesQ z z)

def ntt (p : Poly .coeff) : Poly .ntt := Id.run do
  let mut v := p.c
  let mut k := 1
  for stage in [:7] do
    let half := 128 >>> stage
    for block in [:128 / half] do
      let z := zetas[k]!
      k := k + 1
      for j in [2*half*block : 2*half*block+half] do
        let lo := v[j]!
        let t := timesQ z v[j+half]!
        v := v.set! j (plusQ lo t)
        v := v.set! (j+half) (minusQ lo t)
  return ⟨v⟩

def invNTT (p : Poly .ntt) : Poly .coeff := Id.run do
  let mut v := p.c
  let mut k := 127
  for stage in [:7] do
    let half := 2 <<< stage
    for block in [:128 / half] do
      let z := zetas[k]!
      k := k - 1
      for j in [2*half*block : 2*half*block+half] do
        let lo := v[j]!
        let hi := v[j+half]!
        v := v.set! j (plusQ lo hi)
        v := v.set! (j+half) (timesQ z (minusQ hi lo))
  return ⟨v.map (timesQ 3303)⟩

-- Each NTT pair is a polynomial modulo X² - gamma.
def mulNTT (a b : Poly .ntt) : Poly .ntt := Id.run do
  let mut v := Vector.replicate 256 (0 : UInt32)
  for i in [:128] do
    let j := 2*i
    let x := a.c[j]!
    let y := a.c[j+1]!
    let u := b.c[j]!
    let w := b.c[j+1]!
    v := v.set! j (plusQ (timesQ x u) (timesQ gammas[i]! (timesQ y w)))
    v := v.set! (j+1) (plusQ (timesQ x w) (timesQ y u))
  return ⟨v⟩

def dot (a b : Fin 3 → Poly .ntt) : Poly .ntt :=
  addPoly (addPoly (mulNTT (a 0) (b 0)) (mulNTT (a 1) (b 1))) (mulNTT (a 2) (b 2))

-- Little-endian bit reservoir. Since 256*w is divisible by eight, packing
-- a polynomial never leaves a trailing partial byte.
def pack (w : Nat) (v : Vector UInt32 256) : Data := Id.run do
  let mut out := Array.mkEmpty (32*w)
  let mut acc : UInt32 := 0
  let mut bits := 0
  for x in v.toArray do
    acc := acc ||| (x <<< bits.toUInt32)
    bits := bits + w
    for _ in [:bits/8] do
      out := out.push acc.toUInt8
      acc := acc >>> 8
    bits := bits % 8
  return out.toList

-- Reads exactly 32*w bytes. Callers check input sizes first. In particular,
-- keep 12-bit fields *unreduced* so a non-canonical public key is rejected.
def unpack (w : Nat) (input : Array UInt8) (off : Nat) : Vector UInt32 256 := Id.run do
  let mut v := Vector.replicate 256 (0 : UInt32)
  let mut pos := off
  let mut acc : UInt32 := 0
  let mut bits := 0
  let mask : UInt32 := ((1 : UInt32) <<< w.toUInt32) - 1
  for i in [:256] do
    for _ in [:(w-bits+7)/8] do
      acc := acc ||| (input[pos]!.toUInt32 <<< bits.toUInt32)
      pos := pos+1
      bits := bits+8
    v := v.set! i (acc &&& mask)
    acc := acc >>> w.toUInt32
    bits := bits-w
  return v

def packCompressed (d : Nat) (a : Poly .coeff) : Data := pack d (a.c.map (compress d))

def unpackCompressed (d : Nat) (input : Array UInt8) (off : Nat) : Poly .coeff :=
  ⟨(unpack d input off).map (decompress d)⟩

-- ML-KEM-768 uses eta=2 for both CBD distributions. The low two
-- bits of each nibble count positively; the next two count negatively.
def cbd2 (raw : Array UInt8) : Poly .coeff := ⟨Vector.ofFn fun i =>
  let t := raw[i.val/2]!.toUInt32 >>> (4 * (i.val%2)).toUInt32
  let a : UInt32 := (t &&& (1 : UInt32)) + ((t >>> 1) &&& (1 : UInt32))
  let b : UInt32 := ((t >>> 2) &&& (1 : UInt32)) + ((t >>> 3) &&& (1 : UInt32))
  minusQ a b⟩

def noise (seed : Data) (nonce : Nat) : Poly .coeff :=
  cbd2 (Keccak.shake256 (seed ++ [nonce.toUInt8]) 128).toArray

private def collectUniform : Data → Array UInt32 → Option (Poly .ntt)
  | a :: b :: c :: rest, v =>
    let lo : UInt32 := a.toUInt32 ||| ((b.toUInt32 &&& (15 : UInt32)) <<< 8)
    let hi : UInt32 := (b.toUInt32 >>> 4) ||| (c.toUInt32 <<< 4)
    let v := if lo < q then v.push lo else v
    let v := if v.size < 256 && hi < q then v.push hi else v
    if h : v.size = 256 then some ⟨⟨v, h⟩⟩ else collectUniform rest v
  | _, _ => none

def parseUniform (stream : Data) : Option (Poly .ntt) := collectUniform stream #[]

-- Appendix B's 280-triple bound permits structural termination. Propagate
-- exhaustion as failure: never fill missing coefficients with defaults.
def sampleNTT (rho : Data) (row col : Fin 3) : Option (Poly .ntt) :=
  parseUniform (Keccak.shake128 (rho ++ [col.val.toUInt8, row.val.toUInt8]) (3*280))

def matrix (rho : Data) : Option Matrix :=
  Vector.ofFnM fun i => Vector.ofFnM fun j => sampleNTT rho i j

-- Component encryption and decryption stay internal to the KEM.
private structure PublicParts where
  aHat : Matrix
  tHat : Triple .ntt
  encoded : Data

private def encodeTriple (v : Triple f) (g : Poly f → Data) : Data :=
  g (v.get 0) ++ g (v.get 1) ++ g (v.get 2)

private def noiseHat (seed : Data) : Triple .ntt :=
  Vector.ofFn fun i => ntt (noise seed i.val)

-- Algorithms 13 and 16. Regenerate sHat from d, rather than passing a
-- serialized decapsulation key through an untrusted decoding boundary.
private def expandSeed (seed64 : Data) : Option (PublicParts × Triple .ntt) := do
  guard (seed64.length == 64)
  let expanded := Keccak.hash512 (seed64.take 32 ++ [3])
  let rho := expanded.take 32
  let sigma := expanded.drop 32
  let a ← matrix rho
  let s := noiseHat sigma
  let t : Triple .ntt := Vector.ofFn fun i =>
    addPoly (dot (a.get i).get s.get) (ntt (noise sigma (3+i.val)))
  let encoded := encodeTriple t (fun p => pack 12 p.c) ++ rho
  return (⟨a, t, encoded⟩, s)

private def readPublic (ek : Data) : Option PublicParts := do
  guard (ek.length == 1184)
  let raw := ek.toArray
  let t : Triple .ntt := Vector.ofFn fun i => ⟨unpack 12 raw (384*i.val)⟩
  guard (t.toArray.all fun p => p.c.toArray.all fun x => x < q)
  let a ← matrix (ek.drop 1152)
  return ⟨a, t, ek⟩

-- Algorithm 14. y, e1, e2 use distinct nonces 0..2, 3..5, and 6.
private def encryptPKE (ek : PublicParts) (m r : Data) : Data :=
  let y := noiseHat r
  let u : Triple .coeff := Vector.ofFn fun i =>
    let mix := dot (fun j => (ek.aHat.get j).get i) y.get
    addPoly (invNTT mix) (noise r (3+i.val))
  let mu := unpackCompressed 1 m.toArray 0
  let v := addPoly (addPoly (invNTT (dot ek.tHat.get y.get)) (noise r 6)) mu
  encodeTriple u (packCompressed 10) ++ packCompressed 4 v

-- Algorithm 15. The public ciphertext length is checked before decoding.
private def decryptPKE (s : Triple .ntt) (ct : Data) : Data :=
  let raw := ct.toArray
  let u : Triple .ntt := Vector.ofFn fun i => ntt (unpackCompressed 10 raw (320*i.val))
  let v := unpackCompressed 4 raw 960
  packCompressed 1 (subPoly v (invNTT (dot s.get u.get)))

private def secretAndCoins (m ek : Data) : Data × Data :=
  let g := Keccak.hash512 (m ++ Keccak.hash256 ek)
  (g.take 32, g.drop 32)

-- Visit the entire ciphertext pair, with no early exit on byte mismatch.
private def differences : Data → Data → UInt8 → UInt8
  | x :: xs, y :: ys, acc => differences xs ys (acc ||| (x ^^^ y))
  | [], [], acc => acc
  | _, _, _ => 255

private def mismatchMask (delta : UInt8) : UInt8 :=
  let d := delta.toUInt32
  let nz := (d ||| ((0 : UInt32) - d)) >>> 31
  ((0 : UInt32) - nz).toUInt8

private def chooseSecret (ct comparison good rejected : Data) : Data :=
  let mask := mismatchMask (differences ct comparison 0)
  List.zipWith (fun x y => x ^^^ ((x ^^^ y) &&& mask)) good rejected

/-- Serialize the ML-KEM-768 encapsulation key derived from d || z.
Wrong seed size or SampleNTT exhaustion produces no key (the empty list). -/
def publicKey (seed64 : Data) : Data :=
  match expandSeed seed64 with
  | some (ek, _) => ek.encoded
  | none => []

/-- Deterministic core of encapsulation. Supply 32 fresh random bytes.
Reject non-canonical or wrong-size keys; return (shared secret, ciphertext). -/
def encaps (ek randomness32 : Data) : Option (Data × Data) := do
  guard (randomness32.length == 32)
  let pub ← readPublic ek
  let (secret, coins) := secretAndCoins randomness32 ek
  return (secret, encryptPKE pub randomness32 coins)

/-- Return a 32-byte secret for a 1088-byte ciphertext and 64-byte seed. A re-encryption mismatch selects J(z || ct), never an error.
Out-of-domain input lengths or SampleNTT exhaustion return no key ([]). -/
def decaps (seed64 ct : Data) : Data :=
  if ct.length != 1088 then [] else
  match expandSeed seed64 with
  | none => []
  | some (ek, s) =>
    let m := decryptPKE s ct
    let (good, coins) := secretAndCoins m ek.encoded
    let rejected := Keccak.shake256 (seed64.drop 32 ++ ct) 32
    chooseSecret ct (encryptPKE ek m coins) good rejected

-- A seed's second half is used only for implicit rejection.
theorem publicKey_independent_of_z (d z z' : Data) (hd : d.length = 32)
    (hz : z.length = 32) (hz' : z'.length = 32) :
    publicKey (d ++ z) = publicKey (d ++ z') := by
  have ht (s : Data) : (d ++ s).take 32 = d := by rw [← hd]; simp
  simp only [publicKey, expandSeed, List.length_append, hd, hz, hz', ht]

theorem decaps_wrong_size (seed64 ct : Data) (h : ct.length ≠ 1088) :
    decaps seed64 ct = [] := by simp [decaps, h]

-- Correctness of the unsigned field reductions used by every butterfly.
private theorem approx_eq (x : UInt32) :
    (approxQuot x).toNat = x.toNat * 1290167 / 4294967296 := by
  have hx := x.toNat_lt
  have h1 : x.toNat * 1290167 < 18446744073709551616 := by omega
  have h2 : x.toNat * 1290167 / 4294967296 < 4294967296 := by omega
  simp [approxQuot, Nat.shiftRight_eq_div_pow, UInt64.toNat_mul, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

private theorem approx_bounds (x : UInt32) :
    3329*(approxQuot x).toNat ≤ x.toNat ∧ x.toNat < 3329*((approxQuot x).toNat+2) := by
  rw [approx_eq]
  have hx := x.toNat_lt
  omega

private theorem reduceOnce_eq (x : UInt32) (hx : x.toNat < 6658) :
    (reduceOnce x).toNat = x.toNat % 3329 := by
  by_cases h : x.toNat < 3329
  · have hb : (x-q) >>> 31 = 1 := by
      apply UInt32.toNat_inj.mp
      simp [q, UInt32.toNat_sub, Nat.shiftRight_eq_div_pow]
      omega
    simp only [reduceOnce, hb]
    change (x - q + 3329).toNat = _
    simp [q, UInt32.toNat_add, UInt32.toNat_sub]
    omega
  · have hb : (x-q) >>> 31 = 0 := by
      apply UInt32.toNat_inj.mp
      simp [q, UInt32.toNat_sub, Nat.shiftRight_eq_div_pow]
      omega
    simp only [reduceOnce, hb]
    change (x - q + 0).toNat = _
    simp [q, UInt32.toNat_sub]
    omega

theorem plusQ_mod (a b : UInt32) (ha : a.toNat < 3329) (hb : b.toNat < 3329) :
    (plusQ a b).toNat = (a.toNat + b.toNat) % 3329 := by
  have h : (a + b).toNat = a.toNat + b.toNat := by
    simp [UInt32.toNat_add, Nat.mod_eq_of_lt (show a.toNat + b.toNat < 4294967296 by omega)]
  exact (reduceOnce_eq _ (by omega)).trans (congrArg (· % 3329) h)

theorem minusQ_mod (a b : UInt32) (ha : a.toNat < 3329) (hb : b.toNat < 3329) :
    (minusQ a b).toNat = (a.toNat + 3329 - b.toNat) % 3329 := by
  have h : (a + q - b).toNat = a.toNat + 3329 - b.toNat := by
    simp [q, UInt32.toNat_add, UInt32.toNat_sub]
    omega
  exact (reduceOnce_eq _ (by omega)).trans (congrArg (· % 3329) h)

private theorem residual_eq (x : UInt32) :
    (x - approxQuot x*q).toNat = x.toNat - (approxQuot x).toNat*3329 := by
  have h := approx_bounds x
  have hx := x.toNat_lt
  have hk : (approxQuot x).toNat * 3329 < 4294967296 := by omega
  simp [q, UInt32.toNat_mul, UInt32.toNat_sub, Nat.mod_eq_of_lt hk]
  omega

theorem timesQ_mod (a b : UInt32) (ha : a.toNat < 3329) (hb : b.toNat < 3329) :
    (timesQ a b).toNat = a.toNat * b.toNat % 3329 := by
  let x := a*b
  change (reduceOnce (x - approxQuot x*q)).toNat = _
  have bounds := approx_bounds x
  have hr := residual_eq x
  have hp : a.toNat*b.toNat < 4294967296 := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)) (by decide : 3329*3329 < 4294967296)
  have hx : x.toNat = a.toNat*b.toNat := by simp [x, UInt32.toNat_mul, Nat.mod_eq_of_lt hp]
  rw [reduceOnce_eq _ (by omega), hr, ← hx]
  omega

-- The word mask implements the mathematical implicit-rejection choice.
private theorem diff_iff (xs ys : Data) (acc : UInt8) :
    differences xs ys acc = 0 ↔ xs = ys ∧ acc = 0 := by
  induction xs generalizing ys acc with
  | nil => cases ys <;> simp [differences]
  | cons x xs ih =>
    cases ys with
    | nil => simp [differences]
    | cons y ys =>
      simp [differences, ih, and_left_comm, and_assoc, and_comm]

private theorem mismatchMask_spec (d : UInt8) :
    mismatchMask d = (if d = 0 then 0 else 255) := by
  have h : ∀ i : Fin 256, mismatchMask i.val.toUInt8 =
      (if i.val.toUInt8 = 0 then 0 else 255) := by decide
  simpa using h d.toFin

private theorem andFull (x : UInt8) : x &&& 255 = x := by
  change x &&& (~~~ (0 : UInt8)) = x
  simp

private theorem zipSelect (good rejected : Data) (same : Bool) (h : good.length = rejected.length) :
    List.zipWith (fun x y => x ^^^ ((x ^^^ y) &&& (if same then 0 else 255))) good rejected =
      (if same then good else rejected) := by
  induction good generalizing rejected with
  | nil => cases rejected <;> simp_all
  | cons x xs ih =>
    cases rejected with
    | nil => simp at h
    | cons y ys =>
      have h' : xs.length = ys.length := by simpa using h
      specialize ih ys h'
      cases same <;> simp_all [andFull, ← UInt8.xor_assoc]

private theorem chooseSecret_spec (ct comparison good rejected : Data)
    (h : good.length = rejected.length) :
    chooseSecret ct comparison good rejected = (if ct = comparison then good else rejected) := by
  by_cases eq : ct = comparison
  · simpa [chooseSecret, mismatchMask_spec, diff_iff, eq] using zipSelect good rejected true h
  · simpa [chooseSecret, mismatchMask_spec, diff_iff, eq] using zipSelect good rejected false h

end Age.Mlkem
