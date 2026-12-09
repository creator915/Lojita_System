import LojitaCtx.Posix.Types

namespace LojitaSys.Closure.Sha256
open LojitaCtx.Posix

/-- Eight-word internal digest state of FIPS 180-4 SHA-256. -/
structure ShaState where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32
  deriving Repr, DecidableEq, Inhabited

/-- FIPS 180-4 §5.3.3 initial SHA-256 hash values. -/
def initState : ShaState where
  h0 := 0x6a09e667
  h1 := 0xbb67ae85
  h2 := 0x3c6ef372
  h3 := 0xa54ff53a
  h4 := 0x510e527f
  h5 := 0x9b05688c
  h6 := 0x1f83d9ab
  h7 := 0x5be0cd19

/-- FIPS 180-4 §4.2.2 64 round constants. -/
def kConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def sig0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

private def sig1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

private def bigSig0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

private def bigSig1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

private def ch32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

private def maj32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

private def wordBE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  (b0.toUInt32 <<< 24) ||| (b1.toUInt32 <<< 16) ||| (b2.toUInt32 <<< 8) ||| b3.toUInt32

private def blockToWords (blk : Bytes) : Array UInt32 :=
  let rec go (rem : Bytes) (n : Nat) (acc : Array UInt32) : Array UInt32 :=
    match n with
    | 0 => acc
    | k + 1 =>
      match rem with
      | b0 :: b1 :: b2 :: b3 :: rest => go rest k (acc.push (wordBE b0 b1 b2 b3))
      | _ => go [] k (acc.push 0)
  go blk 16 (Array.mkEmpty 64)

private def expandScheduleAux : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, w => w
  | rem + 1, t, w =>
    let wt := sig1 (w.getD (t - 2) 0) + w.getD (t - 7) 0 +
              sig0 (w.getD (t - 15) 0) + w.getD (t - 16) 0
    expandScheduleAux rem (t + 1) (w.push wt)

private def expandSchedule (blk : Bytes) : Array UInt32 :=
  expandScheduleAux 48 16 (blockToWords blk)

private def compressRounds : Nat → Nat → Array UInt32 → ShaState → ShaState
  | 0, _, _, st => st
  | rem + 1, i, w, st =>
    let t1 := st.h7 + bigSig1 st.h4 + ch32 st.h4 st.h5 st.h6 +
              kConstants.getD i 0 + w.getD i 0
    let t2 := bigSig0 st.h0 + maj32 st.h0 st.h1 st.h2
    let next : ShaState := {
      h0 := t1 + t2
      h1 := st.h0
      h2 := st.h1
      h3 := st.h2
      h4 := st.h3 + t1
      h5 := st.h4
      h6 := st.h5
      h7 := st.h6
    }
    compressRounds rem (i + 1) w next

private def compressBlock (st : ShaState) (blk : Bytes) : ShaState :=
  let r := compressRounds 64 0 (expandSchedule blk) st
  { h0 := st.h0 + r.h0
    h1 := st.h1 + r.h1
    h2 := st.h2 + r.h2
    h3 := st.h3 + r.h3
    h4 := st.h4 + r.h4
    h5 := st.h5 + r.h5
    h6 := st.h6 + r.h6
    h7 := st.h7 + r.h7 }

private def u64be (n : Nat) : Bytes :=
  let b7 := (n % 256).toUInt8; let n1 := n / 256
  let b6 := (n1 % 256).toUInt8; let n2 := n1 / 256
  let b5 := (n2 % 256).toUInt8; let n3 := n2 / 256
  let b4 := (n3 % 256).toUInt8; let n4 := n3 / 256
  let b3 := (n4 % 256).toUInt8; let n5 := n4 / 256
  let b2 := (n5 % 256).toUInt8; let n6 := n5 / 256
  let b1 := (n6 % 256).toUInt8; let n7 := n6 / 256
  let b0 := (n7 % 256).toUInt8
  [b0, b1, b2, b3, b4, b5, b6, b7]

private def padMessage (msg : Bytes) : Bytes :=
  let len := msg.length
  let rem := (len + 1) % 64
  let zeroCount := if rem ≤ 56 then 56 - rem else 120 - rem
  msg ++ (0x80 :: List.replicate zeroCount (0 : UInt8)) ++ u64be (len * 8)

private def processBlocks (st : ShaState) (bs : Bytes) : ShaState :=
  match bs with
  | [] => st
  | b :: rest =>
    processBlocks (compressBlock st ((b :: rest).take 64)) ((b :: rest).drop 64)
termination_by bs.length
decreasing_by
  simp_wf
  omega

private def wordToBytesBE (w : UInt32) : Bytes :=
  [ (w >>> 24).toUInt8
  , (w >>> 16).toUInt8
  , (w >>> 8).toUInt8
  , w.toUInt8 ]

/-- Serialize a `ShaState` into its 32-byte big-endian SHA-256 digest. -/
def ShaState.toBytes (st : ShaState) : Bytes :=
  wordToBytesBE st.h0 ++ wordToBytesBE st.h1 ++ wordToBytesBE st.h2 ++ wordToBytesBE st.h3 ++
  wordToBytesBE st.h4 ++ wordToBytesBE st.h5 ++ wordToBytesBE st.h6 ++ wordToBytesBE st.h7

private def nibbleHexByte (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (48 + n) else UInt8.ofNat (87 + n)

private def nibbleHexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def bytesToHexBytesGo : Bytes → Bytes → Bytes
  | [], acc => acc.reverse
  | b :: rest, acc =>
    bytesToHexBytesGo rest (nibbleHexByte (b.toNat % 16) :: nibbleHexByte (b.toNat / 16) :: acc)

/-- Encode arbitrary bytes into lowercase ASCII hexadecimal bytes (`2 * bs.length`). -/
def bytesToHexBytes (bs : Bytes) : Bytes :=
  bytesToHexBytesGo bs []

private def bytesToHexCharsGo : Bytes → List Char → List Char
  | [], acc => acc.reverse
  | b :: rest, acc =>
    bytesToHexCharsGo rest (nibbleHexChar (b.toNat % 16) :: nibbleHexChar (b.toNat / 16) :: acc)

/-- Encode arbitrary bytes into a lowercase hexadecimal `String`. -/
def bytesToHex (bs : Bytes) : String :=
  String.ofList (bytesToHexCharsGo bs [])

/-- Pure total FIPS 180-4 SHA-256 digest state over raw `Bytes`. -/
def sha256State (msg : Bytes) : ShaState :=
  processBlocks initState (padMessage msg)

/-- Pure total FIPS 180-4 SHA-256 returning the 32-byte digest. -/
def sha256Bytes (msg : Bytes) : Bytes :=
  (sha256State msg).toBytes

/-- Pure total FIPS 180-4 SHA-256 returning 64 lowercase ASCII hex bytes. -/
def sha256HexBytes (msg : Bytes) : Bytes :=
  bytesToHexBytes (sha256Bytes msg)

/-- Pure total FIPS 180-4 SHA-256 returning a 64-character lowercase hex `String`. -/
def sha256Hex (msg : Bytes) : String :=
  bytesToHex (sha256Bytes msg)

/-- Pure total FIPS 180-4 SHA-256 over a UTF-8 `String`. -/
def sha256Str (s : String) : String :=
  sha256Hex s.toUTF8.data.toList

private theorem bytesToHexBytesGo_length :
    ∀ (bs acc : Bytes), (bytesToHexBytesGo bs acc).length = acc.length + 2 * bs.length
  | [], acc => by simp [bytesToHexBytesGo]
  | b :: rest, acc => by
    simp only [bytesToHexBytesGo, List.length_cons]
    rw [bytesToHexBytesGo_length rest]
    simp only [List.length_cons]
    omega

theorem bytesToHexBytes_length (bs : Bytes) :
    (bytesToHexBytes bs).length = 2 * bs.length := by
  simpa [bytesToHexBytes] using bytesToHexBytesGo_length bs []

theorem sha256Bytes_length (msg : Bytes) :
    (sha256Bytes msg).length = 32 := by
  simp [sha256Bytes, ShaState.toBytes, wordToBytesBE]

theorem sha256HexBytes_length (msg : Bytes) :
    (sha256HexBytes msg).length = 64 := by
  simp [sha256HexBytes, bytesToHexBytes_length, sha256Bytes_length]

/-- Padding invariant: `padMessage` always produces a multiple of 64 bytes (512 bits). -/
theorem padMessage_length_mod_64 (msg : Bytes) :
    (padMessage msg).length % 64 = 0 := by
  unfold padMessage u64be
  simp only [List.length_append, List.length_cons, List.length_replicate, List.length_nil]
  split <;> omega

/-- Expected FIPS 180-4 NIST digest for `""`. -/
def nistEmptyExpected : String :=
  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"

/-- Expected FIPS 180-4 NIST digest for `"abc"`. -/
def nistAbcExpected : String :=
  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

/-- Expected FIPS 180-4 NIST digest for the 2-block 448-bit vector. -/
def nistTwoBlockExpected : String :=
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

/-- Closed-world NIST vector self-check (evaluates in `<1ms` via `KernelOp.evalFast` or ELF). -/
def nistVectorsCheck : Bool :=
  sha256Hex [] == nistEmptyExpected &&
  sha256Hex [97, 98, 99] == nistAbcExpected &&
  sha256Str "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" == nistTwoBlockExpected

theorem bytesToHex_sample :
    bytesToHex [0xe3, 0xb0, 0xc4, 0x42] = "e3b0c442" := rfl

end LojitaSys.Closure.Sha256
