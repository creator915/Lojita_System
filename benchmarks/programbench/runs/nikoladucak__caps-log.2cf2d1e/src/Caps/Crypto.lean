import Caps.Types
import LojitaCtx.Posix.Types
namespace Caps.Crypto
open LojitaCtx.Posix

-- Implements the legacy caps-log storage format. The unsalted MD5 key
-- derivation and reused IV here are for compatibility, not new protocols.

private structure Words where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  deriving Inhabited

private def beWord (x y z w : UInt8) : UInt32 :=
  (x.toUInt32 <<< 24) ||| (y.toUInt32 <<< 16) ||| (z.toUInt32 <<< 8) ||| w.toUInt32

private def leBytes (x : UInt32) : Bytes :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

private def mdRot (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

private def mdShift : Array UInt32 :=
  #[7, 12, 17, 22, 5, 9, 14, 20, 4, 11, 16, 23, 6, 10, 15, 21]

private def mdK : Array UInt32 := #[
    0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee,
    0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
    0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be,
    0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
    0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa,
    0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
    0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed,
    0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
    0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c,
    0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
    0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05,
    0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
    0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039,
    0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
    0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1,
    0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

private def mdWords (p : Array UInt8) (off : Nat) : Array UInt32 := Id.run do
  let mut v := #[]
  for j in [:16] do
    let i := off + 4*j
    v := v.push (beWord (p.getD (i+3) 0) (p.getD (i+2) 0) (p.getD (i+1) 0) (p.getD i 0))
  return v

private def mdCompress (h : Words) (xs : Array UInt32) : Words := Id.run do
  let mut s := h
  for j in [:64] do
    let (f, g) :=
      if j < 16 then ((s.b &&& s.c) ||| ((~~~s.b) &&& s.d), j)
      else if j < 32 then ((s.d &&& s.b) ||| ((~~~s.d) &&& s.c), (5*j+1)%16)
      else if j < 48 then (s.b ^^^ s.c ^^^ s.d, (3*j+5)%16)
      else (s.c ^^^ (s.b ||| (~~~s.d)), (7*j)%16)
    let t := s.a + f + mdK.getD j 0 + xs.getD g 0
    let b' := s.b + mdRot t (mdShift.getD ((j/16)*4+j%4) 0)
    s := ⟨s.d, b', s.b, s.c⟩
  return ⟨h.a + s.a, h.b + s.b, h.c + s.c, h.d + s.d⟩

private def md5 (xs : Bytes) : Bytes := Id.run do
  let n := xs.length
  let bits := n * 8
  let lengthField := (List.range 8).map fun i => (bits >>> (8*i)).toUInt8
  let pad := (119 - n%64)%64
  let p := (xs ++ (0x80 :: List.replicate pad 0) ++ lengthField).toArray
  let mut h := Words.mk 0x67452301 0xefcdab89 0x98badcfe 0x10325476
  for j in [:p.size/64] do
    h := mdCompress h (mdWords p (64*j))
  return leBytes h.a ++ leBytes h.b ++ leBytes h.c ++ leBytes h.d

private def sbox : Array UInt8 := #[
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

private def xtime (x : UInt8) : UInt8 :=
  (x <<< 1) ^^^ (if x < 128 then 0 else 0x1b)

-- Each table describes one input row's contribution after SubBytes
-- and MixColumns. Column selection in roundCol supplies ShiftRows.
private def tab0 : Array UInt32 := sbox.map fun s =>
  let x := xtime s
  beWord x s s (x ^^^ s)

private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
private def tab1 := tab0.map (fun x => rotr x 8)
private def tab2 := tab0.map (fun x => rotr x 16)
private def tab3 := tab0.map (fun x => rotr x 24)

private def byteAt (x n : UInt32) : Nat := (x >>> n).toUInt8.toNat

private def roundCol (a b c d k : UInt32) : UInt32 :=
  k ^^^ tab0.getD (byteAt a 24) 0 ^^^ tab1.getD (byteAt b 16) 0 ^^^
  tab2.getD (byteAt c 8) 0 ^^^ tab3.getD (byteAt d 0) 0

private def lastCol (a b c d k : UInt32) : UInt32 :=
  k ^^^ beWord (sbox.getD (byteAt a 24) 0) (sbox.getD (byteAt b 16) 0)
                (sbox.getD (byteAt c 8) 0) (sbox.getD (byteAt d 0) 0)

private def applyColumns (f : UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32)
    (s k : Words) : Words :=
  ⟨f s.a s.b s.c s.d k.a, f s.b s.c s.d s.a k.b,
   f s.c s.d s.a s.b k.c, f s.d s.a s.b s.c k.d⟩

private def readBlock (xs : Bytes) : Words :=
  match xs with
  | a::b::c::d::e::f::g::h::i::j::k::l::m::n::o::p::_ =>
    ⟨beWord a b c d, beWord e f g h, beWord i j k l, beWord m n o p⟩
  | _ => default

private def beBytes (x : UInt32) : Bytes :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

private def blockBytes (x : Words) : Bytes := beBytes x.a ++ beBytes x.b ++ beBytes x.c ++ beBytes x.d

private def expandKey (key : Bytes) : Array Words := Id.run do
  let mut s := readBlock key
  let mut ks := #[s]
  let mut rc : UInt8 := 1
  for _ in [:10] do
    let w := rotr s.d 24
    let a := s.a ^^^ lastCol w w w w (rc.toUInt32 <<< 24)
    let b := s.b ^^^ a
    let c := s.c ^^^ b
    s := ⟨a, b, c, s.d ^^^ c⟩
    ks := ks.push s
    rc := xtime rc
  return ks

private def keyXor (s k : Words) : Words :=
  ⟨s.a ^^^ k.a, s.b ^^^ k.b, s.c ^^^ k.c, s.d ^^^ k.d⟩

private def encryptBlock (ks : Array Words) (iv : Bytes) : Bytes := Id.run do
  let mut s := keyXor (readBlock iv) (ks.getD 0 default)
  for i in [1:10] do
    s := applyColumns roundCol s (ks.getD i default)
  return blockBytes (applyColumns lastCol s (ks.getD 10 default))

-- Both directions use the forward AES permutation. At a block boundary
-- the previous 16 ciphertext bytes (the IV initially) feed back into AES.
private structure Feedback where
  pending : Bytes
  cipherRev : Bytes

private def masks (ks : Array Words) (s : Feedback) : Bytes × Bytes :=
  match s.pending with
  | [] => (encryptBlock ks s.cipherRev.reverse, [])
  | x::xs => (x::xs, s.cipherRev)

private def step (inv : Bool) (ks : Array Words) (s : Feedback) (x : UInt8) : UInt8 × Feedback :=
  let (mask, prev) := masks ks s
  let y := x ^^^ mask.headD 0
  (y, ⟨mask.tail, (if inv then x else y) :: prev⟩)

private def process (inv : Bool) (ks : Array Words) (s : Feedback) (rev : Bytes) : Bytes → Bytes
  | [] => rev.reverse
  | x::xs =>
    let (y, t) := step inv ks s x
    process inv ks t (y::rev) xs

private def keyIV (pw : String) : Bytes × Bytes :=
  let p := Caps.Types.bs pw
  let k := md5 p
  (k, md5 (k ++ p))

private def cipher (inv : Bool) (pw : String) (xs : Bytes) : Bytes :=
  let (k, iv) := keyIV pw
  process inv (expandKey k) ⟨[], iv.reverse⟩ [] xs

def encrypt (pw : String) (b : Bytes) : Bytes := cipher false pw b
def decrypt (pw : String) (b : Bytes) : Bytes := cipher true pw b

def marker (pw : String) : Bytes := encrypt pw (Caps.Types.bs "encryption-marker:")

-- The reader checks the marker prefix; trailing bytes are accepted.
def valid (pw : String) (b : Bytes) : Bool := (marker pw).isPrefixOf b

-- A list-form specification separates wire behavior from the tail-recursive
-- implementation. The framing and inverse laws do not depend on AES tests.
private def wire (inv : Bool) (ks : Array Words) (s : Feedback) : Bytes → Bytes
  | [] => []
  | x::xs =>
    let (y, t) := step inv ks s x
    y :: wire inv ks t xs

private theorem process_spec (inv : Bool) (ks : Array Words) (s : Feedback) (rev xs : Bytes) :
    process inv ks s rev xs = rev.reverse ++ wire inv ks s xs := by
  induction xs generalizing s rev with
  | nil => simp [process, wire]
  | cons x xs ih =>
    cases h : step inv ks s x with
    | mk y t => simp [process, wire, h, ih, List.reverse_cons, List.append_assoc]

private theorem step_inv (inv : Bool) (ks : Array Words) (s : Feedback) (x : UInt8) :
    step (!inv) ks s (step inv ks s x).1 = (x, (step inv ks s x).2) := by
  cases h : masks ks s with
  | mk mask prev =>
    cases inv <;> simp [step, h, UInt8.xor_assoc]

private theorem wire_inv (inv : Bool) (ks : Array Words) (s : Feedback) (xs : Bytes) :
    wire (!inv) ks s (wire inv ks s xs) = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : step inv ks s x with
    | mk y t =>
      have hs := step_inv inv ks s x
      rw [h] at hs
      simp [wire, h, hs, ih]

private theorem wire_length (inv : Bool) (ks : Array Words) (s : Feedback) (xs : Bytes) :
    (wire inv ks s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : step inv ks s x with
    | mk y t => simp [wire, h, ih]

private theorem cipher_length (inv : Bool) (pw : String) (b : Bytes) :
    (cipher inv pw b).length = b.length := by
  unfold cipher
  cases keyIV pw with
  | mk k iv => simp [process_spec, wire_length]

private theorem cipher_inv (inv : Bool) (pw : String) (b : Bytes) :
    cipher (!inv) pw (cipher inv pw b) = b := by
  unfold cipher
  cases keyIV pw with
  | mk k iv => simp [process_spec, wire_inv]

theorem encrypt_length (pw : String) (b : Bytes) : (encrypt pw b).length = b.length :=
  cipher_length false pw b

theorem decrypt_length (pw : String) (b : Bytes) : (decrypt pw b).length = b.length :=
  cipher_length true pw b

theorem decrypt_encrypt (pw : String) (b : Bytes) : decrypt pw (encrypt pw b) = b :=
  cipher_inv false pw b

theorem encrypt_decrypt (pw : String) (b : Bytes) : encrypt pw (decrypt pw b) = b :=
  cipher_inv true pw b

private theorem wire_prefix (inv : Bool) (ks : Array Words) (s : Feedback) (xs zs : Bytes) :
    List.IsPrefix (wire inv ks s xs) (wire inv ks s (xs ++ zs)) := by
  induction xs generalizing s with
  | nil => exact ⟨_, rfl⟩
  | cons x xs ih =>
    cases h : step inv ks s x with
    | mk y t =>
      obtain ⟨rest, hf⟩ := ih t
      exact ⟨rest, by simp [wire, h, hf]⟩

private theorem cipher_prefix (inv : Bool) (pw : String) {xs ys : Bytes} (h : List.IsPrefix xs ys) :
    List.IsPrefix (cipher inv pw xs) (cipher inv pw ys) := by
  rcases h with ⟨zs, rfl⟩
  unfold cipher
  cases keyIV pw with
  | mk k iv =>
    simpa only [process_spec, List.reverse_nil, List.nil_append] using
      wire_prefix inv (expandKey k) ⟨[], iv.reverse⟩ xs zs

theorem valid_marker_append (pw : String) (extra : Bytes) :
    valid pw (marker pw ++ extra) = true := by
  simp [valid, List.isPrefixOf_iff_prefix]

theorem valid_iff_plaintext_prefix (pw : String) (b : Bytes) :
    valid pw b = true ↔ List.IsPrefix (Caps.Types.bs "encryption-marker:") (decrypt pw b) := by
  rw [valid, List.isPrefixOf_iff_prefix]
  constructor
  · intro h
    have hd := cipher_prefix true pw h
    change List.IsPrefix (decrypt pw (encrypt pw (Caps.Types.bs "encryption-marker:"))) (decrypt pw b) at hd
    simpa only [decrypt_encrypt] using hd
  · intro h
    have he := cipher_prefix false pw h
    change List.IsPrefix (marker pw) (encrypt pw (decrypt pw b)) at he
    simpa only [encrypt_decrypt] using he

end Caps.Crypto
