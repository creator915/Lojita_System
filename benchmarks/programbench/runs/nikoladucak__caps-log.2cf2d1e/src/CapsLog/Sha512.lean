import Std.Tactic
namespace CapsLog.Sha512

private abbrev B := List UInt8

/- FIPS 180-4, SHA-512. Each H holds eight consecutive big-endian words:
   chaining state, half a message block, or eight round constants. -/
private structure H where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64

private def iv : H :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

private def k0 : H :=
  ⟨0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
   0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118⟩
private def k1 : H :=
  ⟨0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
   0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694⟩
private def k2 : H :=
  ⟨0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
   0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5⟩
private def k3 : H :=
  ⟨0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
   0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70⟩
private def k4 : H :=
  ⟨0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
   0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b⟩
private def k5 : H :=
  ⟨0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
   0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8⟩
private def k6 : H :=
  ⟨0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
   0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3⟩
private def k7 : H :=
  ⟨0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
   0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b⟩
private def k8 : H :=
  ⟨0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
   0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b⟩
private def k9 : H :=
  ⟨0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
   0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817⟩

@[inline] private def rot (x n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))
@[inline] private def big0 (x : UInt64) : UInt64 := rot x 28 ^^^ rot x 34 ^^^ rot x 39
@[inline] private def big1 (x : UInt64) : UInt64 := rot x 14 ^^^ rot x 18 ^^^ rot x 41
@[inline] private def sm0 (x : UInt64) : UInt64 := rot x 1 ^^^ rot x 8 ^^^ (x >>> 7)
@[inline] private def sm1 (x : UInt64) : UInt64 := rot x 19 ^^^ rot x 61 ^^^ (x >>> 6)

@[inline] private def step (s : H) (w k : UInt64) : H :=
  let ch := s.g ^^^ (s.e &&& (s.f ^^^ s.g))
  let maj := (s.a &&& s.b) ||| ((s.a ||| s.b) &&& s.c)
  let t1 := s.h + big1 s.e + ch + k + w
  ⟨t1 + big0 s.a + maj, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

private def rounds8 (s w k : H) : H :=
  let s := step s w.a k.a
  let s := step s w.b k.b
  let s := step s w.c k.c
  let s := step s w.d k.d
  let s := step s w.e k.e
  let s := step s w.f k.f
  let s := step s w.g k.g
  step s w.h k.h

/- Rolling schedule: W[t] = s1(W[t-2]) + W[t-7] + s0(W[t-15]) + W[t-16].
   Keep the previous 16 words, generating 8 at once without a boxed array. -/
private def expand8 (u v : H) : H :=
  let w0 := sm1 v.g + v.b + sm0 u.b + u.a
  let w1 := sm1 v.h + v.c + sm0 u.c + u.b
  let w2 := sm1 w0 + v.d + sm0 u.d + u.c
  let w3 := sm1 w1 + v.e + sm0 u.e + u.d
  let w4 := sm1 w2 + v.f + sm0 u.f + u.e
  let w5 := sm1 w3 + v.g + sm0 u.g + u.f
  let w6 := sm1 w4 + v.h + sm0 u.h + u.g
  let w7 := sm1 w5 + w0 + sm0 v.a + u.h
  ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩

@[inline] private def zip (op : UInt64 → UInt64 → UInt64) (x y : H) : H :=
  ⟨op x.a y.a, op x.b y.b, op x.c y.c, op x.d y.d,
   op x.e y.e, op x.f y.f, op x.g y.g, op x.h y.h⟩

private def compress (s u v : H) : H :=
  let t := rounds8 s u k0
  let t := rounds8 t v k1
  let u := expand8 u v
  let t := rounds8 t u k2
  let v := expand8 v u
  let t := rounds8 t v k3
  let u := expand8 u v
  let t := rounds8 t u k4
  let v := expand8 v u
  let t := rounds8 t v k5
  let u := expand8 u v
  let t := rounds8 t u k6
  let v := expand8 v u
  let t := rounds8 t v k7
  let u := expand8 u v
  let t := rounds8 t u k8
  let v := expand8 v u
  let t := rounds8 t v k9
  zip (· + ·) s t

private def be (w : UInt64) : B :=
  [(w >>> 56).toUInt8, (w >>> 48).toUInt8, (w >>> 40).toUInt8, (w >>> 32).toUInt8,
   (w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

private def H.bytes (x : H) : B :=
  be x.a ++ be x.b ++ be x.c ++ be x.d ++ be x.e ++ be x.f ++ be x.g ++ be x.h

/- These readers are used only with a complete (padded) block available. -/
private def readWord : B → UInt64 × B
  | a :: b :: c :: d :: e :: f :: g :: h :: xs =>
    ((a.toUInt64 <<< 56) ||| (b.toUInt64 <<< 48) ||| (c.toUInt64 <<< 40) |||
     (d.toUInt64 <<< 32) ||| (e.toUInt64 <<< 24) ||| (f.toUInt64 <<< 16) |||
     (g.toUInt64 <<< 8) ||| h.toUInt64, xs)
  | _ => (0, [])

private def readHalf (bs : B) : H × B :=
  let (a, bs) := readWord bs
  let (b, bs) := readWord bs
  let (c, bs) := readWord bs
  let (d, bs) := readWord bs
  let (e, bs) := readWord bs
  let (f, bs) := readWord bs
  let (g, bs) := readWord bs
  let (h, bs) := readWord bs
  (⟨a,b,c,d,e,f,g,h⟩, bs)

private def readBlock (s : H) (bs : B) : H × B :=
  let (u, bs) := readHalf bs
  let (v, bs) := readHalf bs
  (compress s u v, bs)

/- prior = length in bytes of complete blocks already compressed. Stream
   complete input blocks; pad only the final remainder (at most 127 bytes). -/
private def finish (s : H) (prior : Nat) (msg : B) : H :=
  let n := msg.length
  let bits := (prior+n)*8
  let pad := (128 : UInt8) :: List.replicate ((239 - n%128)%128) 0 ++
             be ((bits >>> 64).toUInt64) ++ be bits.toUInt64
  let rec loop : Nat → H → B → H
    | 0, st, tail =>
      let (st, rest) := readBlock st (tail ++ pad)
      if n%128 < 112 then st else (readBlock st rest).1
    | m+1, st, input =>
      let (st, rest) := readBlock st input
      loop m st rest
  loop (n/128) s msg

def digest (msg : List UInt8) : List UInt8 := (finish iv 0 msg).bytes

/- HMAC (RFC 2104): cache the password-dependent inner/outer chaining
   states after one complete block, not just the padded password bytes. -/
private structure Pads where
  inner : H
  outer : H

private def bake (key : B) : Pads :=
  let k := if key.length > 128 then digest key else key
  let k := k ++ List.replicate (128 - k.length) 0
  let start := fun (pad : UInt8) => (readBlock iv (k.map (· ^^^ pad))).1
  ⟨start 0x36, start 0x5c⟩

/- A 64-byte digest following the 128-byte keyed prefix: SHA-512 needs
   exactly this one block, including its 128-bit length field = 1536 bits. -/
private def digestBlock (prefixState value : H) : H :=
  compress prefixState value ⟨0x8000000000000000, 0, 0, 0, 0, 0, 0, 1536⟩

private def mac (p : Pads) (msg : B) : H :=
  digestBlock p.outer (finish p.inner 128 msg)

def hmac (key msg : List UInt8) : List UInt8 := (mac (bake key) msg).bytes

private def iterateU (p : Pads) : Nat → H → H → H
  | 0, _, acc => acc
  | n+1, prev, acc =>
    let u := digestBlock p.outer (digestBlock p.inner prev)
    iterateU p n u (zip (· ^^^ ·) acc u)

/-- RFC 8018 PBKDF2-HMAC-SHA-512, specifically dkLen = hLen = 64
    (a single PBKDF2 block). Reject a zero iteration count. -/
def pbkdf2 (password salt : List UInt8) (iterations : Nat) : Option (List UInt8) :=
  match iterations with
  | 0 => none
  | n+1 =>
    let pads := bake password
    let first := mac pads (salt ++ [0, 0, 0, 1])
    some (iterateU pads n first first).bytes

end CapsLog.Sha512
