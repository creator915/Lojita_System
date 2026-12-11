import Ag.Types
namespace Ag.Xz

-- This bound applies to the combined decoded size, including concatenated
-- streams. Never allocate a dictionary from an input-supplied size field.
def maxOutput : Nat := 64 * 1024 * 1024

private def byte (a : ByteArray) (p : Nat) : Nat :=
  (a[p]?.getD 0).toNat

private def le (a : ByteArray) (p n : Nat) : Nat := Id.run do
  let mut v := 0
  for i in [:n] do
    v := v ||| (byte a (p+i) <<< (i*8))
  return v

private structure Props where
  lc : Nat
  literalMask : Nat
  posMask : Nat
  numLiteralContexts : Nat

private def properties (v : Nat) (lzma2 : Bool) : Option Props := do
  let lc := v % 9
  let lp := v / 9 % 5
  let pb := v / 45
  guard (pb < 5 && (!lzma2 || lc + lp ≤ 4))
  return ⟨lc, (1 <<< lp) - 1, (1 <<< pb) - 1, 1 <<< (lc+lp)⟩

-- Independent adaptive binary models, packed into one updatable array.
private def isMatchOff := 0
private def isRepOff := 192
private def g0Off := 204
private def g1Off := 216
private def g2Off := 228
private def shortOff := 240
private def lenOff := 432
private def repLenOff := 946
private def slotOff := 1460
private def specOff := 1716
private def alignOff := 1830
private def litOff := 1846

private def fresh (p : Props) : Array Nat :=
  Array.replicate (litOff + 768 * p.numLiteralContexts) 1024

private structure Coder where
  input : ByteArray
  pos : Nat
  stop : Nat
  width : Nat
  code : Nat
  probs : Array Nat

private def startCoder (a : ByteArray) (p stop : Nat) :
    Option Coder := do
  guard (p+5 ≤ stop && stop ≤ a.size && byte a p == 0)
  let mut code := 0
  for i in [1:5] do code := (code <<< 8) + byte a (p+i)
  guard (code < 0xffffffff)
  return ⟨a, p+5, stop, 0xffffffff, code, #[]⟩

private def normalize (r : Coder) : Option Coder := do
  if r.width ≥ 0x1000000 then return r
  guard (r.pos < r.stop)
  return { r with width := r.width <<< 8,
                  code := (r.code <<< 8) + byte r.input r.pos, pos := r.pos+1 }

private abbrev Bits := StateT Coder Option

private def modelBit (i : Nat) : Bits Nat := fun r => do
  let r ← normalize r
  let p ← r.probs[i]?
  let cut := (r.width >>> 11) * p
  if r.code < cut then
    return (0, { r with width := cut,
                        probs := r.probs.setIfInBounds i (p + ((2048-p) >>> 5)) })
  else
    return (1, { r with width := r.width-cut, code := r.code-cut,
                        probs := r.probs.setIfInBounds i (p - (p >>> 5)) })

private def directBit : Bits Nat := fun r => do
  let r ← normalize r
  let w := r.width >>> 1
  if r.code < w then return (0, { r with width := w })
  guard (r.code-w < w)
  return (1, { r with width := w, code := r.code-w })

private def treeBits (base n : Nat) : Bits Nat := do
  let mut node := 1
  for _ in [:n] do
    let b ← modelBit (base+node)
    node := node*2+b
  return node - (1 <<< n)

private def reverseBits (base n : Nat) : Bits Nat := do
  let mut node := 1
  let mut result := 0
  for k in [:n] do
    let b ← modelBit (base+node)
    node := node*2+b
    result := result ||| (b <<< k)
  return result

private def getLength (base ps : Nat) : Bits Nat := do
  if (← modelBit base) == 0 then
    return 2 + (← treeBits (base+2+8*ps) 3)
  if (← modelBit (base+1)) == 0 then
    return 10 + (← treeBits (base+130+8*ps) 3)
  return 18 + (← treeBits (base+258) 8)

-- Return the zero-based distance; 0xffffffff is the LZMA1 end marker.
private def getDistance (len : Nat) : Bits Nat := do
  let slot ← treeBits (slotOff + 64 * min (len-2) 3) 6
  if slot < 4 then return slot
  let n := (slot >>> 1) - 1
  let hi := (2 + (slot &&& 1)) <<< n
  if slot < 14 then
    return hi + (← reverseBits (specOff+hi-slot-1) n)
  let mut mid := 0
  for _ in [:n-4] do
    mid := mid*2 + (← directBit)
  return hi + (mid <<< 4) + (← reverseBits alignOff 4)

private structure Hist where
  s : Nat := 0
  d0 : Nat := 1
  d1 : Nat := 1
  d2 : Nat := 1
  d3 : Nat := 1

private def literal (base matched : Nat) (withMatch : Bool) : Bits UInt8 := do
  let mut same := withMatch
  let mut node := 1
  for i in [:8] do
    let expected := (matched >>> (7-i)) &&& 1
    let bias := if same then (1+expected)*256 else 0
    let b ← modelBit (base+bias+node)
    node := node*2+b
    same := same && b == expected
  return UInt8.ofNat (node-256)

private inductive Token where
  | lit (b : UInt8)
  | copy (n : Nat)
  | eos

private def token (p : Props) (h : Hist) (pos prev matched : Nat) :
    Bits (Hist × Token) := do
  let ps := pos &&& p.posMask
  if (← modelBit (isMatchOff + 16*h.s + ps)) == 0 then
    let ctx := ((pos &&& p.literalMask) <<< p.lc) + (prev >>> (8-p.lc))
    let b ← literal (litOff + 768*ctx) matched (h.s ≥ 7)
    let s := if h.s < 4 then 0 else if h.s < 10 then h.s-3 else h.s-6
    return ({h with s}, .lit b)
  if (← modelBit (isRepOff+h.s)) == 0 then
    let len ← getLength lenOff ps
    let d ← getDistance len
    if d == 0xffffffff then return (h, .eos)
    return (⟨if h.s < 7 then 7 else 10, d+1, h.d0, h.d1, h.d2⟩, .copy len)
  let mut next := h
  if (← modelBit (g0Off+h.s)) == 0 then
    if (← modelBit (shortOff+16*h.s+ps)) == 0 then
      return ({h with s := if h.s < 7 then 9 else 11}, .copy 1)
  else if (← modelBit (g1Off+h.s)) == 0 then
    next := {h with d0 := h.d1, d1 := h.d0}
  else if (← modelBit (g2Off+h.s)) == 0 then
    next := {h with d0 := h.d2, d1 := h.d0, d2 := h.d1}
  else
    next := {h with d0 := h.d3, d1 := h.d0, d2 := h.d1, d3 := h.d2}
  let len ← getLength repLenOff ps
  return ({next with s := if h.s < 7 then 8 else 11}, .copy len)

private def copyMatch (out : ByteArray) (distance n : Nat) : ByteArray := Id.run do
  let mut buf := out
  for _ in [:n] do
    let b := buf[buf.size-distance]?.getD 0
    buf := buf.push b
  return buf

private structure Segment where
  dictStart : Nat
  window : Nat
  limit : Nat
  known : Bool
  allowEos : Bool

private def finished (r : Coder) : Bool :=
  match normalize r with
  | some q => q.code == 0 && q.pos == q.stop
  | none => false

-- Fuel bounds the number of symbols (each non-marker emits at least a byte).
private def runTokens (seg : Segment) (p : Props) :
    Nat → Hist → Coder → ByteArray → Option (Hist × Array Nat × ByteArray)
  | 0, _, _, _ => none
  | fuel+1, h, r, out => do
    if seg.known && out.size == seg.limit then
      if finished r then return (h, r.probs, out)
      if !seg.allowEos then failure
    let pos := out.size - seg.dictStart
    -- The output itself is the dictionary. Both the property window and
    -- the most recent dictionary reset bound every backward reference.
    if h.s ≥ 7 then guard (h.d0 > 0 && h.d0 ≤ pos && h.d0 ≤ seg.window)
    let prev := if pos == 0 then 0 else byte out (out.size-1)
    let matched := if h.s < 7 then 0 else byte out (out.size-h.d0)
    let ((next,t), rc) ← token p h pos prev matched r
    match t with
    | .eos =>
      guard (seg.allowEos && (!seg.known || out.size == seg.limit) && finished rc)
      return (next, rc.probs, out)
    | .lit b =>
      guard (out.size < seg.limit)
      runTokens seg p fuel next rc (out.push b)
    | .copy n =>
      guard (next.d0 > 0 && next.d0 ≤ pos && next.d0 ≤ seg.window && out.size+n ≤ seg.limit)
      runTokens seg p fuel next rc (copyMatch out next.d0 n)

private def alone (data : ByteArray) : Option ByteArray := do
  guard (data.size ≥ 18)
  let p ← properties (byte data 0) false
  let window := max 4096 (le data 1 4)
  let n := le data 5 8
  let known := n != 0xffffffffffffffff
  let limit := if known then n else maxOutput
  guard (limit ≤ maxOutput)
  let rc ← startCoder data 13 data.size
  let (_, _, out) ← runTokens ⟨0, window, limit, known, true⟩ p (limit+1) {}
    {rc with probs := fresh p} ByteArray.empty
  return out

private structure L2State where
  out : ByteArray
  origin : Nat
  hasDict : Bool := false
  prop : Option Props := none
  hist : Hist := {}
  table : Array Nat := #[]

private def be16 (a : ByteArray) (p : Nat) : Nat :=
  256 * byte a p + byte a (p+1)

private def appendChunk (out a : ByteArray) (p n : Nat) : ByteArray := Id.run do
  let mut acc := out
  for i in [p:p+n] do acc := acc.push (a[i]?.getD 0)
  return acc

private def chunks (a : ByteArray) (stop window limit : Nat) :
    Nat → Nat → L2State → Option (Nat × ByteArray)
  | 0, _, _ => none
  | fuel+1, pos, st => do
    guard (pos < stop)
    let ctl := byte a pos
    if ctl == 0 then return (pos+1, st.out)
    -- Raw controls 1/2 copy bytes. Compressed control classes (in order)
    -- retain state, reset state, reset state/properties, or reset everything.
    let resetDict := ctl == 1 || ctl ≥ 224
    guard (resetDict || st.hasDict)
    let origin := if resetDict then st.out.size else st.origin
    let prop := if resetDict then none else st.prop
    if ctl < 128 then
      guard (ctl ≤ 2 && pos+3 ≤ stop)
      let n := be16 a (pos+1) + 1
      guard (pos+3+n ≤ stop && st.out.size+n ≤ limit)
      let out := appendChunk st.out a (pos+3) n
      chunks a stop window limit fuel (pos+3+n) {st with origin, out, hasDict := true, prop}
    else
      let hasProp := ctl ≥ 192
      let payload := pos+5+(if hasProp then 1 else 0)
      guard (payload ≤ stop)
      let n := ((ctl &&& 31) <<< 16) + be16 a (pos+1) + 1
      let next := payload + be16 a (pos+3) + 1
      let target := st.out.size+n
      guard (next ≤ stop && target ≤ limit)
      let pr ← if hasProp then properties (byte a (pos+5)) true else prop
      let hist := if ctl ≥ 160 then {} else st.hist
      let rc ← startCoder a payload next
      let probs := if ctl ≥ 160 then fresh pr else st.table
      let (h, table, out) ← runTokens ⟨origin, window, target, true, false⟩ pr (n+1) hist
        {rc with probs} st.out
      chunks a stop window limit fuel next ⟨out, origin, true, some pr, h, table⟩

private def lzma2 (a : ByteArray) (pos stop window limit : Nat) (out : ByteArray) :
    Option (Nat × ByteArray) := do
  guard (pos ≤ stop && stop ≤ a.size && out.size ≤ limit && limit ≤ maxOutput)
  chunks a stop window limit (stop-pos+1) pos { out, origin := out.size }

private def zeroes (a : ByteArray) (lo hi : Nat) : Bool := Id.run do
  if hi > a.size || lo > hi then return false
  for i in [lo:hi] do
    if byte a i != 0 then return false
  return true

private def pad4 (n : Nat) : Nat := (4 - n%4)%4

private def crcTable (poly : UInt64) : Array UInt64 := Id.run do
  let mut tab := #[]
  for i in [:256] do
    let mut x := UInt64.ofNat i
    for _ in [:8] do
      x := (x >>> 1) ^^^ (if x &&& 1 == 0 then 0 else poly)
    tab := tab.push x
  return tab

private def tab32 := crcTable 0xedb88320
private def tab64 := crcTable 0xc96c5795d7870f42

private def crc (tab : Array UInt64) (seed : UInt64) (a : ByteArray) (lo hi : Nat) : Nat :=
  Id.run do
    let mut x := seed
    for i in [lo:hi] do
      let k := (x.toUInt8 ^^^ a[i]?.getD 0).toNat
      x := (x >>> 8) ^^^ tab[k]?.getD 0
    return (x ^^^ seed).toNat

private def crc32 := crc tab32 0xffffffff
private def crc64 := crc tab64 0xffffffffffffffff

private def vli (a : ByteArray) (pos stop : Nat) : Option (Nat × Nat) := do
  let mut acc := 0
  for i in [:9] do
    guard (pos+i < stop)
    let b := byte a (pos+i)
    guard (i == 0 || b != 0)
    acc := acc ||| ((b &&& 127) <<< (7*i))
    if b < 128 then return (acc, pos+i+1)
  failure

private def field (a : ByteArray) (pos stop : Nat) (present : Bool) :
    Option (Option Nat × Nat) := do
  if !present then return (none, pos)
  let (n, next) ← vli a pos stop
  return (some n, next)

private structure Block where
  payload : Nat
  packed : Option Nat
  unpacked : Option Nat
  window : Nat
  deltas : List Nat

private def blockHeader (a : ByteArray) (pos : Nat) : Option Block := do
  let h := byte a pos
  let payload := pos + 4*(h+1)
  let last := payload-4
  guard (h != 0 && payload ≤ a.size)
  guard (crc32 a pos last == le a last 4)
  let flags := byte a (pos+1)
  guard (flags &&& 0x3c == 0)
  let count := (flags &&& 3) + 1
  let (packed, j) ← field a (pos+2) last (flags &&& 64 != 0)
  let (unpacked, j) ← field a j last (flags &&& 128 != 0)
  let mut cur := j
  let mut deltas := []
  let mut window := 0
  for i in [:count] do
    let (id, j) ← vli a cur last
    let (sz, j) ← vli a j last
    guard (j+sz ≤ last)
    if i+1 == count then
      guard (id == 0x21 && sz == 1)
      let d := byte a j
      guard (d ≤ 40)
      window := if d == 40 then 0xffffffff else (2 + d%2) <<< (11+d/2)
    else
      guard (id == 3 && sz == 1)
      deltas := (byte a j + 1) :: deltas
    cur := j+sz
  guard (zeroes a cur last)
  return ⟨payload, packed, unpacked, window, deltas⟩

private def undoDelta (out : ByteArray) (base dist : Nat) : ByteArray := Id.run do
  let mut buf := out
  for i in [base+dist:out.size] do
    if h : i < buf.size then
      let v := buf[i] + buf[i-dist]?.getD 0
      buf := buf.set i v h
  return buf

-- SHA-256 stream check (over this block's post-filter output only).
private structure HashWords where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

private def shaInit : HashWords :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
   0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

private def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def ror (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32-n))

private def padByte (buf : ByteArray) (base n total i : Nat) : UInt32 :=
  if i < n then UInt32.ofNat (byte buf (base+i))
  else if i == n then 128
  else if total ≤ i+8 then UInt32.ofNat (((n*8) >>> (8*(total-1-i))) &&& 255)
  else 0

private def sha256 (out : ByteArray) (base : Nat) : Array UInt32 := Id.run do
  let n := out.size-base
  let count := (n+72)/64
  let mut z := shaInit
  for i in [:count] do
    let mut w : Array UInt32 := #[]
    let mut v := z
    for j in [:64] do
      let word := if j < 16 then Id.run do
          let mut word : UInt32 := 0
          for k in [:4] do
            word := (word <<< 8) ||| padByte out base n (count*64) (64*i+4*j+k)
          return word
        else
          let x := w[j-15]?.getD 0
          let y := w[j-2]?.getD 0
          let s := ror x 7 ^^^ ror x 18 ^^^ (x >>> 3)
          let t := ror y 17 ^^^ ror y 19 ^^^ (y >>> 10)
          w[j-16]?.getD 0 + s + w[j-7]?.getD 0 + t
      w := w.push word
      let eMix := ror v.e 6 ^^^ ror v.e 11 ^^^ ror v.e 25
      let choose := v.g ^^^ (v.e &&& (v.f ^^^ v.g))
      let first := v.h + eMix + choose + shaK[j]?.getD 0 + word
      let aMix := ror v.a 2 ^^^ ror v.a 13 ^^^ ror v.a 22
      let maj := (v.a &&& v.b) ^^^ (v.c &&& (v.a ^^^ v.b))
      v := ⟨first+aMix+maj, v.a, v.b, v.c, v.d+first, v.e, v.f, v.g⟩
    z := ⟨z.a+v.a, z.b+v.b, z.c+v.c, z.d+v.d, z.e+v.e, z.f+v.f, z.g+v.g, z.h+v.h⟩
  return #[z.a,z.b,z.c,z.d,z.e,z.f,z.g,z.h]

private def check256 (input : ByteArray) (checkPos : Nat) (out : ByteArray) (base : Nat) :
    Bool := Id.run do
  let words := sha256 out base
  for i in [:32] do
    let w := words[i/4]?.getD 0
    let b := ((w >>> UInt32.ofNat (24-8*(i%4))).toUInt8).toNat
    if b != byte input (checkPos+i) then return false
  return true

private def checkSize : Nat → Option Nat
  | 0 => some 0
  | 1 => some 4
  | 4 => some 8
  | 10 => some 32
  | _ => none

private def checkBlock (kind : Nat) (input : ByteArray) (atPos : Nat)
    (out : ByteArray) (base : Nat) : Bool :=
  match kind with
  | 0 => true
  | 1 => crc32 out base out.size == le input atPos 4
  | 4 => crc64 out base out.size == le input atPos 8
  | 10 => check256 input atPos out base
  | _ => false

private abbrev Records := Array (Nat × Nat)

private def blocks (a : ByteArray) (kind checkLen : Nat) :
    Nat → Nat → ByteArray → Records → Option (Nat × ByteArray × Records)
  | 0, _, _, _ => none
  | fuel+1, pos, out, recs => do
    guard (pos < a.size)
    if byte a pos == 0 then return (pos, out, recs)
    let h ← blockHeader a pos
    let base := out.size
    let stop := match h.packed with | none => a.size | some n => h.payload+n
    let limit := match h.unpacked with | none => maxOutput | some n => base+n
    let (next, decoded) ← lzma2 a h.payload stop h.window limit out
    let packed := next-h.payload
    let unpacked := decoded.size-base
    if let some n := h.packed then guard (packed == n)
    if let some n := h.unpacked then guard (unpacked == n)
    let checkPos := next+pad4 packed
    guard (checkPos+checkLen ≤ a.size && zeroes a next checkPos)
    let plain := h.deltas.foldl (fun buf d => undoDelta buf base d) decoded
    guard (checkBlock kind a checkPos plain base)
    blocks a kind checkLen fuel (checkPos+checkLen) plain
      (recs.push (h.payload-pos+packed+checkLen, unpacked))

private def magic (a : ByteArray) (p : Nat) : Bool :=
  byte a p == 0xfd && byte a (p+1) == 0x37 && byte a (p+2) == 0x7a &&
  byte a (p+3) == 0x58 && byte a (p+4) == 0x5a && byte a (p+5) == 0

private def indexFooter (a : ByteArray) (pos kind : Nat) (records : Records) : Option Nat := do
  let (n,j) ← vli a (pos+1) a.size
  guard (n == records.size)
  let mut cur := j
  for (unpadded, plain) in records do
    let (x, j) ← vli a cur a.size
    let (y, k) ← vli a j a.size
    guard (x == unpadded && y == plain)
    cur := k
  let crcPos := cur+pad4 (cur-pos)
  let footer := crcPos+4
  guard (footer+12 ≤ a.size && zeroes a cur crcPos)
  guard (crc32 a pos crcPos == le a crcPos 4)
  guard (crc32 a (footer+4) (footer+10) == le a footer 4)
  guard (le a (footer+4) 4 == (footer-pos)/4-1)
  guard (byte a (footer+8) == 0 && byte a (footer+9) == kind &&
         byte a (footer+10) == 0x59 && byte a (footer+11) == 0x5a)
  return footer+12

private def skipZeroes (a : ByteArray) (pos : Nat) : Nat := Id.run do
  for i in [pos:a.size] do if byte a i != 0 then return i
  return a.size

private def streams (a : ByteArray) : Nat → Nat → ByteArray → Option ByteArray
  | 0, _, _ => none
  | fuel+1, pos, out => do
    guard (pos+12 ≤ a.size && magic a pos && byte a (pos+6) == 0)
    let kind := byte a (pos+7)
    let c ← checkSize kind
    guard (crc32 a (pos+6) (pos+8) == le a (pos+8) 4)
    let (j, decoded, recs) ← blocks a kind c (a.size-pos) (pos+12) out #[]
    let stop ← indexFooter a j kind recs
    let next := skipZeroes a stop
    guard ((next-stop)%4 == 0)
    if next == a.size then return decoded
    streams a fuel next decoded

-- XZ with LZMA2 and optional Delta prefilters, or a 13-byte LZMA-alone
-- header with LZMA1 payload. BCJ/unknown filters and unknown check IDs
-- are unsupported. Return no partial output on error.
def decompress (data : ByteArray) : Option ByteArray :=
  if magic data 0 then streams data (data.size+1) 0 ByteArray.empty else alone data

end Ag.Xz

