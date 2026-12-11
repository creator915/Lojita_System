import Br.Types
import Br.Entropy
import Br.Words
namespace Br.Decode

open Br.Types

-- The cache is ordered most recent first. It lives across meta-blocks, not
-- across streams. Static dictionary words never displace a cached distance.
structure Distances where
  d0 : Nat := 4
  d1 : Nat := 11
  d2 : Nat := 15
  d3 : Nat := 16
  deriving Inhabited, Repr

def Distances.push (ds : Distances) (d : Nat) : Distances :=
  ⟨d, ds.d0, ds.d1, ds.d2⟩

def shortDistance (ds : Distances) (sym : Nat) : Nat :=
  if sym < 4 then
    match sym with
    | 0 => ds.d0 | 1 => ds.d1 | 2 => ds.d2 | _ => ds.d3
  else
    let base := if sym < 10 then ds.d0 else ds.d1
    let delta := (sym - 4) % 6 / 2 + 1
    if sym % 2 == 0 then base - delta else base + delta

def readDistance (ds : Distances) (p direct sym : Nat) : BM Nat := do
  if sym < 16 then
    let d := shortDistance ds sym
    if d == 0 then return ← badWith .distance
    return d
  if sym < 16 + direct then return sym - 15
  let x := sym - 16 - direct
  let hi := x >>> p
  let bits := 1 + hi / 2
  if bits > 30 then return ← badWith .distance
  let off := ((2 + hi % 2) <<< bits) - 4
  let d := ((off + (← getBits bits)) <<< p) + x % (1 <<< p) + direct + 1
  if d > 2147483644 then return ← badWith .distance
  return d

private def insBase : Array Nat :=
  #[0,1,2,3,4,5,6,8,10,14,18,26,34,50,66,98,130,194,322,578,1090,2114,6210,22594]
private def insExtra : Array Nat :=
  #[0,0,0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,12,14,24]
private def copyBase : Array Nat :=
  #[2,3,4,5,6,7,8,9,10,12,14,18,22,30,38,54,70,102,134,198,326,582,1094,2118]
private def copyExtra : Array Nat :=
  #[0,0,0,0,0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,7,8,9,10,24]
private def insGroup : Array Nat := #[0,0,0,0,8,8,0,16,8,16,16]
private def copyGroup : Array Nat := #[0,8,0,8,0,8,16,0,16,8,16]

def lengths (cmd : Nat) : BM (Nat × Nat) := do
  if cmd >= 704 then return ← badWith .simpleAlphabet
  let i := insGroup[cmd / 64]! + cmd / 8 % 8
  let c := copyGroup[cmd / 64]! + cmd % 8
  let ie ← getBits insExtra[i]!
  let ce ← getBits copyExtra[c]!
  return (insBase[i]! + ie, copyBase[c]! + ce)

def previous (out : Octets) (back : Nat) : UInt8 :=
  if out.size < back then 0 else out[out.size - back]?.getD 0

-- Bit parsers can fail without updating their state. At the stream-machine
-- boundary we retain output produced before the failed operation; the CLI
-- exposes only the already-flushed part of this output.
private abbrev At (α : Type) := α × Bits

private abbrev Fault := DecodeError × Octets

private def readAt (out : Octets) (s : Bits) (p : BM α) : Except Fault (At α) :=
  match p.run s with
  | .ok result => .ok result
  | .error e => .error (e, out)

private def insertLiterals :
    Nat → Br.Entropy.Header → Octets → Bits → Except Fault (At (Octets × Br.Entropy.Header))
  | 0, h, out, s => .ok ((out, h), s)
  | n+1, h, out, s => do
    let ((b,h),s) ← readAt out s (Br.Entropy.nextLiteral h (previous out 1) (previous out 2))
    insertLiterals n h (out.push b) s

-- As each new byte enters the window it immediately becomes available to
-- the same command; taking a single old slice would break overlapping copies.
private def copyBack (dist : Nat) : Nat → Octets → Octets
  | 0, out => out
  | n+1, out => copyBack dist n (out.push out[out.size - dist]!)

-- Distinguish the address spaces *before* checking the emitted length:
-- a transformed word may be shorter or longer than the nominal copy length.
private def checkedCopy (word : Nat → Nat → Option Octets) (dict : Octets)
    (window room clen sym dist : Nat) (ds : Distances) (out : Octets) :
    Except Fault (Distances × Octets) := do
  if dist == 0 then throw (.distance, out)
  let maxBack := min window out.size
  if dist > maxBack + dict.size then
    if clen < 4 || clen > 24 then throw (.dictionary, out)
    let some w := word clen (dist - maxBack - dict.size - 1) | throw (.transform, out)
    if w.size > room then throw (.blockLength, out)
    return (ds, out ++ w)
  if clen > room then throw (.blockLength, out)
  let ds := if sym == 0 then ds else ds.push dist
  if dist ≤ maxBack then return (ds, copyBack dist clen out)
  let available := dist - maxBack
  if clen > available then throw (.compoundDictionary, out)
  let start := dict.size - available
  return (ds, out ++ dict.extract start (start + clen))

/-- The optional-copy API discards diagnostics; decoding uses the same checked
    operation directly to retain the precise failure. -/
def copyBytes (word : Nat → Nat → Option Octets) (dict : Octets)
    (window room clen sym dist : Nat) (ds : Distances) (out : Octets) :
    Option (Distances × Octets) :=
  (checkedCopy word dict window room clen sym dist ds out).toOption

private def commandFields (h : Br.Entropy.Header) : BM (Nat × Nat × Nat × Br.Entropy.Header) := do
  let (cmd, h) ← Br.Entropy.nextCommand h
  let (ilen, clen) ← lengths cmd
  return (cmd, ilen, clen, h)

private def distanceFields (h : Br.Entropy.Header) (ds : Distances) (cmd clen : Nat) :
    BM (Nat × Nat × Br.Entropy.Header) := do
  let (sym, h) ← if cmd < 128 then pure (0,h) else
    Br.Entropy.nextDistance h clen
  let d ← readDistance ds h.npostfix h.ndirect sym
  return (sym, d, h)

private def commands (dict : Octets) (window goal : Nat) :
    Nat → Br.Entropy.Header → Distances → Octets → Bits → Except Fault (At (Distances × Octets))
  | 0, _, _, out, _ => .error (.invalid, out)
  | fuel+1, h, ds, out, s => do
    let startSize := out.size
    let ((cmd, ilen, clen, h),s) ← readAt out s (commandFields h)
    if ilen > goal - startSize then .error (.blockLength, out) else
      let ((out, h),s) ← insertLiterals ilen h out s
      if out.size == goal then return ((ds, out),s)
      let ((sym,d,h),s) ← readAt out s (distanceFields h ds cmd clen)
      let (ds,out) ← checkedCopy Br.Words.lookup dict window (goal - out.size) clen sym d ds out
      if out.size == goal then return ((ds, out),s)
      commands dict window goal fuel h ds out s

-- Borrow a slice by returning its buffer and start. Skipping large metadata
-- blocks takes constant space when there is no outstanding fingerprint.
private def alignedSlice (n : Nat) : BM (Octets × Nat) := fun s =>
  let start := s.pos / 8
  if s.pos % 8 != 0 then .error .invalid
  else if start + n > s.src.size then .error .truncated else
    .ok ((s.src, start), { s with pos := s.pos + n * 8 })

private structure Member where
  ds : Distances := {}
  out : Octets := #[]
  pending : Bool

private def consume (dict check : Octets) (large : Bool) (window : Nat)
    (m : Member) (s : Bits) : Br.Entropy.MetaHeader → Except Fault (At Member)
  | .empty => .ok (m,s)
  | .metadata _ n => do
    if m.pending then
      if n != check.size then throw (.commentMismatch, m.out)
      -- Distinguish an already wrong byte from a matching but truncated tag.
      let i := s.pos / 8
      let k := min n (s.src.size - i)
      if s.src.extract i (i+k) != check.extract 0 k then throw (.commentMismatch, m.out)
    let (_,s) ← readAt m.out s (alignedSlice n)
    return ({ m with pending := false },s)
  | .uncompressed n =>
    -- A short raw block can already have released complete output buffers.
    let i := s.pos / 8
    let chunk := s.src.extract i (i+n)
    if chunk.size < n then .error (.truncated, m.out ++ chunk) else
      .ok ({ m with out := m.out ++ chunk },{ s with pos := s.pos + n * 8 })
  | .compressed _ n => do
    let (h,s) ← readAt m.out s (Br.Entropy.readHeader large)
    -- A zero-length transformed word may consume bits without emitting output.
    let bound := n + (s.src.size * 8 - s.pos) + 1
    let ((ds,out),s) ← commands dict window (m.out.size + n) bound h m.ds m.out s
    return ({ m with ds, out },s)

private def blocks (dict check : Octets) (large : Bool) (window : Nat) :
    Nat → Member → Bits → Except Fault (At (Octets × Bool))
  | 0, m, _ => .error (.invalid, m.out)
  | fuel+1, m, s => do
    let (h,s) ← readAt m.out s Br.Entropy.readMetaHeader
    let (m,s) ← consume dict check large window m s h
    match h with
    | .empty | .metadata true _ => return ((m.out, m.pending),s)
    | .compressed true _ =>
      let (_,s) ← readAt m.out s padByte
      return ((m.out, m.pending),s)
    | _ => blocks dict check large window fuel m s

-- Before SUCCESS, the decoder releases wrapped windows to its caller. The
-- CLI flushes a 512 KiB buffer when it needs more output space, not merely
-- when the last slot has been filled. On error no final flush takes place.
private def released (ring : Nat) (out : Octets) : Octets :=
  let k := 524288
  let fromRing := out.size / ring * ring
  out.extract 0 ((fromRing - 1) / k * k)

private def stream (dict check : Octets) (s : Bits) : Except Fault (At (Octets × Bool)) := do
  let ((w,large),s) ← readAt #[] s (Br.Entropy.readWindow true)
  let ring := 1 <<< w
  match blocks dict check large (ring - 16) (s.src.size * 8 - s.pos + 1)
      { pending := !check.isEmpty } s with
  | .ok r => return r
  | .error (e,out) => .error (e, released ring out)

private def joinOutput (a b : Octets) : Octets := if a.isEmpty then b else a ++ b

private def failure (out : Octets) (extras : Nat) (e : DecodeError) : Decoded :=
  { data := out, ok := false, reason := e.reason, extras }

private def members (opt : Opt) (dict : Octets) : Nat → Bits → Octets → Nat → Decoded
  | 0, _, out, extras => failure out extras .invalid
  | fuel+1, s, out, extras =>
    match stream dict opt.comment s with
    | .error (e,part) => failure (joinOutput out part) extras e
    | .ok ((chunk, missing), t) =>
      let joined := joinOutput out chunk
      if t.pos == s.src.size * 8 then
        { data := joined, warn := missing, extras,
          reason := if missing then DecodeError.commentMismatch.reason else "" }
      else if !opt.concat then failure joined extras .extra
      else if t.pos ≤ s.pos then failure joined extras .invalid
      else members opt dict fuel t joined (extras + 1)

def decode (opt : Opt) (dictionary src : Octets) : Decoded :=
  members opt dictionary (src.size + 1) {src} #[] 0

end Br.Decode

