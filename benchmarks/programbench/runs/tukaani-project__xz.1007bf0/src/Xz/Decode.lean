import Xz.Types
namespace Xz.Decode

open Xz.Types

-- Wire semantics: Igor Pavlov's LZMA specification (2015-06-14) and
-- the LZMA2 chunk format. Range decoding and chunk parsing are entirely local.

-- The decoder owns one probability array. Each region below is a family of
-- independent binary predictors. Tree node 1 is the root; node 0 is unused.
private abbrev repAt : Nat := 12 * 16
private abbrev g0At : Nat := repAt + 12
private abbrev g1At : Nat := g0At + 12
private abbrev g2At : Nat := g1At + 12
private abbrev shortAt : Nat := g2At + 12
private abbrev lenAt : Nat := shortAt + 12 * 16
private abbrev lenCount : Nat := 2 + 16 * 8 * 2 + 256
private abbrev repLenAt : Nat := lenAt + lenCount
private abbrev slotAt : Nat := repLenAt + lenCount
private abbrev footerAt : Nat := slotAt + 4 * 64
private abbrev alignAt : Nat := footerAt + 128
private abbrev litAt : Nat := alignAt + 16

private structure Layout where
  lc : Nat
  lpMask : Nat
  posMask : Nat
  modelSize : Nat

private def layout (lc lp pb : Nat) : Except String Layout := do
  if lc > 8 || lp > 4 || pb > 4 then throw "invalid LZMA properties"
  return ⟨lc, (1 <<< lp) - 1, (1 <<< pb) - 1, litAt + (768 <<< (lc + lp))⟩

private def fresh (p : Layout) : Array UInt32 := Array.replicate p.modelSize 1024

-- Interval [0,width), current point code, and the part of this payload
-- physically available to read. Positions are absolute offsets into input.
private structure RC where
  input : Data
  stop : Nat
  within : stop ≤ input.size
  pos : Nat
  width : UInt32
  code : UInt32
  probs : Array UInt32

private abbrev ReadM := EStateM String RC

private def startRC (input : Data) (first declaredEnd : Nat) : Except String RC := do
  let stop := min declaredEnd input.size
  have hw : stop ≤ input.size := Nat.min_le_right _ _
  if h : first < stop then
    if input[first]'(by omega) != 0 then throw "invalid LZMA range prefix"
  if h : first + 5 ≤ stop then
    let a := (input[first+1]'(by omega)).toNat
    let b := (input[first+2]'(by omega)).toNat
    let c := (input[first+3]'(by omega)).toNat
    let d := (input[first+4]'(by omega)).toNat
    let code := (((a * 256 + b) * 256 + c) * 256 + d)
    if code == 0xffffffff then throw "invalid LZMA initial interval"
    return ⟨input, stop, hw, first + 5, 0xffffffff, code.toUInt32, #[]⟩
  if stop < input.size then throw "invalid LZMA range length"
  if stop < declaredEnd then throw "truncated LZMA compressed data"
  throw "truncated LZMA range prefix"

-- Normalize *before* a decision. If the last bit of a symbol narrowed
-- width below the threshold, that symbol is already known. The missing
-- normalization byte belongs to the next decision (or the ending check).
@[inline] private def normalize : ReadM Unit := fun s =>
  if s.width ≥ 0x1000000 then .ok () s
  else if hp : s.pos < s.stop then
    let b := (s.input[s.pos]'(Nat.lt_of_lt_of_le hp s.within)).toUInt32
    .ok () { s with pos := s.pos + 1, width := s.width <<< 8, code := (s.code <<< 8) + b }
  else .error "truncated LZMA range data" s

@[inline] private def readBit (i : Nat) : ReadM Nat := do
  normalize
  fun s =>
    if h : i < s.probs.size then
      let p := s.probs[i]
      let split := (s.width >>> 11) * p
      if s.code < split then
        let ps := s.probs.set i (p + ((2048 - p) >>> 5)) h
        .ok 0 { s with probs := ps, width := split }
      else
        let ps := s.probs.set i (p - (p >>> 5)) h
        .ok 1 { s with probs := ps, width := s.width - split, code := s.code - split }
    else .error "invalid LZMA model index" s

@[inline] private def directBit : ReadM Nat := do
  normalize
  fun s =>
    let half := s.width >>> 1
    if s.code < half then .ok 0 { s with width := half }
    else
      let code := s.code - half
      if code < half then .ok 1 { s with width := half, code }
      else .error "invalid LZMA direct bit" s

-- The hot literal path carries unboxed range registers through the tree.
-- Return an EStateM result only once per symbol, not once per decision.
private def descend (input : Data) (stop : Nat) (hw : stop ≤ input.size) (base : UInt32) :
    Nat → UInt32 → Nat → UInt32 → UInt32 → Array UInt32 → EStateM.Result String RC Nat
  | 0, node, pos, width, code, ps =>
    .ok node.toNat ⟨input,stop,hw,pos,width,code,ps⟩
  | n+1, node, pos, width, code, ps =>
    let more := width < 0x1000000
    if more && pos >= stop then
      .error "truncated LZMA range data" ⟨input,stop,hw,pos,width,code,ps⟩
    else
      let code := if more then (code <<< 8) ||| (byteOrZero input pos).toUInt32 else code
      let width := if more then width <<< 8 else width
      let pos := if more then pos+1 else pos
      let i := (base + node).toNat
      if h : i < ps.size then
        let p := ps[i]
        let mid := (width >>> 11) * p
        if code < mid then
          descend input stop hw base n (2*node) pos mid code (ps.set i (p + ((2048-p) >>> 5)) h)
        else
          descend input stop hw base n (2*node+1) pos (width-mid) (code-mid) (ps.set i (p - (p >>> 5)) h)
      else .error "invalid LZMA model index" ⟨input,stop,hw,pos,width,code,ps⟩

@[inline] private def downTree (base n node : Nat) : ReadM Nat := fun s =>
  descend s.input s.stop s.within base.toUInt32 n node.toUInt32 s.pos s.width s.code s.probs

@[inline] private def tree (base bits : Nat) : ReadM Nat := do
  return (← downTree base bits 1) - (1 <<< bits)

private def upTree (base : Nat) : Nat → Nat → Nat → Nat → ReadM Nat
  | 0, _, _, value => pure value
  | n+1, node, place, value => do
    let b ← readBit (base + node)
    upTree base n (2 * node + b) (2 * place) (value + place * b)

private def direct : Nat → Nat → ReadM Nat
  | 0, value => pure value
  | n+1, value => do
    let b ← directBit
    direct n (2 * value + b)

private def matchLength (base pos : Nat) : ReadM Nat := do
  if (← readBit base) == 0 then return 2 + (← tree (base + 2 + 8 * pos) 3)
  if (← readBit (base + 1)) == 0 then return 10 + (← tree (base + 130 + 8 * pos) 3)
  return 18 + (← tree (base + 258) 8)

-- Zero-based distance. Each small slot owns the reverse tree in
-- [start,start+2^n); larger slots share only their four alignment bits.
private def newDistance (len : Nat) : ReadM Nat := do
  let slot ← tree (slotAt + 64 * min 3 (len - 2)) 6
  if slot < 4 then return slot
  let n := (slot >>> 1) - 1
  let start := (2 + (slot &&& 1)) <<< n
  if slot < 14 then return start + (← upTree (footerAt + start) n 1 1 0)
  let upper ← direct (n - 4) 0
  let lower ← upTree alignAt 4 1 1 0
  return start + (upper <<< 4) + lower

-- Until the first mismatch, an LZ literal after a match uses the
-- corresponding bit of the predicted byte to select a second or third tree.
private def guided (base hint : Nat) : Nat → Nat → ReadM Nat
  | 0, node => pure node
  | n+1, node => do
    let hb := (hint >>> n) &&& 1
    let b ← readBit (base + (hb + 1) * 256 + node)
    let next := 2 * node + b
    if hb == b then guided base hint n next else downTree base n next

-- History distances here are one-based, including before the first match.
private structure History where
  st : Nat := 0
  d0 : Nat := 1
  d1 : Nat := 1
  d2 : Nat := 1
  d3 : Nat := 1

private inductive Symbol where
  | lit (value : UInt8)
  | copy (len : Nat) (next : History)
  | marker

@[inline] private def literal (p : Layout) (h : History) (out : Data) (pos : Nat) : ReadM Symbol := do
  let prev := if pos == 0 then 0 else (out[out.size-1]?.getD 0).toNat
  let context := ((pos &&& p.lpMask) <<< p.lc) + (prev >>> (8 - p.lc))
  let base := litAt + 768 * context
  let node ← if h.st < 7 then downTree base 8 1 else do
    if h.d0 > pos then throw "invalid LZMA literal history"
    let hint := (out[out.size-h.d0]?.getD 0).toNat
    guided base hint 8 1
  return .lit (UInt8.ofNat (node - 256))

private def repeatSymbol (h : History) (ps : Nat) : ReadM Symbol := do
  let st := h.st
  let mut next := h
  if (← readBit (g0At + st)) == 0 then
    if (← readBit (shortAt + 16 * st + ps)) == 0 then
      return .copy 1 { h with st := if st < 7 then 9 else 11 }
  else if (← readBit (g1At + st)) == 0 then
    next := { h with d0 := h.d1, d1 := h.d0 }
  else if (← readBit (g2At + st)) == 0 then
    next := { h with d0 := h.d2, d2 := h.d1, d1 := h.d0 }
  else
    next := { h with d0 := h.d3, d3 := h.d2, d2 := h.d1, d1 := h.d0 }
  let len ← matchLength repLenAt ps
  return .copy len { next with st := if st < 7 then 8 else 11 }

@[inline] private def symbol (p : Layout) (h : History) (out : Data) (pos : Nat) : ReadM Symbol := do
  let ps := pos &&& p.posMask
  if (← readBit (16 * h.st + ps)) == 0 then return ← literal p h out pos
  if (← readBit (repAt + h.st)) != 0 then return ← repeatSymbol h ps
  let len ← matchLength lenAt ps
  let dist ← newDistance len
  if dist == 0xffffffff then return .marker
  return .copy len ⟨if h.st < 7 then 7 else 10, dist + 1, h.d0, h.d1, h.d2⟩

-- Source and destination progress together. Reading the *growing* array is
-- important when len > distance; no temporary history or match slice is needed.
private def repeatAt : (n : Nat) → (out : Data) → (i : Nat) → i < out.size → Data
  | 0, out, _, _ => out
  | n+1, out, i, hi => repeatAt n (out.push out[i]) (i+1) (by simpa using hi)

-- One decoding path for both APIs. Errors carry the committed output:
-- no speculative literal, default input byte, or stale dictionary entry.
private abbrev DecodeM := Except (String × Data)

@[inline] private def withOutput (out : Data) : Except String α → DecodeM α
  | .ok a => .ok a
  | .error msg => .error (msg, out)

private def strictResult : DecodeM (Data × Nat) → Except String (Data × Nat)
  | .ok r => .ok r
  | .error (msg, _) => .error msg

private def outputResult : DecodeM (Data × Nat) → Data
  | .ok (out, _) | .error (_, out) => out

private inductive Ending where
  | chunk (target packedEnd : Nat)
  | member (expected : Option Nat)

@[inline] private def Ending.limit : Ending → Option Nat
  | .chunk target _ => some target
  | .member expected => expected

private structure Decoded where
  out : Data
  history : History
  rangeState : RC

@[inline] private def afterLiteral (s : Nat) : Nat := if s < 4 then 0 else if s < 10 then s - 3 else s - 6

-- Endings require one last normalization even if no further bit is needed.
private def flush (out : Data) (s : RC) : DecodeM RC :=
  match normalize s with
  | .ok _ t => .ok t
  | .error msg _ => .error (msg, out)

-- The output array doubles as the dictionary. origin marks its most recent
-- reset; nothing before origin may be referenced, including a literal context.
private def runSymbols (dict origin : Nat) (p : Layout) (rule : Ending) :
    Nat → Data → History → RC → DecodeM Decoded
  | 0, out, _, _ => .error ("LZMA unterminated data", out)
  | n+1, out, hist, s => do
    match rule with
    | .chunk target packedEnd =>
      if out.size == target then
        let t ← flush out s
        if t.stop < packedEnd then throw ("truncated LZMA compressed data", out)
        if t.code == 0 && t.pos == packedEnd then return ⟨out, hist, t⟩
        throw ("LZMA2 chunk has an invalid range ending or compressed size", out)
    | .member (some target) =>
      if out.size == target then
        let t ← flush out s
        if t.code == 0 then return ⟨out, hist, t⟩
    | .member none => pure ()
    let pos := out.size - origin
    match symbol p hist out pos s with
    | .error msg _ => throw (msg, out)
    | .ok token r =>
      match token with
      | .marker =>
        match rule with
        | .chunk .. => throw ("LZMA end marker inside LZMA2 chunk", out)
        | .member expected =>
          if let some want := expected then
            if want != out.size then throw ("premature LZMA end marker", out)
          let t ← flush out r
          if t.code != 0 then throw ("invalid LZMA end marker interval", out)
          return ⟨out, hist, t⟩
      | .lit v =>
        if rule.limit == some out.size then throw ("LZMA literal exceeds output size", out)
        runSymbols dict origin p rule n (out.push v) { hist with st := afterLiteral hist.st } r
      | .copy len next =>
        if hd : 0 < next.d0 ∧ next.d0 ≤ pos ∧ next.d0 ≤ dict then
          let i := out.size - next.d0
          have hi : i < out.size := by dsimp [pos, i] at *; omega
          let count := match rule.limit with
            | none => len
            | some target => min len (target - out.size)
          let out' := repeatAt count out i hi
          if count < len then throw ("LZMA match exceeds output size", out')
          runSymbols dict origin p rule n out' next r
        else throw ("LZMA distance exceeds available dictionary", out)

private def member (c : Config) (input : Data) (expected : Option Nat) : DecodeM (Data × Nat) := do
  let p ← withOutput ByteArray.empty (layout c.lc c.lp c.pb)
  let s ← withOutput ByteArray.empty (startRC input 0 input.size)
  -- Each symbol reads at least one modeled bit. Without normalization, a
  -- decision decreases width by at least floor(2^24/2048) = 8192, as each
  -- branch has weight >= 1. There are < 2^19 such decisions per input byte.
  -- This is a termination bound, not a buffer allocation or format quota.
  let bound := (input.size + 1) <<< 19
  let fuel := min bound (expected.getD bound) + 2
  let r ← runSymbols (max 4096 (dictionary c)) 0 p (.member expected) fuel ByteArray.empty {} { s with probs := fresh p }
  return (r.out, r.rangeState.pos)

/-- Decode one raw LZMA1 stream. A known output size permits a flushed
markerless ending. Otherwise a range-coded end marker is required. -/
def lzma1 (c : Config) (input : Data) (expected : Option Nat) : Except String (Data × Nat) :=
  strictResult (member c input expected)

/-- Bytes emitted by the LZMA1 decoder up to the first error (or its full
output on success). This is an output projection, not a validity test. -/
def prefix1 (c : Config) (input : Data) (expected : Option Nat) : Data :=
  outputResult (member c input expected)

private structure Model where
  params : Layout
  history : History
  probs : Array UInt32

private def be16 (input : Data) (i : Nat) : Except String Nat :=
  if h : i + 1 < input.size then
    .ok ((input[i]'(by omega)).toNat * 256 + input[i+1].toNat)
  else .error "truncated LZMA2 chunk header"

-- New properties imply a state reset. A state-only reset reuses the
-- properties, but neither the probability values nor the recent distances.
private def modelFor (input : Data) (i ctrl : Nat) (carry : Option Model) : Except String Model := do
  if ctrl ≥ 0xc0 then
    let some byte := input[i+5]? |
      if i + 5 > input.size then throw "truncated LZMA2 chunk header"
      else throw "missing LZMA2 properties"
    let v := byte.toNat
    let lc := v % 9
    let lp := (v / 9) % 5
    let pb := v / 45
    if lc + lp > 4 then throw "invalid LZMA2 literal properties"
    let p ← layout lc lp pb
    return ⟨p, {}, fresh p⟩
  let some m := carry | throw "missing LZMA2 model reset"
  if ctrl ≥ 0xa0 then return ⟨m.params, {}, fresh m.params⟩
  return m

private def chunks (dict : Nat) (input : Data) :
    Nat → Nat → Nat → Data → Option Model → DecodeM (Data × Nat)
  | 0, _, _, out, _ => .error ("unterminated LZMA2 stream", out)
  | fuel+1, i, origin, out, carry => do
    let some byte := input[i]? | throw ("missing LZMA2 end marker", out)
    let ctrl := byte.toNat
    if ctrl == 0 then return (out, i+1)
    -- Both stored and range-coded chunks emit at least one byte. Thus
    -- empty output identifies the first control at any starting offset.
    if out.isEmpty && ctrl != 1 && ctrl < 0xe0 then throw ("missing LZMA2 dictionary reset", out)
    if ctrl == 1 || ctrl == 2 then
      let len := (← withOutput out (be16 input (i+1))) + 1
      let payload := i + 3
      if hw : payload + len ≤ input.size then
        -- 01 drops properties as well as history. 02 preserves the exact
        -- incoming model state (including an outstanding need for properties).
        let reset := ctrl == 1
        let origin' := if reset then out.size else origin
        let out' := input.copySlice payload out out.size len false
        return ← chunks dict input fuel (payload + len) origin' out' (if reset then none else carry)
      else
        throw ("truncated uncompressed LZMA2 chunk", out ++ input.extract payload input.size)
    if ctrl < 0x80 then throw ("reserved LZMA2 control byte", out)
    -- Validate the control/model transition before interpreting range data.
    let m ← withOutput out (modelFor input i ctrl carry)
    let unpack := ((ctrl &&& 31) <<< 16) + (← withOutput out (be16 input (i+1))) + 1
    let pack := (← withOutput out (be16 input (i+3))) + 1
    let payload := i + (if ctrl ≥ 0xc0 then 6 else 5)
    let stop := payload + pack
    let s ← withOutput out (startRC input payload stop)
    let origin' := if ctrl ≥ 0xe0 then out.size else origin
    let r ← runSymbols dict origin' m.params (.chunk (out.size + unpack) stop) (unpack+1)
      out m.history { s with probs := m.probs }
    let next : Model := ⟨m.params, r.history, r.rangeState.probs⟩
    chunks dict input fuel stop origin' r.out (some next)

private def stream2 (c : Config) (input : Data) : DecodeM (Data × Nat) :=
  chunks (max 4096 (dictionary c)) input (input.size+1) 0 0 ByteArray.empty none

/-- Decode one raw LZMA2 stream, including its control-byte end marker.
Bytes after that marker are left to the caller. -/
def lzma2 (c : Config) (input : Data) : Except String (Data × Nat) :=
  strictResult (stream2 c input)

/-- Bytes emitted by the LZMA2 decoder up to the first error (or its full
output on success). Even a truncated chunk can have emitted bytes. -/
def prefix2 (c : Config) (input : Data) : Data :=
  outputResult (stream2 c input)

private theorem sameOutput {r : DecodeM (Data × Nat)} {out : Data} {used : Nat}
    (h : strictResult r = .ok (out, used)) : outputResult r = out := by
  cases r with
  | ok value => cases value; cases h; rfl
  | error fault => cases fault; cases h

theorem prefix1_of_ok {c : Config} {xs out : Data} {expected : Option Nat} {used : Nat}
    (h : lzma1 c xs expected = .ok (out, used)) : prefix1 c xs expected = out :=
  sameOutput (r := member c xs expected) h

theorem prefix2_of_ok {c : Config} {xs out : Data} {used : Nat}
    (h : lzma2 c xs = .ok (out, used)) : prefix2 c xs = out :=
  sameOutput (r := stream2 c xs) h

/-- For *any* short first stored chunk with a complete header, strict decoding
fails, but the entire available payload, and nothing from the header, is emitted. -/
theorem shortStored (c : Config) (xs : Data) (hc : xs[0]? = some 1)
    (hh : 2 < xs.size)
    (short : xs.size < 3 + ((xs[1]'(by omega)).toNat * 256 + xs[2].toNat + 1)) :
    lzma2 c xs = .error "truncated uncompressed LZMA2 chunk" ∧
    prefix2 c xs = xs.extract 3 xs.size := by
  let n := (xs[1]'(by omega)).toNat * 256 + xs[2].toNat
  have bh : be16 xs 1 = .ok n := by simp [be16, hh, n]
  have hw : ¬ 3 + (n + 1) ≤ xs.size := Nat.not_le.mpr short
  have step : stream2 c xs = .error ("truncated uncompressed LZMA2 chunk", xs.extract 3 xs.size) := by
    simp [stream2, chunks, hc, bh, withOutput, Bind.bind, Except.bind, hw] <;> rfl
  simp [lzma2, prefix2, step, strictResult, outputResult]

def decodeMember (c : Config) (xs : Data) (expected : Option Nat) :
    Except (String × Data) (Data × Nat) := member c xs expected
def decodeStream (c : Config) (xs : Data) : Except (String × Data) (Data × Nat) := stream2 c xs

/-- Start at an unsliced block payload. Report a relative byte count so that
    framing can still verify the absolute offset of the check and index. -/
def decodeStreamAt (c : Config) (input : Data) (start : Nat) :
    Except (String × Data) (Data × Nat) := do
  let (d,stop) ← chunks (max 4096 (dictionary c)) input (input.size-start+1) start 0 ByteArray.empty none
  return (d,stop-start)

end Xz.Decode
