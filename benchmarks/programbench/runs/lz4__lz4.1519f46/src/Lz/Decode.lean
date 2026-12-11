import Lz.Types
namespace Lz.Decode

open Lz.Types

-- All byte counts, including accumulated lengths from extension bytes, are Nats.
-- No allocation is sized from a frame's claimed content size.
private abbrev Bounded (cap : Nat) := { b : Buf // b.size ≤ cap }

private def extraLen (src : Buf) (limit : Nat) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel+1, i, n =>
    let b := (src[i]?.getD 0).toNat
    let n' := n + b
    if n' > limit then none
    else if b == 255 then extraLen src limit fuel (i+1) n'
    else some (i+1, n')

private def readLen (src : Buf) (i nib base limit : Nat) : Option (Nat × Nat) :=
  if nib + base > limit then none
  else if nib == 15 then extraLen src limit (src.size - i) i (nib+base)
  else some (i, nib+base)

private def copyLits (src : Buf) : Nat → Nat → Buf → Buf
  | 0, _, dst => dst
  | n+1, i, dst => copyLits src n (i+1) (dst.push (src[i]?.getD 0))

private theorem size_copyLits (src : Buf) (n i : Nat) (dst : Buf) :
    (copyLits src n i dst).size = dst.size + n := by
  induction n generalizing i dst with
  | zero => rfl
  | succ n ih => simp only [copyLits, ih, Array.size_push]; omega

-- The history is logically dict ++ (the prior blocks of THIS frame) ++ dst.
-- Keep these separate; in particular, neither copy a 64-KiB window per token
-- nor read a byte of the preceding frame. A match may cross both boundaries.
private def copyMatch (dict past : Buf) (prior off : Nat) : Nat → Buf → Buf
  | 0, dst => dst
  | n+1, dst =>
    let b :=
      if off ≤ dst.size then dst[dst.size - off]?.getD 0
      else
        let back := off - dst.size
        if back ≤ prior then past[past.size - back]?.getD 0
        else dict[dict.size - (back - prior)]?.getD 0
    copyMatch dict past prior off n (dst.push b)

private theorem size_copyMatch (dict past : Buf) (prior off n : Nat) (dst : Buf) :
    (copyMatch dict past prior off n dst).size = dst.size + n := by
  induction n generalizing dst with
  | zero => rfl
  | succ n ih => simp only [copyMatch, ih, Array.size_push]; omega

-- Each iteration consumes at least one token. Literal and match growth are
-- checked *before* either copy and their sizes are carried to the next step.
private def sequences (dict past src : Buf) (prior cap : Nat) :
    Nat → Nat → Bounded cap → Option (Bounded cap)
  | 0, _, _ => none
  | fuel+1, i, dst => do
    let token ← src[i]?
    let (j, n) ← readLen src (i+1) (token.toNat / 16) 0 (cap - dst.val.size)
    let p := j + n
    if p > src.size then none else
    if h : dst.val.size + n ≤ cap then
      let lits : Bounded cap :=
        ⟨copyLits src n j dst.val, by rw [size_copyLits]; exact h⟩
      if p == src.size then
        if i == 0 || n >= 5 then some lits else none
      else if p + 8 > src.size || lits.val.size + 12 > cap then none
      else
        let off := little src p 2
        if off == 0 || off > dict.size + prior + lits.val.size then none else
        let (q, m) ← readLen src (p+2) (token.toNat % 16) 4 (cap - lits.val.size)
        if q + 6 > src.size then none else
        if hm : lits.val.size + m ≤ cap then
          let matched : Bounded cap :=
            ⟨copyMatch dict past prior off m lits.val, by rw [size_copyMatch]; exact hm⟩
          sequences dict past src prior cap fuel q matched
        else none
    else none

private def rawBlock (dict past src : Buf) (prior cap : Nat) : Option (Bounded cap) :=
  sequences dict past src (min past.size prior) cap src.size 0 ⟨#[], Nat.zero_le _⟩


private def diagnostic (out : Buf) (code : Nat) (why : String) : DecodeResult :=
  { bytes := out, code := code.toUInt32, err := "Error " ++ toString code ++ " : " ++ why ++ " \n" }

private def incomplete (out : Buf) := diagnostic out 26 "LZ4F frame decoding could not complete: invalid frame"

private def badFrame (out : Buf) (written : Nat) (why : String) :=
  diagnostic (if written == out.size then out else out.extract 0 written) 34
    ("Decompression error : ERROR_" ++ why)

private structure Header where
  cap : Nat
  independent : Bool
  blockCrc : Bool
  contentCrc : Bool
  contentBytes : Option Nat
  verifyChecksum : Bool := true

private def modernHeader (src out : Buf) (p : Nat) : Except DecodeResult (Header × Nat) := do
  if p+7 > src.size then throw (incomplete out)
  let flg := (src[p+4]?.getD 0).toNat
  let bd := (src[p+5]?.getD 0).toNat
  let hasSize := (flg &&& 8) != 0
  let hasID := (flg &&& 1) != 0
  let hc := p+6 + (if hasSize then 8 else 0) + (if hasID then 4 else 0)
  if flg / 64 != 1 then throw (badFrame out out.size "headerVersion_wrong")
  if (flg &&& 2) != 0 then throw (badFrame out out.size "reservedFlag_set")
  if hc >= src.size then throw (incomplete out)
  if (bd &&& 143) != 0 then throw (badFrame out out.size "reservedFlag_set")
  let idBD := bd / 16
  if idBD < 4 then throw (badFrame out out.size "maxBlockSize_invalid")
  -- Optional dictionary ID is an identifier for the caller, not a hash.
  -- It participates, along with every other descriptor byte, in HC.
  let hashByte := UInt8.ofNat ((xxh32 (src.extract (p+4) hc)).toNat >>> 8)
  if hashByte != src[hc]?.getD 0 then throw (badFrame out out.size "headerChecksum_invalid")
  let h := { cap := 65536 <<< (2*(idBD-4)), independent := (flg &&& 32) != 0,
             blockCrc := (flg &&& 16) != 0, contentCrc := (flg &&& 4) != 0,
             contentBytes := if hasSize then some (little src (p+6) 8) else none : Header }
  return (h, hc+1)

-- A successful streaming decode call publishes its output. A format error
-- does not publish that call's output; EOF with more input requested is
-- detected AFTER the last successful call. Keep a watermark instead of a
-- second copy of the output. Fields can straddle reads; raw bytes are copied
-- as read, but compressed bytes wait for the whole block (and its checksum).
private def ioSize : Nat := 4194304

private structure Delivery where
  readEnd : Nat
  written : Nat

private def readField (d : Delivery) (stop outSize : Nat) : Delivery :=
  if stop ≤ d.readEnd then d else
    ⟨d.readEnd + ((stop-d.readEnd-1)/ioSize+1)*ioSize, outSize⟩

private def produced (d : Delivery) (size : Nat) : Delivery :=
  { d with written := d.written + ((size-d.written-1)/ioSize)*ioSize }

private def readRaw (d : Delivery) (p n outSize : Nat) : Delivery :=
  let stop := p+n
  let d' :=
    if stop ≤ d.readEnd then d else
      let lastStart := d.readEnd + ((stop-d.readEnd-1)/ioSize)*ioSize
      { readEnd := lastStart+ioSize, written := outSize + (lastStart-p) : Delivery }
  produced d' (outSize+n)

private structure Tail where
  pos : Nat
  out : Buf
  delivery : Delivery

private def readBlock (dict src : Buf) (h : Header) (start p n : Nat) (uncompressed : Bool)
    (out : Buf) (d : Delivery) : Except DecodeResult Tail := do
  if n > h.cap then throw (badFrame out d.written "maxBlockSize_invalid")
  let q := p+n
  let stop := q + (if h.blockCrc then 4 else 0)
  if uncompressed then
    let available := min n (src.size-p)
    let d := readRaw d p available out.size
    let payload := src.extract p (p+available)
    let out' := out ++ payload
    if stop > src.size then throw (incomplete out')
    let d := readField d stop out'.size
    if h.verifyChecksum && h.blockCrc && u32 src q != xxh32 payload then
      throw (badFrame out' d.written "blockChecksum_invalid")
    return ⟨stop, out', d⟩
  else
    if stop > src.size then throw (incomplete out)
    let d := readField d stop out.size
    let payload := src.extract p q
    if h.verifyChecksum && h.blockCrc && u32 src q != xxh32 payload then
      throw (badFrame out d.written "blockChecksum_invalid")
    let prior := if h.independent then 0 else out.size - start
    let some block := rawBlock dict out payload prior h.cap
      | throw (badFrame out d.written "decompressionFailed")
    let size := out.size + block.val.size
    return ⟨stop, out ++ block.val, produced d size⟩

private def footer (src out : Buf) (h : Header) (start p : Nat) (d : Delivery) :
    Except DecodeResult Tail := do
  if let some expected := h.contentBytes then
    if expected != out.size - start then throw (badFrame out d.written "frameSize_wrong")
  if h.contentCrc then
    if p+4 > src.size then throw (incomplete out)
    let d := readField d (p+4) out.size
    let hash := xxh32 (if start == 0 then out else out.extract start out.size)
    if h.verifyChecksum && u32 src p != hash then throw (badFrame out d.written "contentChecksum_invalid")
    return ⟨p+4, out, d⟩
  return ⟨p, out, d⟩

private def blocks (dict src : Buf) (h : Header) (start : Nat) :
    Nat → Tail → Except DecodeResult Tail
  | 0, t => .error (incomplete t.out)
  | fuel+1, ⟨p, out, d⟩ => do
    if p+4 > src.size then throw (incomplete out)
    let q := p+4
    let d := readField d q out.size
    let w := (u32 src p).toNat
    if w == 0 then footer src out h start q d else
      let t ← readBlock dict src h start q (w &&& 0x7fffffff) (w >= 0x80000000) out d
      blocks dict src h start fuel t

private def modern (dict src out : Buf) (p readEnd : Nat) (verify : Bool := true) : Except DecodeResult Tail := do
  let (h, q) ← modernHeader src out p
  let d := readField ⟨readEnd, out.size⟩ q out.size
  blocks dict src {h with verifyChecksum := verify} out.size ((src.size-q)/4+1) ⟨q, out, d⟩


-- Legacy has no end marker. A full size word larger than compressBound(8 MiB)
-- belongs to the stream selector; leave the cursor at that word. A short
-- size word, in contrast, is an error within the legacy stream.
private def legacyCap : Nat := 8*1024*1024

private def legacyBlocks (src : Buf) : Nat → Nat → Buf → Except DecodeResult (Nat × Buf)
  | 0, p, out =>
    if p == src.size then .ok (p,out)
    else .error (diagnostic out 61 "Error: cannot read block size in Legacy format")
  | fuel+1, p, out => do
    if p == src.size then return (p, out)
    if p+4 > src.size then throw (diagnostic out 61 "Error: cannot read block size in Legacy format")
    let n := (u32 src p).toNat
    if n > legacyCap + legacyCap/255 + 16 then return (p, out)
    let q := p+4+n
    if q > src.size then throw (diagnostic out 63 "Read error : cannot access compressed block !")
    let some b := rawBlock #[] #[] (src.extract (p+4) q) 0 legacyCap
      | throw (diagnostic out 64 "Decoding Failed ! Corrupted input detected !")
    legacyBlocks src fuel q (out ++ b.val)

private def streamInput (cfg : Config) : Bool :=
  match cfg.inputs with
  | [] => true
  | name :: _ => name == "-" || name == "stdin" || name == "/dev/stdin"

private def isSkip (magic : Nat) : Bool := (magic &&& 0xfffffff0) == 0x184d2a50

private def trailingWarning (cfg : Config) (out : Buf) (pos : Nat) : DecodeResult :=
  let msg :=
    if cfg.displayLevel < 2 then ""
    else if streamInput cfg then "Stream followed by undecodable data \n"
    else "Stream followed by undecodable data at position " ++ toString pos ++ " \n"
  { bytes := out, code := 1, err := msg }

-- readEnd = none: selecting a stream by its magic (also after legacy/skip).
-- readEnd = some _: inside the concatenated modern-frame reader. In
-- particular, trailing fragments here are *not* an initial magic read.
private def streams (cfg : Config) (dict src : Buf) :
    Nat → Nat → Buf → Option Nat → DecodeResult
  | 0, p, out, _ => if p >= src.size then { bytes := out } else incomplete out
  | fuel+1, p, out, readEnd =>
    if p >= src.size then { bytes := out }
    else if p+4 > src.size then
      if readEnd.isSome then incomplete out
      else diagnostic out 40 "Unrecognized header : Magic Number unreadable"
    else
      let magic := (u32 src p).toNat
      if magic == 0x184d2204 then
        match modern dict src out p (readEnd.getD (p+4)) cfg.frameCrc with
        | .error e => e
        | .ok t => streams cfg dict src fuel t.pos t.out (some t.delivery.readEnd)
      else if isSkip magic then
        if p+8 > src.size then
          if readEnd.isSome then incomplete out
          else diagnostic out 42 "Stream error : skippable size unreadable"
        else
          let q := p+8+(u32 src (p+4)).toNat
          if q > src.size then
            if readEnd.isSome then incomplete out
            else if streamInput cfg then diagnostic out 43 "Stream error : cannot skip skippable area"
            else { bytes := out } -- seeking past EOF on a regular file succeeds
          else
            let nextEnd := readEnd.map (fun e => (readField ⟨e, out.size⟩ q out.size).readEnd)
            streams cfg dict src fuel q out nextEnd
      else if readEnd.isSome then
        if p+7 > src.size then incomplete out else badFrame out out.size "frameType_unknown"
      else if magic == 0x184c2102 then
        match legacyBlocks src ((src.size-(p+4))/4+1) (p+4) out with
        | .error e => e
        | .ok (q, acc) => streams cfg dict src fuel q acc none
      else if p != 0 then trailingWarning cfg out (p+4)
      else if cfg.mode != "test" && cfg.passThrough then { bytes := src }
      else diagnostic out 44 "Unrecognized header : file cannot be decoded"

/-- Decode independently of the output sink: even test mode and failures retain
    the bytes already delivered. The caller owns progress and file summaries.
    For skippable areas, the first input name distinguishes a file from stdin. -/
def decode (cfg : Config) (dict src : Buf) : DecodeResult :=
  let r := streams cfg dict src (src.size/4+1) 0 #[] none
  if cfg.displayLevel == 0 then { r with err := "" } else r

theorem decode_quiet (cfg : Config) (dict src : Buf) (h : cfg.displayLevel = 0) :
    (decode cfg dict src).err = "" := by simp [decode, h]

def unpack (dict src : Buf) (cap : Nat) : Option Buf :=
  (rawBlock dict #[] src 0 cap).map Subtype.val

end Lz.Decode
