import Lz.Types
namespace Lz.Listing

open Lz.Types

/- Only the descriptor and encoded extents matter for listing. No blocks are
   decompressed and no storage is allocated from a length in the input. -/
private inductive Descriptor where
  | standard (blockId : Nat) (independent contentCheck : Bool) (raw : Option Nat)
  | legacy
  | skippable

private structure Frame where
  desc : Descriptor
  physicalBytes : Nat
  seekBytes : Nat
  physical_le_seek : physicalBytes ≤ seekBytes

private inductive Problem where
  | format
  | shortMagic
  | unknownMagic (afterWord : Nat)
  | corruptLegacy (oversized : Bool)
  | shortSkipSize

private def skipMagic (w : Nat) : Bool := (w &&& 0xfffffff0) == 0x184d2a50

private def knownMagic (w : Nat) : Bool :=
  w == 0x184d2204 || w == 0x184c2102 || skipMagic w

private inductive BlockStream where
  | standard (blockCheck contentCheck : Bool)
  | legacy

private inductive BlockAction where
  | nextMagic
  | last (trailer : Nat)
  | data (skip : Nat)

private def action (a : Buf) (stream : BlockStream) (p : Nat) : Except Problem BlockAction :=
  let word := little a p 4
  match stream with
  | .standard bc cc =>
    -- A nonempty partial size word is zero-extended, but the seek is
    -- calculated from a full four-byte word.
    if word == 0 then .ok (.last (if cc then 4 else 0))
    else .ok (.data ((word &&& 0x7fffffff) + (if bc then 4 else 0)))
  | .legacy =>
    let blockMax := 8 * 1024 * 1024
    if p + 4 > a.size then .error (.corruptLegacy false)
    else if knownMagic word then .ok .nextMagic
    else if word > blockMax + blockMax / 255 + 16 then .error (.corruptLegacy true)
    else .ok (.data word)

private def finishBlocks (first p : Nat) : Except Problem {q : Nat // first < q} :=
  if h : first < p then .ok ⟨p, h⟩ else .error .format

-- p is a seek position, not necessarily an index into a. Read only when
-- it precedes EOF. A header by itself is not a block stream.
private def endOfBlocks (a : Buf) (stream : BlockStream) (first p : Nat) (hp : first ≤ p) :
    Except Problem {q : Nat // first < q} :=
  if h : p < a.size then
    match action a stream p with
    | .error e => .error e
    | .ok .nextMagic => finishBlocks first p
    | .ok (.last trailer) => .ok ⟨p + 4 + trailer, by omega⟩
    | .ok (.data skip) => endOfBlocks a stream first (p + 4 + skip) (by omega)
  else finishBlocks first p
termination_by a.size - p
decreasing_by omega

private structure Extent (start limit : Nat) where
  desc : Descriptor
  seekEnd : Nat
  advances : start < min limit seekEnd

-- Only the physical cursor is used to find the next frame. A discrepancy
-- between it and the seek cursor can occur only in the final frame.
private def Extent.stop {s n : Nat} (f : Extent s n) := min n f.seekEnd

private theorem Extent.bounded {s n : Nat} (f : Extent s n) : f.stop ≤ n :=
  Nat.min_le_left _ _

private theorem Extent.overshoot_at_eof {s n : Nat} (f : Extent s n)
    (h : f.stop < f.seekEnd) : f.stop = n := by
  dsimp [Extent.stop] at h ⊢
  omega

private def Extent.frame {s n : Nat} (f : Extent s n) : Frame where
  desc := f.desc
  physicalBytes := f.stop - s
  seekBytes := f.seekEnd - s
  physical_le_seek := Nat.sub_le_sub_right (Nat.min_le_right _ _) _

private def bitSet (x mask : Nat) : Bool := (x &&& mask) != 0

private def readFrame (a : Buf) (p : Nat) : Except Problem (Extent p a.size) := do
  if hp : p + 4 ≤ a.size then
    let magic := little a p 4
    if magic == 0x184c2102 then
      let endPos ← endOfBlocks a .legacy (p + 4) (p + 4) (Nat.le_refl _)
      return ⟨.legacy, endPos.val, by have := endPos.property; omega⟩
    if skipMagic magic then
      if hs : p + 8 ≤ a.size then
        let payload := little a (p + 4) 4
        return ⟨.skippable, p + 8 + payload, by omega⟩
      else throw .shortSkipSize
    if magic != 0x184d2204 then throw (.unknownMagic (p + 4))
    let flg := (a[p + 4]?.getD 0).toNat
    let bd := (a[p + 5]?.getD 0).toNat
    let blockId := bd / 16
    if flg / 64 != 1 || bitSet flg 2 || bd % 16 != 0 || blockId < 4 || blockId > 7 then
      throw .format
    let hasSize := bitSet flg 8
    let hc := p + 6 + (if hasSize then 8 else 0) + (if bitSet flg 1 then 4 else 0)
    if hh : hc + 1 ≤ a.size then
      let headerCheck := ((xxh32 (a.extract (p + 4) hc)) >>> 8).toUInt8
      if headerCheck != a[hc]?.getD 0 then throw .format
      let n := if hasSize then little a (p + 6) 8 else 0
      let raw := if n == 0 then none else some n
      let cc := bitSet flg 4
      let first := hc + 1
      let endPos ← endOfBlocks a (.standard (bitSet flg 16) cc) first first (Nat.le_refl _)
      have hAdv : p < min a.size endPos.val := by
        have h : hc + 1 < endPos.val := endPos.property
        dsimp [hc] at h
        omega
      return ⟨.standard blockId (bitSet flg 32) cc raw, endPos.val, hAdv⟩
    else throw .format
  else throw .shortMagic

private def scan (a : Buf) (p : Nat) (frames : Array Frame) : Array Frame × Option Problem :=
  if h : p < a.size then
    match readFrame a p with
    | .error e => (frames, some e)
    | .ok f => scan a f.stop (frames.push f.frame)
  else (frames, if frames.isEmpty then some .format else none)
termination_by a.size - p
decreasing_by have hadv : p < f.stop := f.advances; omega

-- A completed scan accounts for every physical byte exactly once. This
-- includes the short EOF tail of a frame accepted by the listing scanner.
private def bytesIn (fs : Array Frame) : Nat := (fs.toList.map Frame.physicalBytes).sum

private theorem bytesIn_push (fs : Array Frame) (f : Frame) :
    bytesIn (fs.push f) = bytesIn fs + f.physicalBytes := by
  simp [bytesIn, List.sum_append]

private def Accounted (result : Array Frame × Option Problem) (size : Nat) : Prop :=
  result.2 = none → bytesIn result.1 = size

private theorem scan_accounting (a : Buf) (p : Nat) (fs : Array Frame)
    (hp : p ≤ a.size) (hs : bytesIn fs = p) :
    Accounted (scan a p fs) a.size := by
  rw [scan]
  split
  · cases e : readFrame a p with
    | error _ =>
      intro impossible
      cases impossible
    | ok f =>
      apply scan_accounting a f.stop _ f.bounded
      rw [bytesIn_push, hs]
      change p + (f.stop - p) = f.stop
      have hadv : p < f.stop := f.advances
      omega
  · intro _
    exact hs.trans (by omega)
termination_by a.size - p
decreasing_by have hadv : p < f.stop := f.advances; omega

private def typeLabel : Descriptor → String
  | .standard .. => "LZ4Frame"
  | .legacy      => "LegacyFrame"
  | .skippable   => "SkippableFrame"

private def blockLabel : Descriptor → String
  | .standard b i _ _ => "B" ++ toString b ++ (if i then "I" else "D")
  | _                 => "-"

private def checkLabel : Descriptor → String
  | .standard _ _ true _ => "XXH32"
  | _                    => "-"

private def rawSize : Descriptor → Option Nat
  | .standard _ _ _ n => n
  | _                 => none

private def right (width : Nat) (s : String) : String :=
  String.ofList (List.replicate (width - s.length) ' ') ++ s

-- Numerator / denominator to two decimal places, rounding to nearest-even.
private def fixed2 (num den : Nat) : String :=
  let x := num * 100
  let q := x / den
  let twiceRem := 2 * (x % den)
  let inc := twiceRem > den || (twiceRem == den && q % 2 == 1)
  let n := if inc then q + 1 else q
  let frac := n % 100
  toString (n / 100) ++ "." ++ (if frac < 10 then "0" else "") ++ toString frac

private def humanBytes (n : Nat) : String := Id.run do
  let mut divisor := 1
  let mut suffix := ""
  for unit in ["K", "M", "G", "T", "P", "E"] do
    if n < divisor * 1024 then break
    divisor := divisor * 1024
    suffix := unit
  return fixed2 n divisor ++ suffix

private def summaryHeading :=
  "    Frames           Type Block  Compressed  Uncompressed    Ratio   Filename\n"

private def detailHeading :=
  "     Frame           Type Block Checksum           Compressed         Uncompressed     Ratio\n"

private def columns (idx : Nat) (ty blk : String) : String :=
  right 10 (toString idx) ++ " " ++ right 14 ty ++ " " ++ right 5 blk

private def summaryLine (name : String) (stored : Nat) (frames : Array Frame) : String := Id.run do
  let some first := frames[0]? | return ""
  let mut ty := typeLabel first.desc
  let mut blk := blockLabel first.desc
  let mut total : Option Nat := some 0
  for f in frames do
    if ty != typeLabel f.desc then ty := "-"
    if blk != blockLabel f.desc then blk := "-"
    total := match total, rawSize f.desc with
      | some x, some y => some (x + y)
      | _, _ => none
  let sizes := columns frames.size ty blk ++ " " ++ right 11 (humanBytes stored) ++
    " " ++ right 13 ((total.map humanBytes).getD "-") ++ " "
  match total with
  | none => return sizes ++ right 8 "-" ++ "   " ++ name ++ "\n"
  | some raw =>
    return sizes ++ right 8 (fixed2 (stored * 100) raw) ++ "%  " ++ name ++ " \n"

private def detailLine (idx : Nat) (f : Frame) : String :=
  let raw := rawSize f.desc
  let sizes := columns idx (typeLabel f.desc) (blockLabel f.desc) ++
    " " ++ right 8 (checkLabel f.desc) ++ " " ++ right 20 (toString f.seekBytes) ++
    " " ++ right 20 ((raw.map toString).getD "-") ++ " "
  match raw with
  | some n => sizes ++ right 9 (fixed2 (f.seekBytes * 100) n) ++ "%\n"
  | none =>
    sizes ++ right 9 "-" ++ (match f.desc with | .standard .. => " \n" | _ => "\n")

private def formatMessage (path : String) :=
  "lz4: " ++ path ++ ": File format not recognized \n"

private def problemMessage (path : String) (level : Nat) : Problem → UInt32 × String
  | .shortMagic => (40, "Error 40 : Unrecognized header : Magic Number unreadable \n")
  | .shortSkipSize => (42, "Error 42 : Stream error : skippable size unreadable \n")
  | .format => (1, formatMessage path)
  | .corruptLegacy oversized =>
    let note := if oversized && level >= 4 then "Error : block in legacy frame is too large \n" else ""
    (1, note ++ "Corrupted legacy frame \n" ++ formatMessage path)
  | .unknownMagic pos =>
    let msg := if level >= 3 then "Stream followed by undecodable data at position " ++ toString pos ++ " \n" else ""
    (1, msg ++ formatMessage path)

private def failure (level : Nat) (out : String) (code : UInt32) (msg : String) :
    UInt32 × String × String :=
  (code, out, if level == 0 then "" else msg)

/-- List regular file images in argument order. Stdin selection, the version
    banner and platform diagnostics belong to the caller. All paths here,
    including a literal dash, are file names. -/
def run (cfg : Config) (files : List (String × Option Buf)) : UInt32 × String × String := Id.run do
  let detailed := decide (3 ≤ cfg.displayLevel)
  let mut out := if detailed then "" else summaryHeading
  let count := toString files.length
  let mut i := 0
  for (path, source) in files do
    i := i + 1
    let some a := source
      | return failure cfg.displayLevel out 1 ("lz4: " ++ path ++ " is not a regular file \n")
    let name := (path.splitOn "/").getLast?.getD path
    let (frames, problem) := scan a 0 #[]
    if detailed then
      out := out ++ name ++ "(" ++ toString i ++ "/" ++ count ++ ")\n" ++ detailHeading
      let mut index := 0
      for frame in frames do
        index := index + 1
        out := out ++ detailLine index frame
    if let some e := problem then
      let (code, message) := problemMessage path cfg.displayLevel e
      return failure cfg.displayLevel out code message
    if detailed then out := out ++ "\n"
    else out := out ++ summaryLine name a.size frames
  return (0, out, "")

end Lz.Listing
