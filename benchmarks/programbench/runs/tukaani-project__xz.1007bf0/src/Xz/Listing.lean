import Xz.Types
namespace Xz.Listing

open Xz.Types

-- Positions are absolute offsets, with an exclusive limit. No cursor in the
-- index reader traverses compressed payloads. A Block Header is needed only
-- for the second verbose level.
private abbrev corrupt := failure
private abbrev unsupported := optionsMsg
private def vliMax : Nat := 0x7FFFFFFFFFFFFFFF
private abbrev Result := Except String

private abbrev byteAt := atN

private def wordAt (a : Data) (p : Nat) : Nat :=
  byteAt a p + 256 * (byteAt a (p+1) + 256 * (byteAt a (p+2) + 256 * byteAt a (p+3)))

private def crcTable : Array UInt32 := Id.run do
  let mut t := #[]
  for n in [:256] do
    let mut x := UInt32.ofNat n
    for _ in [:8] do
      x := (x >>> 1) ^^^ (if x &&& 1 == 1 then 0xEDB88320 else 0)
    t := t.push x
  return t

private def crcMatches (a : Data) (lo hi atCRC : Nat) : Bool := Id.run do
  let mut v : UInt32 := 0xFFFFFFFF
  for i in [lo:hi] do
    let j := (v ^^^ UInt32.ofNat (byteAt a i)).toUInt8.toNat
    v := (v >>> 8) ^^^ crcTable[j]?.getD 0
  return (v ^^^ 0xFFFFFFFF).toNat == wordAt a atCRC

private def isZeroRange (a : Data) (lo hi : Nat) : Bool := Id.run do
  for i in [lo:hi] do
    if byteAt a i != 0 then return false
  return true

private def vli (a : Data) (pos limit : Nat) : Result (Nat × Nat) := do
  let mut val := 0
  for j in [:9] do
    let i := pos+j
    if i >= limit then throw corrupt
    let u := byteAt a i
    if j != 0 && u == 0 then throw corrupt
    val := val + ((u % 128) <<< (7*j))
    if u < 128 then return (val, i+1)
  throw corrupt

private def padded (n : Nat) := (n + 3) / 4 * 4

private structure Entry where
  unpadded : Nat
  raw : Nat

private structure StreamInfo where
  start : Nat
  size : Nat
  raw : Nat
  padding : Nat
  check : Nat
  records : Array Entry

private def mib : Nat := 1048576
private def ceilMiB (n : Nat) : String := toString ((n+mib-1)/mib) ++ " MiB"

-- Listing budgets the file Index, not the LZMA2 dictionary, output size, or
-- file data supplied by the caller. Model a 64-bit reader workspace, the
-- per-Stream trees and record groups, and two 64-bit offsets per record.
-- This is an accounting estimate, not a bound on the Lean runtime's heap.
private def indexBudget (streams records : Nat) : Nat :=
  let groups := streams + records / 512
  32768 + 256*streams + 96*groups + 16*records

private def limitBody (need limit : Nat) : String :=
  let cap := if limit < mib then toString limit ++ " B" else toString (limit/mib) ++ " MiB"
  "Memory usage limit reached\n/workspace/executable: " ++ ceilMiB need ++
    " of memory is required. The limit is " ++ cap ++ "."

private def readIndex (a : Data) (lo hi limit streamCount priorRecords : Nat) :
    Result (Array Entry × Nat × Nat) := do
  if lo+8 > hi || byteAt a lo != 0 then throw corrupt
  let lim := hi-4
  let (count, init) ← vli a (lo+1) lim
  -- Each record must occupy at least two bytes. Check before iterating.
  if 2*count > lim-init then throw corrupt
  if limit != 0 then
    let need := indexBudget streamCount (priorRecords + count)
    if need > limit then throw (limitBody need limit)
  if !crcMatches a lo lim lim then throw corrupt
  let mut pos := init
  let mut entries := #[]
  let mut comp := 0
  let mut raw := 0
  for _ in [:count] do
    let (u, p) ← vli a pos lim
    if u < 5 then throw corrupt
    let (r, q) ← vli a p lim
    entries := entries.push ⟨u, r⟩
    comp := comp + padded u
    raw := raw + r
    if raw > vliMax || comp > lo then throw corrupt
    pos := q
  if padded pos != lim || !isZeroRange a pos lim then throw corrupt
  return (entries, comp, raw)

private def magic (a : Data) (i : Nat) : Bool :=
  byteAt a i == 0xFD && byteAt a (i+1) == 0x37 && byteAt a (i+2) == 0x7A &&
  byteAt a (i+3) == 0x58 && byteAt a (i+4) == 0x5A && byteAt a (i+5) == 0

private def headerCheck (a : Data) (p : Nat) : Result Nat := do
  if !magic a p || !crcMatches a (p+6) (p+8) (p+8) then throw corrupt
  if byteAt a (p+6) != 0 || byteAt a (p+7) >= 16 then throw unsupported
  return byteAt a (p+7)

private def unpadEnd (a : Data) : Nat → Nat
  | 0 => 0
  | n+1 => if byteAt a n == 0 then unpadEnd a n else n+1

private def readLastStream (a : Data) (stop limit streamCount priorRecords : Nat) : Result StreamInfo := do
  let e := unpadEnd a stop
  if e < 32 || e % 4 != 0 || byteAt a (e-2) != 0x59 || byteAt a (e-1) != 0x5A then
    throw corrupt
  let foot := e-12
  if !crcMatches a (foot+4) (e-2) foot then throw corrupt
  let check := byteAt a (e-3)
  if byteAt a (e-4) != 0 || check >= 16 then throw unsupported
  let back := (wordAt a (foot+4) + 1) * 4
  if 12 + back > foot then throw corrupt
  let idx := foot-back
  let (entries, comp, raw) ← readIndex a idx foot limit streamCount priorRecords
  if comp+12 > idx then throw corrupt
  let start := idx-comp-12
  if (← headerCheck a start) != check then throw corrupt
  return ⟨start, e-start, raw, stop-e, check, entries⟩

private def readStreams (a : Data) (limit : Nat) : Result (List StreamInfo) := do
  if a.size < 24 then throw "Too small to be a valid .xz file"
  if !magic a 0 then throw formatMsg
  let _ ← headerCheck a 0
  if a.size % 4 != 0 then throw corrupt
  let mut streams := []
  let mut stop := a.size
  let mut totalRaw := 0
  let mut priorRecords := 0
  -- At least 32 bytes disappear on every successful iteration.
  for k in [:a.size / 32] do
    let s ← readLastStream a stop limit (k+1) priorRecords
    priorRecords := priorRecords + s.records.size
    totalRaw := totalRaw + s.raw
    if totalRaw > vliMax then throw corrupt
    streams := s :: streams
    stop := s.start
    if stop == 0 then return streams
  throw corrupt

-- Aggregate successful files only. Checks is a mask indexed by the Stream
-- Flags Check ID. The neutral element is also the empty robot totals row.
structure Totals where
  files : Nat := 0
  streams : Nat := 0
  blocks : Nat := 0
  compressed : Nat := 0
  uncompressed : Nat := 0
  checks : Nat := 0
  padding : Nat := 0
  memory : Nat := 0
  sizesInHeaders : Bool := true
  minVersion : Nat := 50000002
  deriving Inhabited, Repr

def Totals.add (a b : Totals) : Totals :=
  { files := a.files + b.files, streams := a.streams + b.streams,
    blocks := a.blocks + b.blocks, compressed := a.compressed + b.compressed,
    uncompressed := a.uncompressed + b.uncompressed, checks := a.checks ||| b.checks,
    padding := a.padding + b.padding, memory := max a.memory b.memory,
    sizesInHeaders := a.sizesInHeaders && b.sizesInHeaders,
    minVersion := max a.minVersion b.minVersion }

-- Streaming callers may accumulate per-worker subtotals in any grouping.
theorem Totals.add_assoc (a b c : Totals) : (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c
  simp [Totals.add, Nat.add_assoc, Nat.or_assoc, Nat.max_assoc, Bool.and_assoc]

structure StreamRow where
  number : Nat
  blocks : Nat
  compOffset : Nat
  rawOffset : Nat
  compSize : Nat
  rawSize : Nat
  check : Nat
  padding : Nat
  deriving Inhabited, Repr

structure BlockDetail where
  checkVal : String
  headerSize : Nat
  hasComp : Bool
  hasRaw : Bool
  compSize : Nat
  memory : Nat
  minVersion : Nat
  filters : String
  deriving Inhabited, Repr

structure BlockRow where
  stream : Nat
  inStream : Nat
  inFile : Nat
  compOffset : Nat
  rawOffset : Nat
  totalSize : Nat
  rawSize : Nat
  check : Nat
  detail : Option BlockDetail
  deriving Inhabited, Repr

structure FileInfo where
  stats : Totals
  streams : Array StreamRow
  blocks : Array BlockRow
  deriving Inhabited, Repr

private def checkSize (id : Nat) : Nat :=
  if id == 0 then 0 else 4 <<< ((id-1)/3)

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def checkValue (a : Data) (id pos : Nat) : String := Id.run do
  let n := checkSize id
  if n == 0 then return "---"
  let mut s := ""
  for i in [:n] do
    -- CRC fields are little-endian integers; other checks are byte strings.
    let j := if id == 1 || id == 4 then n-1-i else i
    let b := byteAt a (pos+j)
    s := (s.push (hexDigit (b/16))).push (hexDigit (b%16))
  return s

private def dictString (n : Nat) : String :=
  if n % 1073741824 == 0 then toString (n/1073741824) ++ "GiB"
  else if n % 1048576 == 0 then toString (n/1048576) ++ "MiB"
  else if n % 1024 == 0 then toString (n/1024) ++ "KiB"
  else toString n

private def bcjName : Nat → String
  | 4 => "x86" | 5 => "powerpc" | 6 => "ia64" | 7 => "arm"
  | 8 => "armthumb" | 9 => "sparc" | 10 => "arm64" | 11 => "riscv"
  | _ => ""

private structure FilterInfo where
  text : String
  memory : Nat
  version : Nat := 50000002

-- Decode the on-disk options, not the encoder's command line. The memory
-- figures are in bytes on the 64-bit target, as required by --robot.
private def readFilter (a : Data) (id pos len : Nat) (last : Bool) : Result FilterInfo := do
  if id == 0x21 then
    if !last || len != 1 then throw unsupported
    let prop := byteAt a pos
    if prop > 40 then throw unsupported
    let dict := if prop == 40 then 0xFFFFFFFF else (2+prop%2) <<< (prop/2+11)
    return { text := "--lzma2=dict=" ++ dictString dict, memory := 66200 + dict }
  if last then throw unsupported
  if id == 3 then
    if len != 1 then throw unsupported
    return { text := "--delta=dist=" ++ toString (byteAt a pos + 1), memory := 352 }
  let name := bcjName id
  if name.isEmpty || (len != 0 && len != 4) then throw unsupported
  let start := if len == 0 then 0 else wordAt a pos
  return { text := "--" ++ name ++ (if start == 0 then "" else "=start=" ++ toString start),
           memory := 1024, version := if id == 10 then 50040002
                                      else if id == 11 then 50060002 else 50000002 }

private def readDetail (a : Data) (pos check : Nat) (record : Entry) : Result BlockDetail := do
  let code := byteAt a pos
  let header := (code+1)*4
  let chk := checkSize check
  if code == 0 || header + chk >= record.unpadded then throw corrupt
  let lim := pos + header - 4
  if !crcMatches a pos lim lim then throw corrupt
  let flags := byteAt a (pos+1)
  if flags &&& 0x3C != 0 then throw unsupported
  let count := flags%4 + 1
  let hasComp := flags &&& 64 != 0
  let hasRaw := flags &&& 128 != 0
  let comp := record.unpadded-header-chk
  let mut p := pos+2
  if hasComp then
    let (n, nextPos) ← vli a p lim
    if n != comp then throw corrupt
    p := nextPos
  if hasRaw then
    let (n, nextPos) ← vli a p lim
    if n != record.raw then throw corrupt
    p := nextPos
  let mut memory := 0
  let mut version := 50000002
  let mut filters := #[]
  for i in [:count] do
    let (id, q) ← vli a p lim
    let (len, r) ← vli a q lim
    if r+len > lim then throw corrupt
    let f ← readFilter a id r len (i+1 == count)
    memory := memory + f.memory
    version := max version f.version
    filters := filters.push f.text
    p := r+len
  if !isZeroRange a p lim then throw unsupported
  let checkPos := pos + padded record.unpadded - chk
  return ⟨checkValue a check checkPos, header, hasComp, hasRaw, comp, memory,
          version, String.intercalate " " filters.toList⟩

-- The Indexes determine the complete file summary and Stream table before
-- any Block Header is read. Keep that information even on a later error.
private def indexSummary (c : Config) (size : Nat) (streams : List StreamInfo) :
    Totals × Array StreamRow := Id.run do
  let mut t : Totals := { files := 1, compressed := size }
  let mut rows := #[]
  for s in streams do
    let num := t.streams+1
    if c.verbosity >= 1 then
      rows := rows.push ⟨num, s.records.size, s.start, t.uncompressed, s.size, s.raw,
                         s.check, s.padding⟩
    t := { t with streams := num, blocks := t.blocks + s.records.size,
                  padding := t.padding + s.padding, checks := t.checks ||| (1 <<< s.check),
                  uncompressed := t.uncompressed + s.raw }
  return (t, rows)

-- inspect collects these rows; entry prints them as they become available.
-- A failed Block Header leaves acc exactly at the last completed row.
private def foldBlockRows {α : Type} (c : Config) (a : Data) (streams : List StreamInfo)
    (stats : Totals) (init : α) (push : α → BlockRow → α) : α × Except String Totals := Id.run do
  if c.verbosity < 1 then return (init, .ok stats)
  let mut acc := init
  let mut t := stats
  let mut stream := 0
  let mut inFile := 0
  let mut ro := 0
  for s in streams do
    stream := stream+1
    let mut co := s.start+12
    let mut num := 0
    for r in s.records do
      let size := padded r.unpadded
      let mut detail := none
      if c.verbosity >= 2 then
        match readDetail a co s.check r with
        | .error e => return (acc, .error e)
        | .ok d =>
          t := { t with memory := max t.memory d.memory, minVersion := max t.minVersion d.minVersion,
                        sizesInHeaders := t.sizesInHeaders && d.hasComp && d.hasRaw }
          detail := some d
      inFile := inFile+1
      num := num+1
      acc := push acc ⟨stream, num, inFile, co, ro, size, r.raw, s.check, detail⟩
      co := co+size
      ro := ro+r.raw
  return (acc, .ok t)

-- Level 0 reads only the envelope and Indexes. Level 1 tabulates the Index
-- records. Only level 2 reads Block Headers and stored Checks; no mode decodes
-- payloads. This API, unlike entry, requires a fully successful inspection.
def inspect (c : Config) (a : Data) : Except String FileInfo := do
  let streams ← readStreams a c.memDec
  let (stats, sr) := indexSummary c a.size streams
  let (br, result) := foldBlockRows c a streams stats #[] Array.push
  return ⟨← result, sr, br⟩

-- Integer formatting avoids locale and floating-point state; round at the
-- displayed precision, including ties to an even last digit.
private def roundDiv (n d : Nat) : Nat :=
  let q := n/d
  let r := 2*(n%d)
  if r > d || (r == d && q%2 == 1) then q+1 else q

private def fill (n : Nat) (c : Char := ' ') : String := String.ofList (List.replicate n c)
private def right (width : Nat) (s : String) : String := fill (width-s.length) ++ s
private def left (width : Nat) (s : String) : String := s ++ fill (width-s.length)

private def ratio (comp raw : Nat) : String :=
  if raw == 0 || comp*1000 > raw*9999 then "---"
  else
    let r := roundDiv (comp*1000) raw
    let tailDigits := toString (r%1000)
    toString (r/1000) ++ "." ++ fill (3-tailDigits.length) '0' ++ tailDigits

private def checkName : Nat → String
  | 0 => "None" | 1 => "CRC32" | 4 => "CRC64" | 10 => "SHA-256"
  | n => "Unknown-" ++ toString n

private def checkIDs (mask : Nat) : List Nat :=
  (List.range 16).filter fun i => mask &&& (1 <<< i) != 0

private def checkList (mask : Nat) (sep : String) : String :=
  if mask == 0 then "None" else String.intercalate sep ((checkIDs mask).map checkName)

private def compactCheck (mask : Nat) : String :=
  if (checkIDs mask).length > 1 then "Mixed" else checkList mask ""

private def versionString (v : Nat) : String :=
  toString (v/10000000) ++ "." ++ toString (v/10000%1000) ++ "." ++ toString (v/10%1000)

private def niceSize (n : Nat) (exactBytes : Bool) : String := Id.run do
  let bs := toString n ++ " B"
  let mut unit := "B"
  let mut scale := 1
  for nextUnit in ["KiB", "MiB", "GiB", "TiB"] do
    if n < scale*1024 then break
    scale := scale*1024
    unit := nextUnit
  if scale == 1 then return bs
  let tenths := roundDiv (10*n) scale
  let s := toString (tenths/10) ++ "." ++ toString (tenths%10) ++ " " ++ unit
  return if exactBytes then s ++ " (" ++ bs ++ ")" else s

private def tsv (fields : List String) : String := String.intercalate "\t" fields ++ "\n"
private def statFields (t : Totals) : List String :=
  [toString t.streams, toString t.blocks, toString t.compressed, toString t.uncompressed,
   ratio t.compressed t.uncompressed, checkList t.checks ",", toString t.padding]
private def debugFields (t : Totals) : List String :=
  [toString t.memory, if t.sizesInHeaders then "yes" else "no", toString t.minVersion]
private def flags (d : BlockDetail) : String :=
  (if d.hasComp then "c" else "-") ++ (if d.hasRaw then "u" else "-")

private def robotStream (s : StreamRow) : String :=
  tsv ["stream", toString s.number, toString s.blocks, toString s.compOffset, toString s.rawOffset,
       toString s.compSize, toString s.rawSize, ratio s.compSize s.rawSize, checkName s.check,
       toString s.padding]

private def robotBlock (b : BlockRow) (debug : Bool) : String :=
  let fields := ["block", toString b.stream, toString b.inStream, toString b.inFile,
                 toString b.compOffset, toString b.rawOffset, toString b.totalSize,
                 toString b.rawSize, ratio b.totalSize b.rawSize, checkName b.check]
  match b.detail with
  | some d => tsv (if debug then fields ++ [d.checkVal, toString d.headerSize, flags d,
                           toString d.compSize, toString d.memory, d.filters] else fields)
  | none => tsv fields

private def shortHeader := "Strms  Blocks   Compressed Uncompressed  Ratio  Check   Filename\n"
private def shortRow (t : Totals) (name : String) : String :=
  right 5 (toString t.streams) ++ " " ++ right 7 (toString t.blocks) ++ " " ++
  right 12 (niceSize t.compressed false) ++ " " ++ right 12 (niceSize t.uncompressed false) ++
  "  " ++ right 5 (ratio t.compressed t.uncompressed) ++ "  " ++
  left 7 (compactCheck t.checks) ++ " " ++ name ++ "\n"

private def label (key value : String) : String := "  " ++ left 19 (key ++ ":") ++ value ++ "\n"
private def verboseStats (t : Totals) : String :=
  label "Streams" (toString t.streams) ++ label "Blocks" (toString t.blocks) ++
  label "Compressed size" (niceSize t.compressed true) ++
  label "Uncompressed size" (niceSize t.uncompressed true) ++
  label "Ratio" (ratio t.compressed t.uncompressed) ++ label "Check" (checkList t.checks ", ") ++
  label "Stream Padding" (niceSize t.padding true)

private def verboseDebug (t : Totals) : String :=
  label "Memory needed" (ceilMiB t.memory) ++
  label "Sizes in headers" (if t.sizesInHeaders then "Yes" else "No") ++
  "  Minimum XZ Utils version: " ++ versionString t.minVersion ++ "\n"

private def tableCols (stream n co ro cs rs rat : String) : String :=
  "  " ++ right 8 stream ++ "  " ++ right 8 n ++ "  " ++ right 14 co ++ "  " ++ right 14 ro ++
  "  " ++ right 14 cs ++ "  " ++ right 14 rs ++ "  " ++ right 5 rat ++ "  "

private def numericCols (stream n co ro cs rs : Nat) : String :=
  tableCols (toString stream) (toString n) (toString co) (toString ro) (toString cs)
            (toString rs) (ratio cs rs)

private def streamHeading := tableCols "Stream" "Blocks" "CompOffset" "UncompOffset"
                                      "CompSize" "UncompSize" "Ratio" ++ left 9 "Check" ++ "  Padding\n"

private def streamLine (s : StreamRow) : String :=
  numericCols s.number s.blocks s.compOffset s.rawOffset s.compSize s.rawSize ++
  left 9 (checkName s.check) ++ "  " ++ right 7 (toString s.padding) ++ "\n"

private def debugCols (w : Nat) (check value header flag cs mem filters : String) : String :=
  left 9 check ++ "  " ++ left w value ++ "  " ++ right 6 header ++ "  " ++ left 5 flag ++
  "  " ++ right 14 cs ++ "  " ++ right 10 mem ++ "  " ++ filters

private def blockHeading (debug : Bool) (w : Nat) : String :=
  tableCols "Stream" "Block" "CompOffset" "UncompOffset" "TotalSize" "UncompSize" "Ratio" ++
  (if debug then debugCols w "Check" "CheckVal" "Header" "Flags" "CompSize" "MemUsage" "Filters"
   else "Check") ++ "\n"

private def blockLine (b : BlockRow) (debug : Bool) (w : Nat) : String :=
  let row := numericCols b.stream b.inStream b.compOffset b.rawOffset b.totalSize b.rawSize
  let check := checkName b.check
  match b.detail with
  | some d => row ++ (if debug then debugCols w check d.checkVal (toString d.headerSize) (flags d)
                          (toString d.compSize) (ceilMiB d.memory) d.filters else check) ++ "\n"
  | none => row ++ check ++ "\n"

-- Headers for human verbose output precede even the attempted open/read.
private def operandHeader (c : Config) (path : String) (index count : Nat) (first : Bool) : String :=
  if c.robot || c.verbosity < 1 then "" else
    let ordinal := toString index ++ (if count == 0 then "" else "/" ++ toString count)
    (if first then "" else "\n") ++ path ++ " (" ++ ordinal ++ ")\n"

private def checkWidth (mask : Nat) : Nat :=
  (checkIDs mask).foldl (fun w i => max w (2*checkSize i)) 8

-- Everything visible after the Indexes are accepted but before the first
-- Block Header is examined. Short and robot headings only appear now.
private def tableStart (c : Config) (path : String) (t : Totals) (sr : Array StreamRow)
    (first : Bool) (w : Nat) : String := Id.run do
  if c.robot then
    let mut out := tsv ["name", path] ++ tsv ("file" :: statFields t)
    if c.verbosity >= 1 then
      for s in sr do out := out ++ robotStream s
    return out
  if c.verbosity < 1 then return (if first then shortHeader else "") ++ shortRow t path
  let mut out := verboseStats t ++ "  Streams:\n" ++ streamHeading
  for s in sr do out := out ++ streamLine s
  if t.blocks != 0 then out := out ++ "  Blocks:\n" ++ blockHeading (c.verbosity >= 2) w
  return out

private def appendBlock (c : Config) (w : Nat) (out : String) (b : BlockRow) : String :=
  out ++ (if c.robot then robotBlock b (c.verbosity >= 2) else blockLine b (c.verbosity >= 2) w)

private def debugTail (c : Config) (t : Totals) : String :=
  if c.verbosity < 2 then "" else
    if c.robot then tsv ("summary" :: debugFields t) else verboseDebug t

-- Use the same verbosity as inspect (or a lower one); first is relative to
-- visible stdout, independent of whether any preceding operand succeeded.
def renderFile (c : Config) (name : String) (f : FileInfo) (index : Nat := 1)
    (count : Nat := 1) (first : Bool := index == 1) : String := Id.run do
  let path := renderPath name
  let w := checkWidth f.stats.checks
  let mut out := operandHeader c path index count first ++ tableStart c path f.stats f.streams first w
  if c.verbosity >= 1 then
    for b in f.blocks do out := appendBlock c w out b
  return out ++ debugTail c f.stats

-- Print one operand. The first component is stdout even on failure; the
-- second is either this *whole* file's stats or an unprefixed error body.
-- No final totals are printed here. count = 0 denotes an unknown list length.
def entry (c : Config) (name : String) (input : Except String Data) (index count : Nat)
    (first : Bool) : String × Except String Totals :=
  let path := renderPath name
  let heading := operandHeader c path index count first
  match input with
  | .error e =>
    let loneStdin := count == 1 && name == "-" && e == "--list does not support reading from standard input"
    (if loneStdin then "" else heading, .error e)
  | .ok a =>
    match readStreams a c.memDec with
    | .error e => (heading, .error e)
    | .ok streams =>
      let (t, sr) := indexSummary c a.size streams
      let w := checkWidth t.checks
      let pre := heading ++ tableStart c path t sr first w
      let (out, result) := foldBlockRows c a streams t pre (appendBlock c w)
      match result with
      | .error e => (out, .error e)
      | .ok st => (out ++ debugTail c st, .ok st)

-- Atomic convenience wrapper retained for callers that don't need prefixes.
def listFile (c : Config) (name : String) (a : Data) (index : Nat := 1)
    (count : Nat := 1) (first : Bool := index == 1) : Except String (String × Totals) := do
  let (out, result) := entry c name (.ok a) index count first
  return (out, ← result)

def renderTotals (c : Config) (t : Totals) : String :=
  if c.robot then tsv (["totals"] ++ statFields t ++ [toString t.files] ++
                         (if c.verbosity >= 2 then debugFields t else []))
  else if t.files < 2 then ""
  else if c.verbosity >= 1 then
    "\nTotals:\n" ++ label "Number of files" (toString t.files) ++ verboseStats t ++
    (if c.verbosity >= 2 then verboseDebug t else "")
  else fill 79 '-' ++ "\n" ++ shortRow t (toString t.files ++ " files")

structure Report where
  stdout : String
  errors : List (String × String)
  totals : Totals
  deriving Inhabited, Repr

def Report.exitCode (r : Report) : UInt32 := if r.errors.isEmpty then 0 else 1

def Report.stderr (r : Report) (program : String) : String :=
  String.join (r.errors.map fun (path, reason) =>
    program ++ ": " ++ (if reason.startsWith "--list" then "" else renderPath path ++ ": ") ++ reason ++ "\n")

-- Batch entry point for drivers that already have the file data or the open
-- error for each operand. A streaming driver can use the same order: emit
-- entry.1 unconditionally, add stats only on success, finish with renderTotals.
def listInputs (c : Config) (inputs : List (String × Except String Data)) : Report := Id.run do
  let count := if c.filesFrom.isSome then 0 else inputs.length
  let mut i := 0
  let mut t : Totals := {}
  let mut out := ""
  let mut errors := []
  for (name, input) in inputs do
    i := i+1
    let (s, result) := entry c name input i count out.isEmpty
    out := out ++ s
    match result with
    | .ok u => t := t.add u
    | .error e => errors := (name, e) :: errors
  return ⟨out ++ renderTotals c t, errors.reverse, t⟩

-- Convenience entry for in-memory callers which need just stdout or the
-- first parsing error. Use listInputs if partial successes must be retained.
def listFiles (c : Config) (files : List (String × Data)) : Except String String := do
  let mut i := 0
  let mut t : Totals := {}
  let mut out := ""
  let count := if c.filesFrom.isSome then 0 else files.length
  for (name, a) in files do
    i := i+1
    let (s, u) ← listFile c name a i count (i == 1)
    out := out ++ s
    t := t.add u
  return out ++ renderTotals c t

end Xz.Listing
