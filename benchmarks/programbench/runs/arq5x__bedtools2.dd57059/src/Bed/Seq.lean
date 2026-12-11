import Bed.Types
import Std.Data.HashMap.Basic
namespace Bed.Seq
open Bed.Types

-- Keep physical line widths separate from sequence coordinates: a CRLF is
-- two bytes on disk, and the offset in an .fai is an absolute byte offset.
private structure Contig where
  title     : String
  bases     : Array Char
  offset    : Nat
  lineBases : Nat
  lineBytes : Nat

private structure Building where
  title     : String
  offset    : Nat
  lineBases : Nat := 0
  lineBytes : Nat := 0
  pieces    : List String := []

private structure Reader where
  pos     : Nat := 0
  current : Option Building := none
  revDone : List Contig := []

private def closeEntry (s : Reader) : List Contig :=
  match s.current with
  | none => s.revDone
  | some e =>
    { title := e.title, offset := e.offset, lineBases := e.lineBases,
      lineBytes := e.lineBytes, bases := (String.join e.pieces.reverse).toList.toArray } :: s.revDone

private def eatLine (s : Reader) (raw : String) (lf : Nat) : Reader := Id.run do
  let bytes := raw.utf8ByteSize + lf
  let after := s.pos + bytes
  let line := (raw.dropEndWhile (· == '\r')).toString
  if line.startsWith ">" then
    let title := (line.drop 1).trimAscii.toString
    return { pos := after, revDone := closeEntry s, current := some { title, offset := after } }
  let nextEntry := s.current.map fun e =>
    let bases := String.ofList (line.toList.filter (!Char.isWhitespace ·))
    if bases.isEmpty then
      if e.lineBytes == 0 then { e with offset := after } else e
    else
      { e with
        pieces := bases :: e.pieces
        lineBytes := if e.lineBytes == 0 then bytes else e.lineBytes
        lineBases := if e.lineBytes == 0 then bases.length else e.lineBases }
  return { s with pos := after, current := nextEntry }

private def parseLines : List String → Reader → List Contig
  | [], st => (closeEntry st).reverse
  | [last], st => (closeEntry (eatLine st last 0)).reverse
  | line :: more, st => parseLines more (eatLine st line 1)

private def readFasta (s : String) : List Contig := parseLines (s.splitOn "\n") {}

private def shortName (title : String) : String :=
  (title.takeWhile (!Char.isWhitespace ·)).toString

private def indexLine (e : Contig) : String :=
  tab [shortName e.title, toString e.bases.size, toString e.offset, toString e.lineBases, toString e.lineBytes]

private abbrev Catalog := Std.HashMap String Contig

private def catalog (es : List Contig) (full : Bool) : Catalog :=
  es.foldl (fun m e =>
    let short := shortName e.title
    if m.contains short then m else
      let m := m.insert short e
      if full then m.insert e.title e else m) {}

-- Index only the first occurrence of a short reference name, in file order.
private def prepareIndex (c : Ctx) (es : List Contig) : List (String × String) × String := Id.run do
  let file := c.val "-fi"
  let path := file ++ ".fai"
  if ["", "-", "stdin", "/dev/stdin"].contains file || (c.file? path).isSome then return ([], "")
  let mut seen : Std.HashMap String Unit := {}
  let mut rows := []
  let mut warnings := []
  for e in es do
    let name := shortName e.title
    if seen.contains name then
      warnings := s!"[W::fai_insert_index] Ignoring duplicate sequence \"{name}\" at byte offset {e.offset}" :: warnings
    else
      seen := seen.insert name ()
      rows := indexLine e :: rows
  return ([(path, lines rows.reverse)], lines warnings.reverse)

private def complement (rna : Bool) (b : Char) : Char :=
  let ch := match b.toUpper with
    | 'A' => if rna then 'U' else 'T'
    | 'C' => 'G'
    | 'G' => 'C'
    | 'T' | 'U' => 'A'
    | 'R' => 'Y'
    | 'Y' => 'R'
    | 'K' => 'M'
    | 'M' => 'K'
    | 'B' => 'V'
    | 'V' => 'B'
    | 'D' => 'H'
    | 'H' => 'D'
    | same => same
  if b.isLower then ch.toLower else ch

private def subSeq (e : Contig) (lo hi : Nat) : String :=
  String.ofList (e.bases.extract lo hi).toList

private def csvNat (s : String) : Option (List Nat) :=
  ((s.splitOn ",").filter (· != "")).mapM String.toNat?

-- BED12 starts are relative to chromStart. Splice in genomic order first;
-- reverse-complement the whole result, not the individual blocks.
private def spliced (e : Contig) (r : Rec) : Option String := do
  let n ← (atS r.fields 9).toNat?
  let sz ← csvNat (atS r.fields 10)
  let off ← csvNat (atS r.fields 11)
  if n != sz.length || n != off.length then none else
    return String.join ((off.zip sz).map fun (d, k) =>
      let lo := r.start.toNat + d
      subSeq e lo (lo+k))

private def recordStrand (r : Rec) : String :=
  match r.kind with
  | "gff" => r.strand
  | "vcf" => "+"
  | _ => atS r.fields 5

private def location (r : Rec) : String := s!"{r.chrom}:{r.start}-{r.stop}"

private def description (c : Ctx) (r : Rec) : String :=
  let coords := location r
  let name := match r.kind with
    | "gff" => r.name
    | "vcf" => atS r.fields 2
    | _ => atS r.fields 3
  let key := if c.has "-name" || c.has "-name+" then name ++ "::" ++ coords
             else if c.has "-nameOnly" then name else coords
  if c.has "-s" then key ++ "(" ++ recordStrand r ++ ")" else key

private def getRow (c : Ctx) (r : Rec) (s : String) : String :=
  if c.has "-bedOut" then tab [r.text, s]
  else if c.has "-tab" then tab [description c r, s]
  else ">" ++ description c r ++ "\n" ++ s

private structure Counts where
  a : Nat := 0
  c : Nat := 0
  g : Nat := 0
  t : Nat := 0
  n : Nat := 0
  other : Nat := 0

private def countBase (st : Counts) (ch : Char) : Counts :=
  match ch.toUpper with
  | 'A' => { st with a := st.a+1 }
  | 'C' => { st with c := st.c+1 }
  | 'G' => { st with g := st.g+1 }
  | 'T' | 'U' => { st with t := st.t+1 }
  | 'N' => { st with n := st.n+1 }
  | _   => { st with other := st.other+1 }

private def fraction (n d : Nat) : String :=
  let scaled := n * 1000000
  let q := scaled / d
  let r := 2 * (scaled % d)
  let units := if r > d || (r == d && q % 2 == 1) then q + 1 else q
  let decimals := toString (units % 1000000)
  toString (units / 1000000) ++ "." ++ zeros (6 - decimals.length) ++ decimals

private def occurrences (pat : List Char) : List Char → Nat → Nat
  | [], hits => hits
  | ch :: cs, hits =>
    occurrences pat cs (if pat.isPrefixOf (ch :: cs) then hits+1 else hits)

private def patternCount (c : Ctx) (s : String) : Nat :=
  let pat := c.val "-pattern"
  let ignoreCase := c.has "-C"
  let key := (if ignoreCase then pat.toUpper else pat).toList
  if key.isEmpty then 0 else occurrences key (if ignoreCase then s.toUpper else s).toList 0

private def nucHeader (c : Ctx) (cols : Nat) : String :=
  let names := List.replicate cols "usercol" ++
    ["pct_at", "pct_gc", "num_A", "num_C", "num_G", "num_T", "num_N", "num_oth", "seq_len"] ++
    (if c.has "-seq" then ["seq"] else []) ++
    (if c.has "-pattern" then ["user_patt_count"] else [])
  "#" ++ tab (names.zipIdx.map fun (tag, i) => toString (i+1) ++ "_" ++ tag)

private def nucRow (c : Ctx) (r : Rec) (s : String) : String :=
  let b := s.toList.foldl countBase {}
  let len := s.length
  tab ([r.text, fraction (b.a + b.t) len, fraction (b.g + b.c) len] ++
       [b.a, b.c, b.g, b.t, b.n, b.other, len].map toString ++
       (if c.has "-seq" then [s] else []) ++
       (if c.has "-pattern" then [toString (patternCount c s)] else []))

private def beyond (r : Rec) (size : Nat) : String :=
  s!"Feature ({location r}) beyond the length of {r.chrom} size ({size} bp).  Skipping."

private inductive RowIssue where
  | skip (msg : String)
  | stop (msg : String)

private def row (c : Ctx) (nuc : Bool) (db : Catalog) (r : Rec) : Except RowIssue String := do
  if r.start == r.stop then
    throw (.skip s!"Feature ({location r}) has length = 0, Skipping.")
  let some e := db[r.chrom]? | throw (.skip (if nuc then beyond r 0 else
    s!"WARNING. chromosome ({r.chrom}) was not found in the FASTA file. Skipping."))
  if r.start < 0 || r.stop < r.start || r.stop.toNat > e.bases.size then throw (.skip (beyond r e.bases.size))
  let split := !nuc && c.has "-split" && r.kind == "bed" && r.fields.length >= 12
  let raw ← if split then
      match spliced e r with
      | some seq => pure seq
      | none => throw (.stop "Error: found wrong block counts while splitting entry.")
    else pure (subSeq e r.start.toNat r.stop.toNat)
  let s := if c.has "-s" && recordStrand r == "-" then
      String.ofList (raw.toList.reverse.map (complement (!nuc && c.has "-rna")))
    else raw
  return if nuc then nucRow c r s else getRow c r s

private def route (dest output warnings : String) (writes : List (String × String)) : Res :=
  if ["", "-", "stdout", "/dev/stdout"].contains dest then { out := output, err := warnings, writes }
  else { err := warnings, writes := writes ++ [(dest, output)] }

private def extract (c : Ctx) (nuc : Bool) (es : List Contig) (rs : List Rec) : Res := Id.run do
  let db := catalog es false
  let mut output := []
  let mut warnings := []
  if nuc then
    if let r :: _ := rs then output := [nucHeader c r.fields.length]
  let mut status := (0 : UInt32)
  for r in rs do
    match row c nuc db r with
    | .ok s => output := s :: output
    | .error (.skip msg) => warnings := msg :: warnings
    | .error (.stop msg) =>
      warnings := msg :: warnings
      status := 1
      break
  let (writes, indexWarnings) := prepareIndex c es
  let res := route (if nuc then "stdout" else c.val "-fo" "stdout")
    (lines output.reverse) (indexWarnings ++ lines warnings.reverse) writes
  return { res with code := status }

private abbrev Spans := Std.HashMap String (List (Nat × Nat))

private def maskSpans (rs : List Rec) : Spans :=
  rs.foldl (fun m r => m.insert r.chrom ((r.start.toNat, r.stop.toNat) :: (m[r.chrom]?).getD [])) {}

private def applyMask (bases : Array Char) (spans : List (Nat × Nat)) (soft : Bool) (mc : Char) : Array Char := Id.run do
  let mut a := bases
  for (lo, hi) in spans do
    for i in [lo:min hi a.size] do
      if h : i < a.size then
        a := a.set i (if soft then a[i].toLower else mc) h
  return a

private def wrap (a : Array Char) (width : Nat) : List String :=
  let w := max 1 width
  (List.range ((a.size + w - 1) / w)).map fun i =>
    String.ofList (a.extract (i*w) (min ((i+1)*w) a.size)).toList

private def mask (c : Ctx) (es : List Contig) (rs : List Rec) : Res :=
  let spans := maskSpans rs
  let full := c.has "-fullHeader"
  let soft := c.has "-soft"
  let mc := (c.val "-mc" "N").toList.headD 'N'
  let blocks := es.map fun e =>
    let short := shortName e.title
    let name := if full then e.title else short
    let intervals := (spans[short]?).getD []
    let a := applyMask e.bases intervals soft mc
    lines ((">" ++ name) :: wrap a e.lineBases)
  route (c.val "-fo" "stdout") (String.join blocks) "" []

private inductive Mode where
  | get
  | maskFa
  | nuc
  deriving DecidableEq

private def unknownArgs (switches params : List String) : List String → List String
  | [] => []
  | arg :: rest =>
    if switches.contains arg then unknownArgs switches params rest
    else if params.contains arg then
      match rest with
      | [] => [arg]
      | _ :: tail => unknownArgs switches params tail
    else arg :: unknownArgs switches params rest

private def usageError? (c : Ctx) (mode : Mode) : Option Res :=
  let switches := match mode with
    | .get => ["-s", "-rna", "-name", "-name+", "-nameOnly", "-tab", "-bedOut", "-split", "-fullHeader"]
    | .maskFa => ["-soft", "-fullHeader"]
    | .nuc => ["-s", "-seq", "-C", "-fullHeader"]
  let params := ["-fi", "-bed"] ++ (match mode with
    | .get => ["-fo"]
    | .maskFa => ["-fo", "-mc"]
    | .nuc => ["-pattern"])
  let args := if c.args.head? == some c.cmd then c.args.drop 1 else c.args
  let bad := unknownArgs switches params args
  if !bad.isEmpty then
    some { code := 2, err := String.join (bad.map fun a => s!"\n*****ERROR: Unrecognized parameter: {a} *****\n") }
  else if !c.has "-fi" || !c.has "-bed" || (mode == .maskFa && !c.has "-fo") then
    some { code := 2 }
  else none

def run (c : Ctx) : Res := Id.run do
  let some mode := (match c.cmd with
    | "getfasta" | "fastaFromBed" => some Mode.get
    | "maskfasta" | "maskFastaFromBed" => some Mode.maskFa
    | "nuc" | "nucBed" => some Mode.nuc
    | _ => none) | return fail s!"Unknown sequence command: {c.cmd}\n"
  if let some err := usageError? c mode then return err
  let es := readFasta (c.input "-fi")
  let rs := c.recs "-bed"
  match mode with
  | .maskFa => return mask c es rs
  | .nuc => return extract c true es rs
  | .get => return extract c false es rs

end Bed.Seq

