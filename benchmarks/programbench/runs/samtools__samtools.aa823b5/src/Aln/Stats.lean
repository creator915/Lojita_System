import Aln.Core
namespace Aln.Stats
open Aln.Core

def crc32 (xs : List UInt8) : UInt32 := Id.run do
  let mut v : UInt32 := 0xffffffff
  for x in xs do
    v := v ^^^ x.toUInt32
    for _ in [0:8] do
      v := (v >>> 1) ^^^ (if v &&& 1 == 1 then 0xedb88320 else 0)
  return v ^^^ 0xffffffff

def hex (n : UInt32) : String :=
  String.ofList ((List.range 8).reverse.map fun i =>
    "0123456789abcdef".toList[n.toNat / 16^i % 16]?.getD '0')

def bases (r : Rec) := if r.seq == "*" then [] else r.seq.toUpper.toList
def quals (r : Rec) : List UInt8 :=
  if r.qual == "*" then List.replicate r.len 255 else (bytes r.qual).map (· - 33)

-- Store two four-bit symbols per byte; a final unpaired symbol occupies the high half.
def packed (r : Rec) : List UInt8 := Id.run do
  let mut hi := none
  let mut acc := []
  for c in bases r do
    let n := min 15 ("=ACMGRSVTWYHKDBN".toList.idxOf c)
    match hi with
    | none => hi := some (16*n)
    | some h =>
      acc := (h+n).toUInt8 :: acc
      hi := none
  if let some h := hi then acc := h.toUInt8 :: acc
  return acc.reverse

abbrev Reads := List Rec

def checksum (rs : Reads) (f : Rec → List UInt8) :=
  hex (rs.foldl (fun a r => a + crc32 (f r)) 0)

def heading (k label : String) (cols := "") :=
  "# " ++ label ++ ". Use `grep ^" ++ k ++ " | cut -f 2-` to extract this part." ++
    if cols.isEmpty then "" else " The columns are: " ++ cols

def rate (n d : Nat) : String := Id.run do
  if d == 0 || n == 0 then return "0.000000e+00"
  let mut a := n
  let mut b := d
  let mut e : Int := 0
  for _ in [0:(toString d).length] do
    if a >= b then break
    a := 10*a
    e := e-1
  for _ in [0:(toString n).length] do
    if a < 10*b then break
    b := 10*b
    e := e+1
  let mut m := frac a b 6
  if m == "10.000000" then
    m := "1.000000"
    e := e+1
  return m ++ (if e < 0 then "e-" else "e+") ++ pad 2 (toString e.natAbs)

def maxLen (rs : Reads) := rs.foldl (fun m r => max m r.len) 0
def total (rs : Reads) := (rs.map Rec.len).sum
def count (rs : Reads) (mask : Nat) := rs.countP (·.has mask)

def sorted (refs : Strs) (rs : Reads) : Bool := Id.run do
  let mut prev := (0,0)
  for r in rs do
    let i := refs.idxOf r.ref
    if i < prev.1 || (i == prev.1 && r.pos < prev.2) then return false
    prev := (i,r.pos)
  return true

def sn (k : String) (n : Nat) (comment := "") :=
  "SN\t" ++ k ++ ":\t" ++ toString n ++ (if comment == "" then "" else "\t# " ++ comment)

def bothMapped (r : Rec) := r.has 1 && !r.has 12
def otherChr (r : Rec) := r.mate != "=" && r.mate != r.ref
def orient (r : Rec) :=
  if r.has 16 == r.has 32 then 2
  else if r.has 16 == (r.pos > r.mpos) then 0 else 1

def histogram (k : String) (xs : List Nat) : Strs :=
  (xs.eraseDups.mergeSort).map fun n => tabs [k,toString n,toString (xs.count n)]

def summary (allReads rs first last mapped pairs : Reads) (filtered : Nat) (isSorted : Bool) : Strs :=
  let nm := (mapped.map fun r => nat (r.tag "NM")).sum
  let m := (mapped.map fun r => cigarLen r.cigar "MI=X").sum
  let qual := (rs.map fun r => ((quals r).map UInt8.toNat).sum).sum
  let sizes := pairs.map (·.tlen.natAbs)
  let n := sizes.length
  let t := sizes.sum
  let sd := Nat.sqrt (((sizes.map (· ^ 2)).sum * n - t*t) * 1000000)
  let dirs := pairs.map orient
  let clip := "ignores clipping"
  [heading "SN" "Summary Numbers",
   sn "raw total sequences" (rs.length + filtered) "excluding supplementary and secondary reads",
   sn "filtered sequences" filtered,
   sn "sequences" rs.length,
   sn "is sorted" isSorted.toNat "sorted by coordinate",
   sn "1st fragments" first.length,
   sn "last fragments" last.length,
   sn "reads mapped" mapped.length,
   sn "reads mapped and paired" (mapped.countP bothMapped) "paired-end technology bit set + both mates mapped",
   sn "reads unmapped" (count rs 4),
   sn "reads properly paired" (count rs 2) "proper-pair bit set",
   sn "reads paired" (count rs 1) "paired-end technology bit set",
   sn "reads duplicated" (count rs 1024) "PCR or optical duplicate bit set",
   sn "reads MQ0" (mapped.countP (·.mq == 0)) "mapped and MQ=0",
   sn "reads QC failed" (count rs 512),
   sn "non-primary alignments" (count allReads 256),
   sn "supplementary alignments" (count allReads 2048),
   sn "total length" (total rs) clip,
   sn "total first fragment length" (total first) clip,
   sn "total last fragment length" (total last) clip,
   sn "bases mapped" (total mapped) clip,
   sn "bases mapped (cigar)" m "more accurate",
   sn "bases trimmed" 0,
   sn "bases duplicated" (total (rs.filter (·.has 1024))),
   sn "mismatches" nm "from NM fields",
   "SN\terror rate:\t" ++ rate nm m ++ "\t# mismatches / bases mapped (cigar)",
   sn "average length" (total rs / rs.length),
   sn "average first fragment length" (total first / first.length),
   sn "average last fragment length" (total last / last.length),
   sn "maximum length" (maxLen rs),
   sn "maximum first fragment length" (maxLen first),
   sn "maximum last fragment length" (maxLen last),
   "SN\taverage quality:\t" ++ frac qual (max 1 (total rs)) 1,
   "SN\tinsert size average:\t" ++ frac t (max 1 n) 1,
   "SN\tinsert size standard deviation:\t" ++ frac sd (max 1 n * 1000) 1,
   sn "inward oriented pairs" (dirs.count 0),
   sn "outward oriented pairs" (dirs.count 1),
   sn "pairs with other orientation" (dirs.count 2),
   sn "pairs on different chromosomes" (mapped.countP (fun r => bothMapped r && otherChr r) / 2),
   "SN\tpercentage of properly paired reads (%):\t" ++ frac (100 * count rs 2) (max 1 rs.length) 1]

def row (k : String) (ns : List Nat) := tabs (k :: ns.map toString)

def cycles {α : Type} (rs : Reads) (f : Rec → List α) : List (List α) := Id.run do
  let mut cols := Array.replicate (maxLen rs) []
  for r in rs do
    let xs := f r
    for x in (if r.has 16 then xs.reverse else xs), i in [:xs.length] do
      cols := cols.modify i (x :: ·)
  return cols.toList

def qualities (rs : Reads) (k label : String) (qmax : Nat) : Strs :=
  [heading k (label ++ " Fragment Qualities"),
   "# Columns correspond to qualities and rows to cycles. First column is the cycle number."] ++
  (cycles rs quals).zipIdx.map fun (xs,i) =>
    row k ((i+1) :: (List.range (qmax+1)).map fun q => xs.count q.toUInt8)

def ngc (r : Rec) := (bases r).countP (fun c => c == 'G' || c == 'C')

-- A read contributes over the half-open range corresponding to one
-- unit of GC count. Emit a row at each change in the running total.
def gc (rs : Reads) (k label : String) : Strs := Id.run do
  let mut bins := Array.replicate 200 0
  for r in rs do
    let n := ngc r
    for i in [199*n/r.len : min 199 (199*(n+1)/r.len)] do
      bins := bins.modify i (·+1)
  let mut j := 0
  let mut out := []
  for i in [1:200] do
    let count := bins[j]?.getD 0
    if bins[i]? != some count then
      out := tabs [k, frac ((i+j)*100) 398 2,toString count] :: out
      j := i
  return heading k ("GC Content of " ++ label ++ " fragments") :: out.reverse

def gcDepth (rs : Reads) : Strs := Id.run do
  let refs := (rs.map Rec.ref).eraseDups
  let zero := "\t0.000\t0.000\t0.000\t0.000\t0.000"
  if let [a,b] := refs then
    let reads := rs.filter (·.ref == b)
    let g := (reads.map (fun r => ngc r * 1000000 / r.len)).sum
    if g != 0 && rs.any (fun r => r.ref == a && ngc r > 0) then
      let d := frac (reads.length * total rs) (rs.length * 20000) 3
      return ["GCD\t0.0\t66.667" ++ zero,
        tabs (["GCD",frac g 1000000 1,"100.000"] ++ List.replicate 5 d)]
  return ["GCD\t0.0\t100.000" ++ zero]

def acgt := "ACGT".toList

def composition (rs : Reads) (k label : String) (oriented := false) : Strs :=
  let desc := "cycle; A,C,G,T base counts as a percentage of all A/C/G/T bases [%]"
  let extra := "; and N and O counts as a percentage of all A/C/G/T bases [%]"
  let cols := cycles rs fun r =>
    if oriented && r.has 16 then (revComp r.seq).toList.reverse else bases r
  heading k ("ACGT content per cycle" ++ label) (desc ++ if oriented then "" else extra) ::
    cols.zipIdx.filterMap fun (xs,i) =>
      let counts := acgt.map (xs.count ·)
      let d := counts.sum
      let n := xs.count 'N'
      let ns := if oriented then counts else counts ++ [n,xs.length - d - n]
      if d == 0 then none else some (tabs (k :: toString (i+1) :: ns.map (fun v => frac (100*v) d 2)))

def fragments (rs : Reads) (p label : String) : Strs :=
  let xs := rs.flatMap bases
  composition rs (p ++ "BC") (" for " ++ label ++ " fragments") ++
  [heading (p ++ "TC") ("ACGT raw counters for " ++ label ++ " fragments") "A,C,G,T,N base counters",
   row (p ++ "TC") ("ACGTN".toList.map (xs.count ·))]

def inserts (ps : Reads) (sparse : Bool) : Strs :=
  let sizes := ps.map (·.tlen.natAbs)
  let bins := if sparse || ps.isEmpty then sizes.eraseDups.mergeSort else List.range (1 + sizes.foldl max 0)
  heading "IS" "Insert sizes" "insert size, pairs total, inward oriented pairs, outward oriented pairs, other pairs" ::
    bins.map fun n =>
      let dirs := (ps.filter (·.tlen.natAbs == n)).map orient
      row "IS" [n,dirs.length,dirs.count 0,dirs.count 1,dirs.count 2]

-- Use sorted interval endpoints rather than allocating space for every reference position.
def distributions (rs : Reads) : Strs := Id.run do
  let mut events : List (String × Nat × Bool) := []
  let mut indels : List (Nat × Nat × Bool × Bool) := []
  for r in rs do
    let mut p := r.pos
    let mut i := 0
    for (n,op) in cigarOps r.cigar do
      if "M=X".contains op then
        events := (r.ref,p,true) :: (r.ref,p+n,false) :: events
      if op == 'I' || op == 'D' then
        let c := if r.has 16 then r.len - i - (if op == 'I' then n else 0) else i
        indels := (n,if op == 'I' then c+1 else c,op == 'I',r.has 128) :: indels
      if "MDN=X".contains op then p := p+n
      if "MIS=X".contains op then i := i+n
  let mut cov := Array.replicate 1001 0
  let mut d := 0
  let mut prev := 0
  for (_,p,start) in events.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1)) do
    if d > 0 then cov := cov.modify (min d 1000) (· + (p-prev))
    d := if start then d+1 else d-1
    prev := p
  let mut rows := [heading "ID" "Indel distribution" "length, number of insertions, number of deletions"]
  for n in (indels.map Prod.fst).eraseDups.mergeSort do
    let hits := indels.filter (·.1 == n)
    rows := row "ID" [n,hits.countP (·.2.2.1),hits.countP (!·.2.2.1)] :: rows
  rows := heading "IC" "Indels per cycle" "cycle, number of insertions (fwd), .. (rev) , number of deletions (fwd), .. (rev)" :: rows
  for i in (indels.map (·.2.1)).eraseDups.mergeSort do
    let hits := (indels.filter (·.2.1 == i)).map (·.2.2)
    rows := row "IC" [i,hits.count (true,false),hits.count (true,true),hits.count (false,false),hits.count (false,true)] :: rows
  rows := heading "COV" "Coverage distribution" :: rows
  for n in cov, i in [:cov.size] do
    if n > 0 then
      let v := toString i
      rows := row ("COV\t[" ++ v ++ "-" ++ v ++ "]") [i,n] :: rows
  return rows.reverse

def report (c : Ctx) (o : Opts) (s : Sam) : Strs :=
  let req := (flag? (o.get "f")).getD 0
  let skip := (flag? (o.get "F")).getD 0 ||| (if o.has "d" then 1024 else 0)
  let keep := s.reads.filter fun r =>
    !r.has skip && r.flag &&& req == req && (!o.has "l" || r.len == o.num "l")
  let rs := keep.filter (!·.has 2304)
  let mapped := rs.filter (!·.has 4)
  let first := rs.filter (!·.has 128)
  let last := rs.filter (·.has 128)
  let pairs := first.filter fun r => bothMapped r && !otherChr r && r.tlen.natAbs <= o.num "i" 8000
  let isSorted := sorted (s.refs.map Prod.fst) mapped
  let qmax := rs.foldl (fun m r => (quals r).foldl (fun a q => max a q.toNat) m) 1
  ["# This file was produced by samtools stats (5855b7e+htslib-1.23.1) and can be plotted using plot-bamstats",
   "# This file contains statistics for all reads.",
   "# The command line was:  " ++ String.intercalate " " (c.cmd :: c.args),
   "# CHK, Checksum\t[2]Read Names\t[3]Sequences\t[4]Qualities",
   "# CHK, CRC32 of reads which passed filtering followed by addition (32bit overflow)",
   tabs ["CHK",checksum rs (bytes ·.name),checksum rs packed,checksum rs quals]] ++
  summary keep rs first last mapped pairs (s.reads.length - keep.length) isSorted ++
  qualities first "FFQ" "First" qmax ++ qualities last "LFQ" "Last" qmax ++
  gc first "GCF" "first" ++ gc last "GCL" "last" ++
  composition rs "GCC" "" ++ composition rs "GCT" ", read oriented" true ++
  fragments first "F" "first" ++ fragments last "L" "last" ++
  inserts pairs (o.has "x") ++
  [heading "RL" "Read lengths" "read length, count"] ++ histogram "RL" (rs.map (fun r => r.len + cigarLen r.cigar "H")) ++
  [heading "FRL" "Read lengths - first fragments" "read length, count"] ++ histogram "FRL" (first.map (fun r => r.len + cigarLen r.cigar "H")) ++
  [heading "LRL" "Read lengths - last fragments" "read length, count"] ++ histogram "LRL" (last.map (fun r => r.len + cigarLen r.cigar "H")) ++
  [heading "MAPQ" "Mapping qualities for reads !(UNMAP|SECOND|SUPPL|QCFAIL|DUP)" "mapq, count"] ++
  histogram "MAPQ" ((mapped.filter (!·.has 1536)).map Rec.mq) ++
  distributions mapped ++
  [heading "GCD" "GC-depth" "GC%, unique sequence percentiles, 10th, 25th, 50th, 75th and 90th depth percentile"] ++
  (if isSorted && !mapped.isEmpty then gcDepth mapped else [])

def run (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let o := parse c.args "cfFiIlmPqrStg@" ["GC-depth","ref-stats-chunk","input-fmt-option","reference","verbosity"]
    [("required-flag","f"),("filtering-flag","F"),("read-length","l"),("remove-dups","d"),
     ("sparse","x"),("threads","@"),("id","I"),("coverage","c"),("insert-size","i")]
  let p := o.file
  if !c.exists p then
    return fail (openErr p ++ "samtools stats: failed to open \"" ++ p ++ "\": No such file or directory\n")
  let s := loadSam p
  if s.header.isEmpty && s.reads.isEmpty then
    return fail (s.warn ++ "samtools stats: failed to read header for \"" ++ p ++ "\"\n")
  if s.bad != 0 then return fail (s.warn ++ "Failure while decoding file\n") 254
  return { out := unlines (report c o s), err := s.warn }

end Aln.Stats
