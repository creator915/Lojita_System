import Bed.Types
import Std.Data.TreeMap.Basic
namespace Bed.Stats
open Bed.Types

private def tabRow (fields : List String) : String := String.intercalate "\t" fields

private def copies (n : Nat) (ch : Char) : String := String.ofList (List.replicate n ch)

private def zpad (s : String) (width : Nat) : String :=
  copies (width - s.length) '0' ++ s

private def roundQuot (n d : Nat) : Nat :=
  let q := n / d
  let r := (n % d) * 2
  if r > d || (r == d && q % 2 == 1) then q + 1 else q

private def placeDecimal (digits : Nat) (decimalPlaces : Nat) : String :=
  if decimalPlaces == 0 then toString digits else
  let power := 10 ^ decimalPlaces
  toString (digits / power) ++ "." ++ zpad (toString (digits % power)) decimalPlaces

private def fixedRatio (n d decimalPlaces : Nat) : String :=
  if d == 0 then (if n == 0 then "-nan" else "inf")
  else placeDecimal (roundQuot (n * 10 ^ decimalPlaces) d) decimalPlaces

private def trimFrac (s : String) : String :=
  if !s.contains '.' then s else
  let tail := s.toList.reverse.dropWhile (· == '0')
  String.ofList ((if tail.head? == some '.' then tail.drop 1 else tail).reverse)

private def decimalExponent (n d : Nat) : Int :=
  let k := Int.ofNat (toString n).length - Int.ofNat (toString d).length
  if n * 10 ^ (-k).toNat < d * 10 ^ k.toNat then k-1 else k

private def generalRatio (n d : Nat) (precision : Nat := 6) : String :=
  if d == 0 then (if n == 0 then "-nan" else "inf")
  else if n == 0 then "0" else
  let prec := max 1 precision
  let e := decimalExponent n d
  let shift := Int.ofNat (prec-1) - e
  let sig := roundQuot (n * 10 ^ shift.toNat) (d * 10 ^ (-shift).toNat)
  let carry := sig ≥ 10 ^ prec
  let k := if carry then e + 1 else e
  let digits := if carry then sig / 10 else sig
  if k < -4 || k ≥ Int.ofNat prec then
    trimFrac (placeDecimal digits (prec-1)) ++ "e" ++ (if k < 0 then "-" else "+") ++
      zpad (toString k.natAbs) 2
  else trimFrac (placeDecimal digits (Int.ofNat (prec-1) - k).toNat)

private abbrev Span := Nat × Nat

private def spanWidth (s : Span) : Nat := s.2 - s.1

private def spanOverlap (a b : Span) : Nat := min a.2 b.2 - max a.1 b.1

-- Sorted by the left endpoint; touching intervals denote one continuous region.
private def coalesce (xs : List Span) : List Span :=
  let sorted := xs.mergeSort (fun a b => a.1 ≤ b.1)
  (sorted.foldl (fun acc (s : Span) =>
    if s.1 ≥ s.2 then acc else
    match acc with
    | h :: t => if s.1 ≤ h.2 then (h.1, max h.2 s.2) :: t else s :: acc
    | [] => [s]) ([] : List Span)).reverse

private structure DepthRun where
  lo : Nat
  hi : Nat
  depth : Nat
  deriving Inhabited

private def addDepthRun (seen : List DepthRun) (lo hi depth : Nat) : List DepthRun :=
  if hi ≤ lo then seen else
    match seen with
    | h :: t => if h.hi == lo && h.depth == depth then {h with hi := hi} :: t
                else ⟨lo,hi,depth⟩ :: seen
    | [] => [⟨lo,hi,depth⟩]

-- Cost depends on the number of endpoints, not the genome length.
private def depthRuns (len : Nat) (spans : List Span) : List DepthRun := Id.run do
  let es : List (Nat × Int) := spans.flatMap fun s =>
    let l := min len s.1
    let h := min len s.2
    if l < h then [(l,1),(h,-1)] else []
  let mut pos := 0
  let mut d : Int := 0
  let mut runs := []
  for (p,delta) in es.mergeSort (fun a b => a.1 ≤ b.1) do
    runs := addDepthRun runs pos p d.toNat
    pos := p
    d := d + delta
  return (addDepthRun runs pos len d.toNat).reverse

private abbrev Hist := Std.TreeMap Nat Nat

private def incr (hist : Hist) (bin count : Nat) : Hist :=
  hist.insert bin (hist.getD bin 0 + count)

private def histRows (chrom : String) (len : Nat) (bins : Hist) : List String :=
  bins.toList.map fun (depth,count) =>
    tabRow [chrom,toString depth,toString count,toString len,generalRatio count len]

private def chooseCount (n k : Nat) : Nat := Id.run do
  if k > n then return 0
  let k := min k (n-k)
  let mut count := 1
  for i in [:k] do
    count := count * (n-i) / (i+1)
  return count

-- Fixed margins of a 2x2 table give a hypergeometric law. Iterating ratios
-- of adjacent binomial coefficients shares one exact integer denominator.
private def fisherTails (a b c d : Nat) : Nat × Nat × Nat × Nat := Id.run do
  let n₁ := a+b
  let n₂ := c+d
  let k := a+c
  let lo := k - n₂
  let hi := min k n₁
  let obs := chooseCount n₁ a * chooseCount n₂ c
  let mut w := chooseCount n₁ lo * chooseCount n₂ (k-lo)
  let mut denom := 0
  let mut left := 0
  let mut right := 0
  let mut both := 0
  for i in [lo:hi+1] do
    if i ≤ a then left := left + w
    if a ≤ i then right := right + w
    if w ≤ obs then both := both + w
    denom := denom + w
    w := w * (n₁-i) * (k-i) / ((i+1) * (n₂-(k-i)+1))
  return (left,right,both,denom)


private abbrev Checked := Except Res

private def usage (message : String) : Res := {err := message, code := 2}

private def checkedRecords (c : Ctx) (path : String) : Checked (List Rec) := do
  let mut rs := []
  let f := if vcfInput (c.file path) then vcfLine else parseRec
  for l in dataLines (c.file path) do
    let some r := f l | throw (fail ("Error: unable to open file or unable to determine types for file " ++ path ++
      "\n\n- Please ensure that your file is TAB delimited (e.g., cat -t FILE).\n" ++
      "- Also ensure that your file has integer chromosome coordinates in the\n" ++
      "  expected columns (e.g., cols 2 and 3 for BED).\n"))
    if r.start < 0 || r.stop < r.start then
      throw (fail ("Error: Invalid record in file " ++ path ++ ". Record is \n" ++ l ++ "\n"))
    rs := r :: rs
  return rs.reverse

private structure Layout where
  rows : List (String × Nat)
  sizes : Std.TreeMap String Nat
  ranks : Std.TreeMap String Nat
  path : String

private def readLayout (c : Ctx) : Checked Layout := do
  let path := c.val "-g"
  if path.isEmpty then
    throw (usage "\n***** ERROR: The genome file (-g) must be specified. *****\n")
  let mut rows := []
  let mut sizes : Std.TreeMap String Nat := {}
  let mut ranks : Std.TreeMap String Nat := {}
  for (chr,n) in c.genome do
    if n <= 0 then
      throw (fail ("Error: " ++ chr ++ " has length equal to 0. Each chromosome must have non-zero length. Exiting.\n"))
    if !sizes.contains chr then
      ranks := ranks.insert chr sizes.size
      rows := (chr,n.toNat) :: rows
    sizes := sizes.insert chr n.toNat
  if rows.isEmpty then
    throw (fail ("Error: The genome file " ++ path ++
      " has no valid entries (are you sure it's a 2-column bedtools genome file). Exiting.\n"))
  return ⟨rows.reverse,sizes,ranks,path⟩

private def noChrom (g : Layout) (chr : String) : Res :=
  fail ("Error: requested chromosome " ++ chr ++ " does not exist in the genome file " ++ g.path ++ ". Exiting.\n")

private def outOfOrder (path : String) (row : Rec) : Res :=
  fail ("Error: Sorted input specified, but the file " ++ path ++ " has the following out of order record\n" ++ row.text ++ "\n")

private def sortedInput (xs : List Rec) (path : String) (layout : Option Layout)
    (coverage : Bool := false) : Checked Unit := do
  let mut seen : Std.TreeMap String Nat := {}
  let mut prev : Option String := none
  let mut rank := 0
  let mut pos : Int := 0
  for r in xs do
    if prev == some r.chrom then
      if !coverage && r.start < pos then throw (outOfOrder path r)
    else
      if let some g := layout then
        let some k := g.ranks.get? r.chrom | throw (noChrom g r.chrom)
        if !coverage && k < rank then
          throw (fail ("Error: Sorted input specified, but the file " ++ path ++
            " has the following record with a different sort order than the genomeFile " ++ g.path ++ "\n" ++ r.text ++ "\n"))
        rank := k
      if seen.contains r.chrom then
        if coverage then
          throw (fail ("Input error: Chromosome " ++ r.chrom ++ " found in non-sequential lines. This suggests that the input file is not sorted correctly.\n"))
        else throw (outOfOrder path r)
      seen := seen.insert r.chrom rank
      prev := some r.chrom
    pos := r.start

private def chromOrder (xs : List Rec) : List String := Id.run do
  let mut cs := []
  for r in xs do
    if cs.head? != some r.chrom then cs := r.chrom :: cs
  return cs.reverse

private def consistentOrder (as_ bs : List Rec) (bpath : String) : Checked Unit := do
  let mut ranks : Std.TreeMap String Nat := {}
  for s in chromOrder as_ do ranks := ranks.insert s ranks.size
  let mut last := 0
  for b in bs do
    if let some k := ranks.get? b.chrom then
      if k < last then
        throw (fail ("ERROR: chromosome sort ordering for file " ++ bpath ++
          " is inconsistent with other files. Record was:\n" ++ b.text ++ "\n"))
      last := k

private def byChrom (xs : List Rec) : Std.TreeMap String (List Rec) :=
  xs.reverse.foldl (fun m r => m.insert r.chrom (r :: m.getD r.chrom []))
    ({} : Std.TreeMap String (List Rec))

private def recordSpan (r : Rec) : Span :=
  if r.start == r.stop then ((r.start - 1).toNat, (r.stop + 1).toNat)
  else (r.start.toNat,r.stop.toNat)

-- BED12 block coordinates are relative to the feature's start.
private def blocks (r : Rec) (split : Bool) : List Span :=
  if split && r.kind == "bed" && r.fields.length >= 12 then
    let sizes := (atS r.fields 10).splitOn ","
    let offsets := (atS r.fields 11).splitOn ","
    ((sizes.zip offsets).take (num (atS r.fields 9))).filterMap fun (w,o) => do
      let n ← w.toNat?
      let offset ← o.toNat?
      let start := r.start.toNat + offset
      if n > 0 then some (start,start+n) else none
  else [recordSpan r]

private structure SizeStats where
  count : Nat := 0
  bases : Nat := 0
  shortest : Nat := 0
  longest : Nat := 0
  deriving Inhabited

private def sizeStats (xs : List Rec) : SizeStats :=
  xs.foldl (fun s r =>
    let n := r.width.toNat
    ⟨s.count+1, s.bases+n, if s.count == 0 then n else min s.shortest n, max s.longest n⟩) {}

private def rangeStats (s : SizeStats) : List String :=
  if s.count == 0 then ["-1","-1","-1"] else
  [toString s.shortest,toString s.longest,fixedRatio s.bases s.count 9]

private def summaryCmd (c : Ctx) : Checked Res := do
  let g ← readLayout c
  let rs ← checkedRecords c (c.val "-i" "stdin")
  let groups := byChrom rs
  let total := sizeStats rs
  let length := g.rows.foldl (fun k s => k+s.2) 0
  let head := "chrom\tchrom_length\tnum_ivls\ttotal_ivl_bp\tchrom_frac_genome\tfrac_all_ivls\tfrac_all_bp\tmin\tmax\tmean"
  let row := fun (chr : String) (n : Nat) (s : SizeStats) =>
    let fractions := if s.count == 0 then ["0.000000000","0.000000000"] else
      [fixedRatio s.count total.count 9,fixedRatio s.bases total.bases 9]
    tab ([chr,toString n,toString s.count,toString s.bases,fixedRatio n length 9] ++ fractions ++
      rangeStats s) ++ (if s.count == 0 then "" else "\t")
  for r in rs do
    if !g.sizes.contains r.chrom then throw (noChrom g r.chrom)
  let rows := g.rows.map fun (chr,n) => row chr n (sizeStats (groups.getD chr []))
  let tailRow := tab (["all",toString length,toString total.count,toString total.bases,"1.0","1.0","1.0"] ++ rangeStats total)
  return ok (lines (head :: rows ++ [tailRow]))

private def covSpans (c : Ctx) (xs : List Rec) : List Span :=
  let strand := c.val "-strand"
  let five := c.has "-5"
  let three := c.has "-3"
  let split := c.has "-split"
  xs.flatMap fun r =>
    if !strand.isEmpty && r.strand != strand then [] else
    if five || three then
      let s := recordSpan r
      if five != (r.strand == "-") then [(s.1,min s.2 (s.1+1))]
      else [(s.2-1,s.2)]
    else blocks r split

private def genomecovCmd (c : Ctx) : Checked Res := do
  if c.has "-ibam" then throw (fail "Error: genomecov BAM input requires an alignment reader.\n")
  let g ← readLayout c
  let path := c.val "-i" "stdin"
  let rs ← checkedRecords c path
  let strand := c.val "-strand"
  if c.has "-strand" && strand != "-" && strand != "+" then
    throw (usage "\n*****ERROR: The strand specified must be + or -. *****\n")
  if c.has "-5" && c.has "-3" then
    throw (usage "\n*****ERROR: Cannot use both -5 and -3. *****\n")
  let bg := c.has "-bg" || c.has "-bga"
  let d := c.has "-d" || c.has "-dz"
  if bg && d then throw (usage "\n*****ERROR: Use -d OR -bg, not both. *****\n")
  if c.has "-scale" && !bg && !d then throw (usage "\n*****ERROR: Using -scale requires the use of -bg or -d. *****\n")
  if c.has "-trackline" && !bg then throw (usage "\n*****ERROR: -trackline requires bedGraph output (-bg or -bga). *****\n")
  sortedInput rs path (some g) true
  let grouped := byChrom rs
  let order := chromOrder rs ++ (g.rows.map Prod.fst).filter (!grouped.contains ·)
  let mut rev := []
  if c.has "-trackline" then
    let opts := c.val "-trackopts"
    rev := ["track type=bedGraph" ++ (if opts.isEmpty then "" else " " ++ opts)]
  let mut genomeHist : Hist := {}
  let mut totalLen := 0
  let cap := c.has "-max"
  let lim := num (c.val "-max")
  let scale := decimal (c.val "-scale" "1")
  let showDepth := fun (depth : Nat) => if scale == 1 then toString depth else fmt (Float.ofNat depth * scale)
  let inclZero := c.has "-bga" || c.has "-d"
  let ord := if c.has "-dz" then 0 else 1
  for chr in order do
    let len := g.sizes.getD chr 0
    let runs := depthRuns len (covSpans c (grouped.getD chr []))
    let mut hist : Hist := {}
    for s in runs do
      if bg || d then
        if inclZero || s.depth != 0 then
          let val := showDepth (if cap && bg then min s.depth lim else s.depth)
          if bg then rev := tab [chr,toString s.lo,toString s.hi,val] :: rev
          else
            for i in [s.lo:s.hi] do
              rev := tab [chr,toString (i+ord),val] :: rev
      else
        let bin := if cap then min lim s.depth else s.depth
        hist := incr hist bin (s.hi - s.lo)
    if !bg && !d then
      for (k,v) in hist.toList do genomeHist := incr genomeHist k v
      rev := (histRows chr len hist).reverse ++ rev
      totalLen := totalLen + len
  if !bg && !d then rev := (histRows "genome" totalLen genomeHist).reverse ++ rev
  return ok (lines rev.reverse)

-- Lower bound in a monotone array. Every branch either terminates or drops
-- at least one position, so size+1 is a constructive upper bound on steps.
private def firstIndex {α : Type} (a : Array α) (p : α → Bool) : Nat :=
  let rec seek (fuel lo hi : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | k+1 => if lo >= hi then lo else
      let i := (lo+hi)/2
      match a[i]? with
      | none => lo
      | some x => if p x then seek k lo i else seek k (i+1) hi
  seek (a.size+1) 0 a.size

private def midpoint (r : Rec) := ((r.start+r.stop)/2).toNat

private def relative (bs : Array Nat) (q : Nat) : Option (Nat × Nat) := do
  let i := firstIndex bs (· >= q)
  let right ← bs[i]?
  if right == q then return (0,1)
  if i == 0 then none else
    let left ← bs[i-1]?
    return (min (right-q) (q-left),right-left)

private def reldistCmd (c : Ctx) : Checked Res := do
  if !c.has "-b" then throw (usage "\n*****ERROR: Need -b file. *****\n")
  let as_ ← checkedRecords c (c.val "-a" "stdin")
  let bs ← checkedRecords c (c.val "-b" "stdin")
  let mut mids : Std.TreeMap String (Array Nat) := {}
  for (chr,rs) in (byChrom bs).toList do
    mids := mids.insert chr ((rs.map midpoint).mergeSort (· ≤ ·)).toArray
  let detail := c.has "-detail"
  let mut rows := []
  let mut hist : Hist := {}
  let mut valid := 0
  for a in as_ do
    if let some (n,d) := relative (mids.getD a.chrom #[]) (midpoint a) then
      if detail then rows := (a.text ++ "\t" ++ fixedRatio n d 3) :: rows
      else
        valid := valid + 1
        hist := incr hist (n*100/d) 1
  if detail then return ok (lines rows.reverse)
  let bins := hist.toList.map fun (k,count) =>
    tab [placeDecimal k 2,toString count,toString valid,fixedRatio count valid 3]
  return ok (lines ("reldist\tcount\ttotal\tfraction" :: bins))

private structure Region where
  lo : Nat
  hi : Nat
  strand : String
  pieces : List Span
  width : Nat
  deriving Inhabited

private def feature (r : Rec) (split : Bool) : Region :=
  let ps := blocks r split
  let ps := if split then coalesce ps else ps
  let s := recordSpan r
  ⟨s.1,s.2,r.strand,ps,ps.foldl (fun n p => n + spanWidth p) 0⟩

private structure Rules where
  same : Bool
  opp : Bool
  onlyStrand : String
  split : Bool
  merge : Bool
  fracA : Float
  fracB : Float
  either : Bool

private def validStrand (s : String) : Bool := s == "+" || s == "-"

private def getRules (c : Ctx) : Checked Rules := do
  let s := c.has "-s"
  let specific := c.has "-S" && validStrand (c.val "-S")
  let specStrand := if specific && (c.cmd == "jaccard" || c.has "-m") then c.val "-S" else ""
  let op := c.has "-S" && !specific
  if s && c.has "-S" then throw (usage "\n***** ERROR: request either -s OR -S, not both. *****\n")
  let fa := decimal (c.val "-f" "1e-9")
  let fb := decimal (c.val "-F" "1e-9")
  if c.has "-f" && (fa <= 0 || fa > 1) then throw (usage "\n***** ERROR: -f must be in the range (0.0, 1.0]. *****\n")
  if c.has "-F" && (fb <= 0 || fb > 1) then throw (usage "\n***** ERROR: -F must be in the range (0.0, 1.0]. *****\n")
  if c.has "-r" && c.has "-F" then throw (usage "\n***** ERROR: -r must be used solely with -f. *****\n")
  if c.has "-e" && !c.has "-f" && c.has "-F" then
    throw (usage "\n***** ERROR: -e must be used with -f. *****\n")
  return ⟨s || specific,op,specStrand,c.has "-split",c.cmd == "jaccard" || c.has "-m",
    fa,if c.has "-r" then fa else fb,c.has "-e"⟩

private def mergedRegions (xs : List Region) (s : String) : List Region :=
  (coalesce (xs.flatMap Region.pieces)).map fun p => ⟨p.1,p.2,s,[p],spanWidth p⟩

private def splitMerged (rows : List Rec) : List Region := Id.run do
  let mut group : Option (Region × Bool) := none
  let mut done_ := []
  for r in rows do
    let b := feature r true
    if let some (a,bed12) := group then
      if b.lo <= a.hi then
        let h := max a.hi b.hi
        let outer := (a.lo,h)
        group := some (⟨a.lo,h,a.strand,if bed12 then [] else [outer],spanWidth outer⟩,bed12)
        continue
      done_ := a :: done_
    group := some (b, r.kind == "bed" && r.fields.length == 12)
  return (group.elim done_ (fun a => a.1 :: done_)).reverse

private def regions (rules : Rules) (xs : List Rec) : List Region :=
  let xs := xs.filter fun x => rules.onlyStrand.isEmpty || rules.onlyStrand == x.strand
  let mergeRows := fun (rows : List Rec) (s : String) =>
    if rules.split then splitMerged rows else mergedRegions (rows.map (feature · false)) s
  if !rules.merge then xs.map (feature · rules.split) else if rules.same || rules.opp then
    ["+","-"].flatMap fun s => mergeRows (xs.filter (·.strand == s)) s
  else mergeRows xs rules.onlyStrand

private def strandOK (same opp : Bool) (s t : String) : Bool :=
  if same then validStrand s && s == t
  else if opp then validStrand s && validStrand t && s != t
  else true

private def cuts (a b : Region) : List Span :=
  if b.hi <= a.lo || a.hi <= b.lo then [] else
  a.pieces.flatMap fun p => b.pieces.filterMap fun q =>
    let l := max p.1 q.1
    let h := min p.2 q.2
    if l < h then some (l,h) else none

-- The prefix maxima are monotone even for overlapping/nested DB features.
-- Their lower bound discards a prefix that cannot intersect the query.
private structure RIndex where
  sorted : Array Region := #[]
  maxima : Array Nat := #[]
  deriving Inhabited

private def indexRegions (rs : List Region) : RIndex := Id.run do
  let arr := (rs.mergeSort fun a b => a.lo <= b.lo).toArray
  let mut ends := #[]
  let mut last := 0
  for r in arr do
    last := max last r.hi
    ends := ends.push last
  return ⟨arr,ends⟩

private def visitCuts {α : Type} (idx : RIndex) (q : Region) (same opp : Bool) (init : α)
    (add : α → Region → List Span → α) : α := Id.run do
  let first := firstIndex idx.maxima (· > q.lo)
  let last := firstIndex idx.sorted (fun b => b.lo >= q.hi)
  let mut acc := init
  for i in [first:last] do
    let b := idx.sorted[i]!
    if strandOK same opp q.strand b.strand then
      let ps := cuts q b
      if !ps.isEmpty then acc := add acc b ps
  return acc

private def blockedStats (idx : RIndex) (rules : Rules) (a : Region) : Nat × Nat := Id.run do
  let first := firstIndex idx.maxima (· > a.lo)
  let last := firstIndex idx.sorted (fun b => b.lo >= a.hi)
  let mut denom := 0
  let mut hits := 0
  let mut total := 0
  let mut pieces := []
  for i in [first:last] do
    let b := idx.sorted[i]!
    if b.hi <= a.lo || !strandOK rules.same rules.opp a.strand b.strand then continue
    denom := denom + b.width
    let ps := cuts a b
    if ps.isEmpty then continue
    hits := hits+1
    for (l,r) in ps do
      total := total+(r-l)
      pieces := ((l:Int),(r:Int)) :: pieces
  let n := (Float.ofNat (blockMeasure pieces)).toFloat32
  return if n / (Float.ofNat a.width).toFloat32 >= rules.fracA.toFloat32 &&
      n / (Float.ofNat denom).toFloat32 >= rules.fracB.toFloat32 then (hits,total) else (0,0)

private structure PairStats where
  na : Nat := 0
  nb : Nat := 0
  bpA : Nat := 0
  bpB : Nat := 0
  hits : Nat := 0
  common : Nat := 0

private def pairStats (rules : Rules) (as_ bs : List Rec) : PairStats := Id.run do
  let mut idxs : Std.TreeMap String RIndex := {}
  let mut st : PairStats := {}
  for (chr,rs) in (byChrom bs).toList do
    let regs := regions rules rs
    st := {st with nb := st.nb+regs.length, bpB := regs.foldl (fun k b => k+b.width) st.bpB}
    idxs := idxs.insert chr (indexRegions regs)
  for (chr,rs) in (byChrom as_).toList do
    let idx := idxs.getD chr {}
    for a in regions rules rs do
      let (hits,common) := if rules.split then blockedStats idx rules a else visitCuts idx a rules.same rules.opp (0,0) fun (hits,common) b ps =>
        let n := ps.foldl (fun k p => k+spanWidth p) 0
        let aa := Float.ofNat n / Float.ofNat a.width >= rules.fracA
        let bb := Float.ofNat n / Float.ofNat b.width >= rules.fracB
        if (if rules.either then aa || bb else aa && bb) then (hits+1,common+n) else (hits,common)
      st := {st with na := st.na+1, bpA := st.bpA+a.width, hits := st.hits+hits, common := st.common+common}
  return st

private def loadPair (c : Ctx) (g : Option Layout) : Checked PairStats := do
  let rules ← getRules c
  let pa := c.val "-a" "stdin"
  let pb := c.val "-b"
  if pb.isEmpty then throw (usage "\n***** ERROR: No database file was given. *****\n")
  let as_ ← checkedRecords c pa
  let bs ← checkedRecords c pb
  sortedInput as_ pa g
  sortedInput bs pb g
  if g.isNone then consistentOrder as_ bs pb
  return pairStats rules as_ bs

private def jaccardCmd (c : Ctx) : Checked Res := do
  let g ← if c.has "-g" then some <$> readLayout c else pure none
  let st ← loadPair c g
  let unionLen := st.bpA + st.bpB - st.common
  return ok (lines ["intersection\tunion\tjaccard\tn_intersections",
    tab [toString st.common,toString unionLen,generalRatio st.common unionLen,toString st.hits]])

private def tableLine (label : String) (l r : Nat) : String :=
  let pad := fun (s : String) => s ++ copies (12 - s.length) ' '
  label ++ "| " ++ pad (toString l) ++ " | " ++ pad (toString r) ++ " |"


-- For wide margins, exact binomial coefficients can be much bigger than
-- the input. Normalize at a hypergeometric mode and recur outwards in both
-- directions; no factorials or huge products must pass through Float.
private def floatTails (a b c d : Nat) : List String := Id.run do
  let n := a+b
  let m := c+d
  let k := a+c
  let lo := k-m
  let hi := min n k
  let mode := max lo (min hi ((k+1)*(n+1)/(n+m+2)))
  let mut ws := (Array.replicate (hi-lo+1) (0 : Float)).setIfInBounds (mode-lo) 1
  let mut w : Float := 1
  for j in [:mode-lo] do
    let i := mode-j
    w := w * (Float.ofNat (i*(m-(k-i))) / Float.ofNat ((n-i+1)*(k-i+1)))
    ws := ws.setIfInBounds (i-1-lo) w
  w := 1
  for i in [mode:hi] do
    w := w * (Float.ofNat ((n-i)*(k-i)) / Float.ofNat ((i+1)*(m-(k-i)+1)))
    ws := ws.setIfInBounds (i+1-lo) w
  let obs := ws[a-lo]!
  let mut lower : Float := 0
  let mut upper : Float := 0
  let mut both : Float := 0
  let mut z : Float := 0
  for j in [:ws.size] do
    let wj := ws[j]!
    if j+lo <= a then lower := lower+wj
    if j+lo >= a then upper := upper+wj
    if wj <= obs * 1.00000001 then both := both+wj
    z := z+wj
  return [lower,upper,both].map (fun p => fmt (p/z) 5)

private def pValues (a b c d : Nat) : List String :=
  if a + min b c > 512 then floatTails a b c d else
    let (left,right,both,z) :=
      if b < c then fisherTails a c b d else fisherTails a b c d
    [left,right,both].map (fun p => generalRatio p z 5)

private def fisherCmd (c : Ctx) : Checked Res := do
  let g ← readLayout c
  let st ← loadPair c (some g)
  let mut length := g.rows.foldl (fun k row => k+row.2) 0
  if c.has "-exclude" then
    let excludes ← checkedRecords c (c.val "-exclude")
    for (_,rs) in (byChrom excludes).toList do
      length := length - (coalesce (rs.map recordSpan)).foldl (fun k p => k+spanWidth p) 0
  let n := max 1 st.na
  let m := max 1 st.nb
  let a := st.hits
  let b := st.na-a
  let cl := st.nb-a
  let estimate := length*n*m / (2*n*m + st.bpA*m + st.bpB*n)
  let total := max (a+b+cl) estimate
  let d := total-(a+b+cl)
  let line_ := "#_________________________________________"
  let hy := "# phyper(" ++ toString a ++ " - 1, " ++ toString st.na ++ ", " ++ toString total ++
    " - " ++ toString st.na ++ ", " ++ toString st.nb ++ ", lower.tail=F)"
  return ok (lines ["# Number of query intervals: " ++ toString st.na,
    "# Number of db intervals: " ++ toString st.nb, "# Number of overlaps: " ++ toString a,
    "# Number of possible intervals (estimated): " ++ toString total,hy,"# Contingency Table Of Counts",
    line_,"#           |  in -b       | not in -b    |",tableLine "#     in -a " a b,
    tableLine "# not in -a " cl d,line_,"# p-values for fisher's exact test","left\tright\ttwo-tail\tratio",
    tab (pValues a b cl d ++ [fixedRatio (a*d) (b*cl) 3])])

private def annotateCmd (c : Ctx) : Checked Res := do
  let files := c.vals "-files"
  let names := c.vals "-names"
  if files.isEmpty then throw (usage "\n*****ERROR: Need annotation files (-files). *****\n")
  if c.has "-names" && names.length != files.length then
    throw (usage "\n*****ERROR: The number of names must match the number of files. *****\n")
  let same := c.has "-s"
  let opp := c.has "-S"
  let both := c.has "-both"
  let counts := c.has "-counts"
  if same && opp then throw (usage "\n*****ERROR: Choose either -s or -S. *****\n")
  let qs ← checkedRecords c (c.val "-i" "stdin")
  let mut tracks := #[]
  for file in files do
    let mut index : Std.TreeMap String RIndex := {}
    for (chr,rs) in (byChrom (← checkedRecords c file)).toList do
      index := index.insert chr (indexRegions (rs.map (feature · false)))
    tracks := tracks.push index
  let mut rev := []
  if !names.isEmpty then
    let labels := if both then names.flatMap (fun s => [s ++ "_cnt",s ++ "_pct"]) else names
    let fields := ((qs.head?.map Rec.fields).getD []).length
    rev := ["#" ++ copies fields '\t' ++ tab labels]
  for q in qs do
    let a := feature q false
    let mut cols := []
    for idx in tracks do
      let (cnt,ps) := visitCuts (idx.getD q.chrom {}) a same opp (0,([] : List Span)) fun (cnt,ps) _ cut =>
        (cnt+1,if counts && !both then [] else cut ++ ps)
      if counts || both then cols := toString cnt :: cols
      if both || !counts then
        let bases := (coalesce ps).foldl (fun k p => k + spanWidth p) 0
        cols := fixedRatio bases a.width 6 :: cols
    rev := (q.text ++ "\t" ++ tab cols.reverse) :: rev
  return ok (lines rev.reverse)

private structure Event where
  pos : Nat
  track : Nat
  value : Option String

private structure TrackRun where
  lo : Nat
  hi : Nat
  values : Array (Option String)
  deriving Inhabited

-- At a shared endpoint retire ends before installing starts: bedGraph
-- changes on a half-open boundary must not erase the newly-started value.
private def eventLE (a b : Event) : Bool :=
  a.pos < b.pos || (a.pos == b.pos && (a.value.isNone || b.value.isSome))

private def trackRuns (n length : Nat) (events : List Event) (empty : Bool) : Array TrackRun := Id.run do
  let mut pos := 0
  let mut active : Array (Option String) := Array.replicate n none
  let mut out := #[]
  for ev in events.mergeSort eventLE do
    if pos < ev.pos && (empty || active.any Option.isSome) then
      out := out.push ⟨pos,ev.pos,active⟩
    pos := ev.pos
    active := active.setIfInBounds ev.track ev.value
  if empty && pos < length then out := out.push ⟨pos,length,active⟩
  return out

private def subActive (s t : TrackRun) : Bool := Id.run do
  let mut strict := false
  for i in [:s.values.size] do
    let si := s.values[i]!.isSome
    let ti := t.values[i]!.isSome
    if si && !ti then return false
    if !si && ti then strict := true
  return strict

private def isPeak (xs : Array TrackRun) (i : Nat) : Bool :=
  let x := xs[i]!
  let behind := i > 0 && (xs[i-1]!).hi == x.lo && subActive x xs[i-1]!
  let ahead := (xs[i+1]?.any fun y => x.hi == y.lo && subActive x y)
  !behind && !ahead

private def trackRow (bedg : Bool) (chr filler : String) (names : Array String) (row : TrackRun) : String := Id.run do
  let coords := [chr,toString row.lo,toString row.hi]
  let vals := row.values.toList.map (·.getD filler)
  if bedg then return tab (coords ++ vals)
  let mut on := []
  for i in [:row.values.size] do
    if row.values[i]!.isSome then on := names[i]! :: on
  let label := if on.isEmpty then "none" else String.intercalate "," on.reverse
  return tab (coords ++ [toString on.length,label] ++ vals)

-- Chromosomes need not have lexical order (for example, chr2 before
-- chr10). Preserve each input's chromosome order, using lexical order
-- only to break ties between currently unconstrained chromosomes.
private def sweepOrder (orders : List (List String)) : Checked (List String) := do
  let mut degree : Std.TreeMap String Nat := {}
  let mut nexts : Std.TreeMap String (List String) := {}
  for order in orders do
    let mut prev : Option String := none
    for chrom in order do
      if !degree.contains chrom then degree := degree.insert chrom 0
      if let some prevChr := prev then
        nexts := nexts.insert prevChr (chrom :: nexts.getD prevChr [])
        degree := degree.insert chrom (degree.getD chrom 0 + 1)
      prev := some chrom
  let mut ready : Std.TreeMap String Unit := {}
  for (chr,d) in degree.toList do
    if d == 0 then ready := ready.insert chr ()
  let mut order := []
  for _ in [:degree.size] do
    let some (chr,_) := ready.minEntry?
      | throw (fail "ERROR: chromosome sort ordering is inconsistent among the input files.\n")
    ready := ready.erase chr
    order := chr :: order
    for nc in nexts.getD chr [] do
      let n := degree.getD nc 0 - 1
      degree := degree.insert nc n
      if n == 0 then ready := ready.insert nc ()
  return order.reverse

private def multiCmd (c : Ctx) (bedg : Bool) : Checked Res := do
  let paths := c.vals "-i"
  let names := c.vals "-names"
  let empty := c.has "-empty"
  if paths.isEmpty then throw (fail "Error: No input files were specified.\n")
  if paths.length == 1 then
    throw (fail ("Error: Only a single " ++ (if bedg then "BedGraph " else "") ++ "file was specified. Nothing to combine, exiting.\n"))
  if c.has "-names" && names.length != paths.length then
    throw (fail "Error: The number of file titles (-names) does not match the number of files (-i).\n")
  if empty && !c.has "-g" then
    throw (fail "Error: When using -empty, the genome (-g) file must be specified.\n")
  let layout ← if c.has "-g" then some <$> readLayout c else pure none
  let mut events : Std.TreeMap String (List Event) := {}
  let mut orders := []
  let mut ix := 0
  for path in paths do
    let rs ← checkedRecords c path
    sortedInput rs path none
    orders := chromOrder rs :: orders
    for (chr,records_) in (byChrom rs).toList do
      if empty then
        if let some g := layout then
          if !g.sizes.contains chr then throw (noChrom g chr)
      let mut es := events.getD chr []
      if bedg then
        let mut last := 0
        for r in records_ do
          let some v := r.fields[3]? | throw (fail ("Error: bedGraph file " ++ path ++ " requires four columns.\n"))
          let (lo,hi) := recordSpan r
          if lo < last then throw (fail ("Error: overlapping bedGraph entries in " ++ path ++ ".\n"))
          if lo < hi then
            es := ⟨lo,ix,some v⟩ :: ⟨hi,ix,none⟩ :: es
          last := hi
      else
        for (lo,hi) in coalesce (records_.map recordSpan) do
          es := ⟨lo,ix,some "1"⟩ :: ⟨hi,ix,none⟩ :: es
      events := events.insert chr es
    ix := ix + 1
  let mut out := []
  if c.has "-header" then
    let cols := if names.isEmpty && !bedg then paths else names
    out := [tab (["chrom","start","end"] ++ (if bedg then [] else ["num","list"]) ++ cols)]
  let labels := (if names.isEmpty then (List.range paths.length).map (fun i => toString (i+1)) else names).toArray
  let filler := if bedg then c.val "-filler" "0" else "0"
  let cluster := !bedg && c.has "-cluster"
  let chrs ← sweepOrder orders
  for chr in chrs do
    let len := (layout.map (fun g => g.sizes.getD chr 0)).getD 0
    let rs := trackRuns paths.length len (events.getD chr []) empty
    for i in [:rs.size] do
      if !cluster || isPeak rs i || (empty && i+1 == rs.size && rs[i]!.values.all Option.isNone) then
        out := trackRow bedg chr filler labels rs[i]! :: out
  return ok (lines out.reverse)

private structure Options where
  flags : List String := []
  one : List String := []
  many : List String := []

private def options (cmd : String) : Options :=
  let pairFlags := ["-s","-S","-r","-e","-split","-sorted","-nonamecheck","-nobuf","-header"]
  let pairVals := ["-a","-b","-f","-F","-g","-iobuf"]
  match cmd with
  | "genomecov" => ⟨["-bg","-bga","-d","-dz","-split","-5","-3","-trackline","-pc","-du","-ignoreD"],
      ["-i","-g","-ibam","-max","-scale","-strand","-trackopts","-fs"],[]⟩
  | "summary" => ⟨["-sorted","-nonamecheck","-nobuf","-header"],["-i","-g","-iobuf"],[]⟩
  | "jaccard" => ⟨pairFlags,pairVals,[]⟩
  | "fisher" => ⟨"-m" :: pairFlags,"-exclude" :: pairVals,[]⟩
  | "reldist" => ⟨["-detail"],["-a","-b"],[]⟩
  | "annotate" => ⟨["-s","-S","-counts","-both"],["-i"],["-files","-names"]⟩
  | "unionbedg" => ⟨["-empty","-header"],["-g","-filler"],["-i","-names"]⟩
  | "multiinter" => ⟨["-empty","-header","-cluster"],["-g","-filler"],["-i","-names"]⟩
  | _ => {}

private def cliError (cmd msg : String) : Res :=
  let lead := if ["jaccard","fisher","summary"].contains cmd then "\n***** ERROR: " else "\n*****ERROR: "
  usage (lead ++ msg ++ " *****\n")

-- Do not interpret a list of input names as switches. In particular '-' may
-- occur inside a filename list, and as the argument to -strand.
private def checkOptions (c : Ctx) : Checked Unit := do
  let opts := options c.cmd
  let args := if c.args.head? == some c.cmd then c.args.drop 1 else c.args
  let mut need : Option String := none
  let mut many : Option String := none
  let mut anyVal := false
  let mut optStrand := false
  let all := opts.flags ++ opts.one ++ opts.many
  for a in args do
    if let some k := need then
      if all.contains a then throw (cliError c.cmd ("Missing argument for " ++ k ++ "."))
      need := none
      continue
    if optStrand then
      optStrand := false
      if validStrand a then continue
    if let some k := many then
      if !a.startsWith "-" || a == "-" then
        anyVal := true
        continue
      if !anyVal then throw (cliError c.cmd ("Missing argument for " ++ k ++ "."))
      many := none
    if ["-h","--help","-help"].contains a then throw (usage "")
    if opts.flags.contains a then
      optStrand := ["jaccard","fisher"].contains c.cmd && a == "-S"
    else if opts.one.contains a then need := some a
    else if opts.many.contains a then
      many := some a
      anyVal := false
    else throw (cliError c.cmd ("Unrecognized parameter: " ++ a))
  if let some k := need then throw (cliError c.cmd ("Missing argument for " ++ k ++ "."))
  if let some k := many then
    if !anyVal then throw (cliError c.cmd ("Missing argument for " ++ k ++ "."))

private def dispatch (c : Ctx) : Checked Res := do
  checkOptions c
  match c.cmd with
  | "genomecov" => genomecovCmd c
  | "summary" => summaryCmd c
  | "reldist" => reldistCmd c
  | "jaccard" => jaccardCmd c
  | "fisher" => fisherCmd c
  | "annotate" => annotateCmd c
  | "unionbedg" => multiCmd c true
  | "multiinter" => multiCmd c false
  | _ => throw (fail ("Unknown stats command " ++ c.cmd ++ "\n"))

def run (c : Ctx) : Res :=
  match dispatch c with
  | .error r | .ok r => r

end Bed.Stats


