import Aln.Core
import Aln.Usage
import Std.Data.TreeMap.Basic
namespace Aln.Depth
open Aln.Core

private def options (c : Ctx) : Opts :=
  let common := [("output","o"), ("region","r"), ("min-read-len","l"), ("threads","@")]
  let args := ["input-fmt","input-fmt-option","reference","verbosity","excl-flags",
               "incl-flags","require-flags","remove-flags","ff","rf","min-depth"]
  if c.cmd == "coverage" then
    parse c.args "bqQldrow@" args (common ++ [("bam-list","b"),("min-MQ","q"),
      ("min-BQ","Q"),("depth","d"),("no-header","H"),("n-bins","w"),
      ("ascii","A"),("histogram","m"),("plot-depth","D")])
  else
    parse c.args "bfgGlqQdmor@" args (common ++ [("min-MQ","Q"),("min-BQ","q"),
      ("remove-flags","g"),("excl-flags","G"),("ff","G"),("rf","incl-flags")])

private structure Filters where
  exclude : Nat := 0x704
  includeAny : Nat := 0
  requireAll : Nat := 0
  mq : Nat
  bq : Nat
  minLen : Nat
  deletions : Bool
  overlap : Bool
  cap : Nat

private def filters (cov : Bool) (o : Opts) : Except String Filters := do
  let mut f : Filters := {
    mq := o.num (if cov then "q" else "Q")
    bq := o.num (if cov then "Q" else "q")
    minLen := o.num "l"
    deletions := !cov && o.has "J"
    overlap := !cov && o.has "s"
    cap := if cov then o.num "d" 1000000 else 0 }
  for (k,v) in o.opts do
    if !["g","G","ff","rf","incl-flags","excl-flags","require-flags"].contains k then continue
    let some n := flag? v | throw ("Couldn't parse the flags \"" ++ v ++ "\"")
    match k with
    | "g" => f := { f with exclude := f.exclude ^^^ (f.exclude &&& n) }
    | "G" => f := { f with exclude := f.exclude ||| n }
    | "ff" | "excl-flags" => f := { f with exclude := n }
    | "require-flags" => f := { f with requireAll := n }
    | _ => f := { f with includeAny := n }
  return f

private def accepts (cov : Bool) (f : Filters) (r : Rec) : Bool :=
  r.ref != "*" && r.pos > 0 && !r.has f.exclude &&
  (f.includeAny == 0 || r.has f.includeAny) && r.flag &&& f.requireAll == f.requireAll &&
  r.mq >= f.mq && (f.minLen == 0 || (if cov then r.len else cigarLen r.cigar "MI=X") >= f.minLen)

-- Coordinates are one-based, inclusive. Absence and present-at-zero
-- differ: a skip, deletion or filtered score may still occupy a row.
private structure Cell where
  depth : Nat := 0
  scores : Nat := 0
  deriving Inhabited

private abbrev Column := Std.TreeMap Nat Cell

private def addRecord (f : Filters) (cov : Bool) (r : Rec) (lo hi : Nat)
    (col : Column) : Column := Id.run do
  let qs := if f.bq == 0 && !cov || r.qual == "*" then #[] else r.qual.toList.toArray
  let mut col := col
  let mut p := r.pos
  let mut q := 0
  for (n,k) in cigarOps r.cigar do
    let aligned := "M=X".contains k
    if aligned || k == 'D' || k == 'N' then
      if aligned || !cov then
        for i in [max p lo : min (p+n) (hi+1)] do
          let old := col.getD i {}
          if f.cap > 0 && old.depth >= f.cap then continue
          let j := if aligned then q + (i-p) else q
          let score := (qs[j]?.map (fun c => c.toNat - 33)).getD 255
          let count := (aligned || (f.deletions && k == 'D')) && score >= f.bq
          if count then col := col.insert i ⟨old.depth+1, old.scores+score⟩
          else if !cov then col := col.insert i old
      p := p+n
    if aligned || k == 'I' || k == 'S' then q := q+n
  return col

private structure Stats where
  reads : Nat := 0
  mapScores : Nat := 0
  col : Column := {}

private def tally (f : Filters) (cov : Bool) (rs : List Rec) (ref : String)
    (lo hi : Nat) : Stats := Id.run do
  let mut col : Column := {}
  let mut mates : Std.TreeMap String Nat := {}
  let mut nr := 0
  let mut mq := 0
  for r in rs do
    if r.ref != ref || r.pos > hi || r.last < lo then continue
    nr := nr+1
    mq := mq+r.mq
    let mut start := lo
    if f.overlap && r.has 1 && !r.has 8 then
      if let some last := mates.get? r.name then
        start := max start (last+1)
        mates := mates.erase r.name
      else if r.mpos <= r.last && (r.mate == "=" || r.mate == ref) then
        mates := mates.insert r.name r.last
    col := addRecord f cov r start hi col
  return ⟨nr,mq,col⟩

private def merge (ss : List Stats) : Column := Id.run do
  let mut col : Column := {}
  for s in ss do
    for (i,v) in s.col do
      let old := col.getD i {}
      col := col.insert i ⟨old.depth+v.depth, old.scores+v.scores⟩
  return col

-- The table uses general decimal formatting: six significant digits
-- for coverage / depth and three for the two score means.
private def stripZeros (s : String) : String :=
  if !s.contains '.' then s
  else
    let t := String.ofList ((s.toList.reverse.dropWhile (· == '0')).reverse)
    if t.endsWith "." then take t (t.length-1) else t

private def general (a b : Nat) (prec := 6) : String := Id.run do
  if a == 0 || b == 0 then return "0"
  let mut e := Int.ofNat (toString a).length - Int.ofNat (toString b).length
  if a * 10^(-e).toNat < b * 10^e.toNat then e := e-1
  let mut m := frac (a*10^(-e).toNat) (b*10^e.toNat) (prec-1)
  if m.startsWith "10" then
    m := "1"
    e := e+1
  if e < -4 || e >= Int.ofNat prec then
    return stripZeros m ++ (if e < 0 then "e-" else "e+") ++ pad 2 (toString e.natAbs)
  return stripZeros (frac a b (Int.ofNat prec-1-e).toNat)

private def summary (ref : String) (lo hi threshold : Nat) (ss : List Stats) : String := Id.run do
  let mut covered := 0
  let mut total := 0
  let mut scores := 0
  for (_,v) in merge ss do
    if v.depth >= threshold then covered := covered+1
    total := total+v.depth
    scores := scores+v.scores
  let n := (ss.map (·.reads)).sum
  let len := hi+1-lo
  return tabs [ref,toString lo,toString hi,toString n,toString covered,
    general (100*covered) len, general total len, general scores total 3,
    general (ss.map (·.mapScores)).sum n 3]

private def units (n : Nat) : String :=
  if n < 1000 then toString n ++ "bp"
  else if n < 1000000 then stripZeros (frac n 1000 2) ++ "Kbp"
  else stripZeros (frac n 1000000 2) ++ "Mbp"

private def histogram (o : Opts) (ref : String) (lo hi : Nat) (ss : List Stats) : Strs := Id.run do
  let n := (ss.map (·.reads)).sum
  let len := hi+1-lo
  if n == 0 || len == 0 then return []
  let depth := o.has "D"
  let ascii := o.has "A"
  let num := max 1 (min 65536 (min len (o.num "w" 40)))
  let w := len/num
  let mut bins := Array.replicate num (0 : Nat)
  let mut covered := 0
  let mut total := 0
  let mut scores := 0
  for (i,v) in merge ss do
    if v.depth >= o.num "min-depth" 1 then
      covered := covered+1
      let j := (i-lo)/w
      let inc := if depth then v.depth else 1
      bins := bins.setIfInBounds j ((bins[j]?.getD 0)+inc)
    total := total+v.depth
    scores := scores+v.scores
  let peak := bins.foldl max 0
  let vbar := if ascii then "|" else "│"
  let field := [ "Number of reads: " ++ toString n, "", "Covered bases:   " ++ units covered,
    "Percent covered: " ++ general (100*covered) len 4 ++ "%",
    "Mean coverage:   " ++ general total len 3 ++ "x",
    "Mean baseQ:      " ++ general scores total 3,
    "Mean mapQ:       " ++ general (ss.map (·.mapScores)).sum n 3,"",
    "Histo bin width: " ++ units w,
    if depth then "Histo max cov:   " ++ general peak w 3 else "Histo max bin:   " ++ general (peak*100) w 3 ++ "%" ]
  let mut rows := [ref ++ " (" ++ units len ++ ")"]
  for k in [:10] do
    let step := 9-k
    let label := if depth then frac (peak*step) (10*w) 1 else frac (peak*step*10) w 2 ++ "%"
    let mut plot := ""
    for v in bins do
      let part := 10*v-step*peak
      let height := if part == 0 then 0 else min 8 ((8*part+peak/2)/peak)
      let glyph := if ascii then (if height == 0 then ' ' else if height < 6 then '.' else ':')
                   else " ▁▂▃▄▅▆▇█".toList[height]?.getD ' '
      plot := plot.push glyph
    rows := rows ++ ["> " ++ pad 7 label ' ' ++ " " ++ vbar ++ plot ++ vbar ++ " " ++ field[k]?.getD ""]
  let mut axis := "          " ++ toString lo
  for i in [1:num/10] do
    axis := axis ++ pad (10*(i+1) - axis.length) "" ' ' ++ toString (w*10*i)
  let last := toString hi
  let endCol := 10 + max 10 (num/10*10) + (if num % 10 == 0 then 1 else num%10) - (last.length-2)
  return rows ++ [axis ++ pad (endCol-axis.length) "" ' ' ++ last ++ "   "]

private abbrev Interval := String × Nat × Nat

private def bedRows (data : String) : List Interval := Id.run do
  let mut rows := []
  for l in lines data do
    if l.startsWith "#" then continue
    let ref :: a :: rest := ((l.replace "\t" " ").splitOn " ").filter (· != "") | continue
    let some p := a.toNat? | continue
    if let some q := rest.head?.bind String.toNat? then rows := (ref,p+1,q)::rows
    else rows := (ref,p,p)::rows
  return rows.reverse

private def depthRows (ref : String) (lo hi zeros : Nat)
    (bed : Option (List Interval)) (ss : List Stats) : Strs := Id.run do
  if zeros < 2 && ss.all (·.reads == 0) then return []
  let ranges := bed.map (fun rs => rs.filter (·.1 == ref))
  let emit := fun (i : Nat) => tabs (ref :: toString i ::
    ss.map (fun s => toString (s.col.getD i {}).depth))
  let showAt := fun (i : Nat) => match ranges with
    | none => true
    | some rs => rs.any (fun (_,a,b) => a <= i && i <= b)
  let mut rows := []
  if zeros > 0 then
    -- Walk only the requested intervals, coalescing overlaps on the fly.
    let spans := (ranges.getD [(ref,lo,hi)]).mergeSort (fun a b => a.2.1 <= b.2.1)
    let mut first := lo
    for (_,a,b) in spans do
      let stop := min b hi + 1
      for i in [max first a:stop] do
        rows := emit i :: rows
      first := max first stop
  else
    for (i,_) in merge ss do
      if showAt i then rows := emit i :: rows
  return rows.reverse

private def region? (refs : List (String × Nat)) (s : String) : Option Interval := do
  if let some n := refs.lookup s then return (s,1,n)
  let [ref,range] := s.splitOn ":" | none
  let n ← refs.lookup ref
  let parts := (range.replace "," "").splitOn "-"
  let a := parts.headD ""
  let b := parts[1]?.getD ""
  let l ← if a == "" then some 1 else a.toNat?
  let h ← if b == "" then some n else b.toNat?
  guard (l <= h)
  return (ref,max l 1,min h n)

private def indexed (c : Ctx) (p : String) : Bool :=
  let base := String.intercalate "." (p.splitOn ".").dropLast
  [".csi",".bai",".crai"].any (fun ext => c.exists (p ++ ext) || c.exists (base ++ ext))

private def sortError (rs : List Rec) (refs : Strs) : Option String := Id.run do
  let mut prev := 0
  let mut pos := 0
  for r in rs do
    let tid := refs.idxOf r.ref
    if tid < prev then return some "Data is not chromosome sorted"
    if tid == prev && r.pos < pos then return some "Data is not position sorted"
    prev := tid
    pos := r.pos
  return none

private def headerRows (cov : Bool) (o : Opts) (paths : Strs) : Strs :=
  if cov then
    if o.has "H" then [] else
      ["#rname\tstartpos\tendpos\tnumreads\tcovbases\tcoverage\tmeandepth\tmeanbaseq\tmeanmapq"]
  else if o.has "H" then [tabs ("#CHROM" :: "POS" :: paths)] else []

def run (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let cov := c.cmd == "coverage"
  let o := options c
  let err := "samtools " ++ c.cmd ++ ": "
  if o.missing != "" then return fail (err ++ "option requires an argument -- '" ++ o.missing ++ "'\n")
  let plot := cov && ["m","D","w","A"].any o.has
  let short := if cov then "bqQldrow@AHmD" else "aHbfgGlqQdmor@sJ"
  for (k,_) in o.opts do
    if k.length == 1 && short.contains k then continue
    if ["input-fmt","input-fmt-option","reference","verbosity","excl-flags",
        "incl-flags","require-flags","ff","rf","min-depth","no-PG"].contains k then continue
    return fail (err ++ "unrecognized option '" ++ k ++ "'\n")
  let f ← match filters cov o with
    | .error e => return fail (err ++ e ++ "\n")
    | .ok x => pure x
  let mut paths := o.pos
  let listKey := if cov then "b" else "f"
  if o.has listKey then
    let p := o.get listKey
    if !c.exists p then return fail (err ++ "Failed to open file list \"" ++ p ++ "\": No such file or directory\n")
    let listed := ((lines (c.read p)).map trim).filter (· != "")
    if listed.isEmpty then return fail (err ++ "No files read from \"" ++ p ++ "\"\n")
    paths := listed ++ paths
  if paths.isEmpty then return Usage.noArgs c.cmd
  let mut bed := none
  if !cov && o.has "b" then
    let p := o.get "b"
    if !c.exists p then return fail (err ++ "Could not read file \"" ++ p ++ "\": No such file or directory\n")
    bed := some (bedRows (c.read p))
  let mut refs := []
  let mut data := []
  let mut warn := ""
  for p in paths do
    if !c.exists p then
      return fail (openErr p ++ err ++ (if cov then "Could not open \"" else "Cannot open input file \"") ++ p ++ "\": No such file or directory\n")
    let s := loadSam p
    warn := warn ++ s.warn
    if s.header.isEmpty && s.reads.isEmpty && s.bad == 0 then
      if !cov then return fail warn
      let why := if ((c.raw p).getD []).isEmpty then "Broken pipe" else "Exec format error"
      return fail (warn ++ err ++ "Could not read header for \"" ++ p ++ "\": " ++ why ++ "\n")
    if s.bad != 0 then return fail warn
    if o.has "r" && !indexed c p then
      return fail (warn ++ "[E::idx_find_and_load] Could not retrieve index file for '" ++ p ++
        "'\n" ++ err ++ (if cov then "Failed to load index for \"" ++ p ++ "\": No such file or directory\n" else "cannot load index for \"" ++ p ++ "\"\n"))
    if data.isEmpty then refs := s.refs
    let rs := s.reads.filter (accepts cov f)
    if let some e := sortError rs (s.refs.map Prod.fst) then
      if cov then return fail (warn ++ "[E::bam_plp_push] The input is not sorted (reads out of order)\n")
      return fail (warn ++ err ++ e ++ ": No such file or directory\n")
    data := rs :: data
  data := data.reverse
  let mut spans := refs.map (fun (ref,n) => (ref,1,n))
  if o.has "r" then
    let some reg := region? refs (o.get "r")
      | return fail (warn ++ err ++ "cannot parse region \"" ++ o.get "r" ++ "\"\n")
    spans := [reg]
  let mut blocks := if plot then [] else [headerRows cov o paths]
  for (ref,lo,hi) in spans do
    let ss := data.map (fun rs => tally f cov rs ref lo hi)
    if plot then
      let chart := histogram o ref lo hi ss
      if !chart.isEmpty then blocks := ((if blocks.isEmpty then [] else [""]) ++ chart) :: blocks
    else if cov then
      blocks := [summary ref lo hi (o.num "min-depth" 1) ss] :: blocks
    else
      blocks := depthRows ref lo hi (o.all "a").length bed ss :: blocks
  return Resp.put {err := warn} (o.get "o") (unlines blocks.reverse.flatten)

end Aln.Depth
