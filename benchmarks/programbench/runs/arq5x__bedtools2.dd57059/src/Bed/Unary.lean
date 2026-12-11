import Bed.Types
import Std.Data.HashMap
import Std.Data.HashSet
namespace Bed.Unary

open Bed.Types

private def usage (s : String) : Res := {code := 2, err := s}
private def argError (s : String) : Res := usage ("\n***** ERROR: " ++ s ++ " *****\n")
private def legacyArg (s : String) : Res := usage ("\n*****ERROR: " ++ s ++ " *****\n")
private def bed3 (chr : String) (lo hi : Int) := tab [chr, toString lo, toString hi]
private def bound (n x : Int) : Int := max 0 (min n x)
private def modern (cmd : String) : Bool := ["merge","complement","spacing"].contains cmd
private def withHead (c : Ctx) (ss : List String) : String :=
  lines ((if c.has "-header" then headers (c.input "-i") else []) ++ ss)

private def typeError (file : String) : String :=
  "Error: unable to open file or unable to determine types for file " ++ file ++
  "\n\n- Please ensure that your file is TAB delimited (e.g., cat -t FILE).\n" ++
  "- Also ensure that your file has integer chromosome coordinates in the \n" ++
  "  expected columns (e.g., cols 2 and 3 for BED).\n"

-- A VCF with a numeric ID would otherwise look like a three-column BED.
private def parseLine (vcf : Bool) (s : String) : Option Rec :=
  if !vcf then parseRec s else do
    let f := s.splitOn "\t"
    let chr ← f[0]?
    let pos ← (atS f 1).toInt?
    if f.length < 8 then none else
      let stop := ((atS f 7).splitOn ";").findSome? fun x =>
        if x.startsWith "END=" then (x.drop 4).toString.toInt? else none
      return ⟨chr, pos-1, stop.getD (pos-1 + max 1 (atS f 3).length), f, "vcf"⟩

private def readData (c : Ctx) (k : String := "-i") : Except Res (List Rec) := do
  let input := c.input k
  let file := c.val k "stdin"
  let mut acc := []
  let mut n := 0
  let mut fields := 0
  let mut vcf := false
  for s in (input.splitOn "\n") do
    n := n + 1
    let l := (s.dropEndWhile (· == '\r')).toString
    if l == "##FASTA" then break
    if l.startsWith "##fileformat=VCF" || l.startsWith "#CHROM\tPOS\t" then vcf := true
    if l.isEmpty || headerLine l then continue
    let some r := (if vcf && modern c.cmd then vcfLine l else parseLine vcf l) | throw (fail (if modern c.cmd then typeError file
      else if (l.splitOn "\t").length < 3 then
        "It looks as though you have less than 3 columns at line " ++ toString n ++
          " in file " ++ file ++ ".  Are you sure your files are tab-delimited?\n"
      else "Unexpected file format.  Please use tab-delimited BED, GFF, or VCF. Perhaps you have non-integer starts or ends at line " ++ toString n ++ "?\n"))
    if fields == 0 then fields := r.fields.length
    if fields != r.fields.length then
      throw (fail (if modern c.cmd then
        "Error: Type checker found wrong number of fields while tokenizing data line.\nPerhaps you have extra TAB at the end of your line? Check with \"cat -t\"\n"
        else "Differing number of BED fields encountered at line: " ++ toString n ++ ".  Exiting...\n"))
    if r.start < 0 || r.stop < r.start then
      throw (fail (if modern c.cmd then "Error: Invalid record in file " ++ file ++ ". Record is \n" ++ l ++ "\n"
        else if r.start < 0 then "Error: malformed BED entry at line " ++ toString n ++ ". Start Coordinate detected that is < 0. Exiting.\n"
        else "Error: malformed BED entry at line " ++ toString n ++ ". Start was greater than end. Exiting.\n"))
    acc := r :: acc
  return acc.reverse

private def genomes (c : Ctx) : Except Res (List (String × Int)) := do
  if !c.has "-g" then throw (legacyArg "Need -g (genome) file.")
  let gs := c.genome
  if gs.isEmpty then
    throw (fail ("Error: The genome file " ++ c.val "-g" ++
      " has no valid entries (are you sure it's a 2-column bedtools genome file). Exiting.\n"))
  return gs

private def sizeOfRec (r : Rec) : Int :=
  if r.width == 0 then 2 else r.width

private def orderKeys : List String := ["-sizeA","-sizeD","-chrThenSizeA","-chrThenSizeD",
  "-chrThenScoreA","-chrThenScoreD","-g","-faidx"]

private def sortCmd (c : Ctx) : Except Res Res := do
  let ks := orderKeys.filter c.has
  if ks.length > 1 then throw (legacyArg "Please choose a single sorting method.")
  let method := ks.headD ""
  let rs ← readData c
  let pre := rs.mergeSort fun a b =>
    if a.chrom == b.chrom then a.start <= b.start else a.chrom < b.chrom
  if method == "-g" || method == "-faidx" then
    let ord := (dataLines (c.input method "")).map fun s =>
      ((s.splitToList Char.isWhitespace).filter (· != "")).headD ""
    let mut idx : Std.HashMap String Nat := {}
    for k in ord do
      if idx.contains k then
        throw (fail ("Chromosome \"" ++ k ++ "\" defined twice in " ++ c.val method ++ "\n"))
      idx := idx.insert k idx.size
    for r in pre do
      if !idx.contains r.chrom then
        throw (fail ("Chromosome \"" ++ r.chrom ++ "\" undefined in " ++ c.val method ++ "\n"))
    let sorted := pre.mergeSort fun a b => idx.getD a.chrom 0 <= idx.getD b.chrom 0
    return ok (withHead c (sorted.map Rec.text))
  if method == "" then return ok (withHead c (pre.map Rec.text))
  let scoreSort := method.startsWith "-chrThenScore"
  if scoreSort && rs.any (fun r => r.kind == "bed" && r.fields.length < 5) then
    throw (fail "Error: Requested a sort by score, but your BED file does not appear to be in BED 5 format or greater.  Exiting.\n")
  let score (r : Rec) := decimal (atS r.fields (if r.kind == "bed" then 4 else 5))
  let asc := method.endsWith "A"
  let byChrom := method.startsWith "-chrThen"
  let sorted := pre.mergeSort fun a b =>
    if byChrom && a.chrom != b.chrom then a.chrom < b.chrom
    else if scoreSort then (if asc then score a <= score b else score b <= score a)
    else if asc then sizeOfRec a <= sizeOfRec b else sizeOfRec b <= sizeOfRec a
  return ok (withHead c (sorted.map Rec.text))

-- Shift clips each endpoint separately. Slop may shrink as well as grow;
-- crossed endpoints are exchanged and identical endpoints yield one base.
private def offsetBP (fraction : Bool) (len : Int) (amount : Float) : Int :=
  (if fraction then amount * Float.ofInt len else amount).toInt64.toInt

private def shiftBounds (len a b dx : Int) : Int × Int :=
  (bound (len-1) (a+dx), min len (max 1 (b+dx)))

private def slopBounds (len rawLo rawHi : Int) : Int × Int :=
  let a := bound len rawLo
  let b := bound len rawHi
  if a = b then
    if a = len then (max 0 (len-1), len) else (a,min len (b+1))
  else (min a b,max a b)

private theorem shiftBounds_valid {n a b : Int} (h : 0 < n) (hab : a < b) (d : Int) :
    let ends := shiftBounds n a b d
    0 ≤ ends.1 ∧ ends.1 < ends.2 ∧ ends.2 ≤ n := by
  dsimp [shiftBounds,bound]
  omega

private theorem slopBounds_valid {n : Int} (h : 0 < n) (x y : Int) :
    let ends := slopBounds n x y
    0 ≤ ends.1 ∧ ends.1 < ends.2 ∧ ends.2 ≤ n := by
  by_cases heq : bound n x = bound n y
  · by_cases hn : bound n x = n
    · simp only [slopBounds, if_pos heq, if_pos hn]
      omega
    · simp only [slopBounds, if_pos heq, if_neg hn]
      simp only [bound] at *
      omega
  · simp only [slopBounds, if_neg heq]
    simp only [bound] at *
    omega

private def resizeCmd (c : Ctx) : Except Res Res := do
  let gs ← genomes c
  let sizes := Std.HashMap.ofList gs
  let shift := c.cmd == "shift"
  let flank := c.cmd == "flank"
  if shift then
    if !(c.has "-s" || c.has "-p" || c.has "-m") then throw (legacyArg "Need -s, -m or -p option.")
    if c.has "-s" && (c.has "-p" || c.has "-m") then throw (legacyArg "Cannot use -s with -p or -m.")
  else
    if c.has "-b" && (c.has "-l" || c.has "-r") then throw (legacyArg "Cannot use -b with -l or -r.")
    if !(c.has "-b" || (c.has "-l" && c.has "-r")) then throw (legacyArg "Need -b or -l and -r together.")
  let left := decimal (if c.has "-b" then c.val "-b" else c.val "-l")
  let right := decimal (if c.has "-b" then c.val "-b" else c.val "-r")
  let p := decimal (c.val "-p" "0")
  let m := decimal (c.val "-m" "0")
  let s := decimal (c.val "-s" "0")
  let frac := c.has "-pct"
  let stranded := c.has "-s"
  let rs ← readData c
  let mut out := []
  for r in rs do
    let some len := sizes[r.chrom]? | throw {fail ("* Input error: Chromosome " ++ r.chrom ++ " doesn't present in the .genome file. *\n") with out := withHead c out.reverse}
    let move := offsetBP frac r.width
    if shift then
      let value := if stranded then s else if r.strand == "+" then p else if r.strand == "-" then m else 0
      let offset := value.toFloat32.toFloat * (if frac then Float.ofInt r.width else 1)
      let pos := fun (n : Int) => (Float.ofInt n + offset).toInt64.toInt
      let (lo,hi) := shiftBounds len (pos r.start) (pos r.stop) 0
      out := (r.coords lo hi).text :: out
    else
      let rev := stranded && r.strand == "-"
      let l := move (if rev then right else left)
      let h := move (if rev then left else right)
      if flank then
        let a := bound len (r.start - l)
        let b := bound len (r.stop + h)
        let lo := bound len r.start
        let hi := bound len r.stop
        if a < lo then out := (r.coords a lo).text :: out
        if hi < b then out := (r.coords hi b).text :: out
      else if r.width == 0 && l == 0 && h == 0 && r.start <= len then
        out := r.text :: out
      else
        let (lo,hi) := slopBounds len (r.start - l) (r.stop + h)
        out := (r.coords lo hi).text :: out
  return ok (withHead c out.reverse)

private def windowsCmd (c : Ctx) : Except Res Res := do
  if c.has "-g" == c.has "-b" then throw (legacyArg "Specify either -g (genome file) or -b (BED file).")
  if c.has "-n" == c.has "-w" then throw (legacyArg "Specify either -w (window size) or -n (number of windows).")
  if c.has "-n" && c.has "-s" then throw (legacyArg "Cannot specify both -s and -n.")
  let n := num (c.val "-n")
  let w := num (c.val "-w")
  let step := num (c.val "-s" (toString w))
  if c.has "-w" && (w == 0 || step == 0) then throw (legacyArg "Window and step sizes must be greater than zero.")
  if c.has "-n" && n == 0 then throw (legacyArg "Number of windows must be greater than zero.")
  let mode := c.val "-i"
  if c.has "-i" && !["src","winnum","srcwinnum"].contains mode then
    throw (legacyArg ("Invalid ID method: " ++ mode))
  let rev := c.has "-reverse"
  let src ← if c.has "-g" then do
      let gs ← genomes c
      pure (gs.map (fun (chr,len) => (chr, (0:Int),len,chr)))
    else do
      let rs ← readData c "-b"
      pure (rs.map (fun r => (r.chrom,r.start,r.stop, if r.kind == "bed" then atS r.fields 3 else r.name)))
  let mut out := []
  let mut ws := []
  for (chr,lo,hi,name) in src do
    let len := (hi-lo).toNat
    if n > len then
      ws := ("WARNING: Interval " ++ chr ++ ":" ++ toString lo ++ "-" ++ toString hi ++
        " is smaller than the number of windows requested. Skipping.") :: ws
      continue
    let stride := if n != 0 then len/n else step
    let count := if n != 0 then n else (len + step - 1) / step
    for j in [:count] do
      let a := lo + (j * stride : Nat)
      let b := if n != 0 then (if j+1 == n then hi else a + stride) else min hi (a+w)
      let idStr := toString (if rev then count-j else j+1)
      let suffix := match mode with
        | "src" => "\t" ++ name
        | "winnum" => "\t" ++ idStr
        | "srcwinnum" => "\t" ++ name ++ "_" ++ idStr
        | _ => ""
      out := (bed3 chr a b ++ suffix) :: out
  return {out := lines out.reverse, err := lines ws.reverse}
private def orderError (c : Ctx) (r : Rec) (byGenome : Bool) : Res :=
  let why := if byGenome then
    "record with a different sort order than the genomeFile " ++ c.val "-g"
    else "out of order record"
  fail ("Error: Sorted input specified, but the file " ++ c.val "-i" "stdin" ++
    " has the following " ++ why ++ "\n" ++ r.text ++ "\n")

private def checkSorted (c : Ctx) (rs : List Rec) (gs : List (String × Int)) : Except Res Unit := do
  let mut rank : Std.HashMap String Nat := {}
  for (chr,_) in gs do rank := rank.insert chr rank.size
  let mut seen : Std.HashSet String := {}
  let mut prev : Option Rec := none
  let mut prevRank := 0
  for r in rs do
    let i := rank.getD r.chrom rank.size
    if !gs.isEmpty && i == rank.size then
      throw (fail ("Error: requested chromosome " ++ r.chrom ++ " does not exist in the genome file " ++
        c.val "-g" ++ ". Exiting.\n"))
    if let some p := prev then
      if p.chrom == r.chrom then
        if r.start < p.start then throw (orderError c r false)
      else if seen.contains r.chrom || i < prevRank then
        throw (orderError c r (!gs.isEmpty))
    seen := seen.insert r.chrom
    prevRank := i
    prev := some r

-- A zero-width BED denotes a position; its two flanking bases participate
-- in overlap comparisons. Retain the original record for text output.
private def sweepLo (r : Rec) : Int := if r.width == 0 then r.start-1 else r.start
private def sweepHi (r : Rec) : Int := if r.width == 0 then r.stop+1 else r.stop

private structure Block where
  chr : String
  firstIndex : Nat
  strand : String
  lo : Int
  hi : Int
  membersRev : List Rec

private def blocks (distance : Int) (rows : List (Rec × Nat)) : List Block := Id.run do
  let mut out : List Block := []
  for (r,i) in rows do
    let lo := sweepLo r
    let hi := sweepHi r
    if let g :: rest := out then
      if r.chrom == g.chr && lo <= g.hi + distance then
        out := {g with lo := min g.lo lo, hi := max g.hi hi, membersRev := r :: g.membersRev} :: rest
        continue
    out := ⟨r.chrom, i, r.strand, lo, hi, [r]⟩ :: out
  return out.reverse

private def distanceFor (c : Ctx) : Except Res Int := do
  let some d := (c.val "-d" "0").toInt? | throw (argError "-d option must be followed by an integer value")
  return d

private def groupRows (c : Ctx) (rs : List Rec) (d : Int) : List Block := Id.run do
  let rows := rs.zipIdx
  if c.has "-S" then return blocks d (rows.filter (fun p => p.1.strand == c.val "-S"))
  if !c.has "-s" then return blocks d rows
  let plus := blocks d (rows.filter (fun p => p.1.strand == "+"))
  let minus := blocks d (rows.filter (fun p => p.1.strand == "-"))
  if c.cmd == "cluster" then
    -- In stranded cluster mode IDs enumerate the plus then the minus
    -- components of each chromosome, not the records in input order.
    return (plus ++ minus).mergeSort fun a b =>
      if a.chr != b.chr then a.chr < b.chr
      else if a.strand != b.strand then a.strand == "+"
      else a.firstIndex <= b.firstIndex
  return (plus ++ minus).mergeSort fun a b => a.firstIndex <= b.firstIndex

private def clusterCmd (c : Ctx) : Except Res Res := do
  let d := int (c.val "-d")
  let rs ← readData c
  let mut out := []
  if c.has "-s" then
    let sorted := rs.mergeSort fun a b => if a.chrom != b.chrom then a.chrom < b.chrom else a.start <= b.start
    for (g,i) in (groupRows c sorted d).zipIdx do
      for r in g.membersRev.reverse do out := (r.text ++ "\t" ++ toString (i+1)) :: out
  else
    let mut group := 0
    let mut prev : Option Rec := none
    let mut hi := 0
    for r in rs do
      let mut fresh := true
      if let some p := prev then
        if r.chrom == p.chrom then
          if r.start < p.start then throw {fail ("ERROR: input file: (" ++ c.val "-i" "stdin" ++ ") is not sorted by chrom then start.\n") with out := lines out.reverse}
          fresh := sweepLo r > hi + d
      if fresh then
        group := group + 1
        hi := sweepHi r
      else hi := max hi (sweepHi r)
      out := (r.text ++ "\t" ++ toString group) :: out
      prev := some r
  return ok (withHead c out.reverse)

private def spacingCmd (c : Ctx) : Except Res Res := do
  let rs ← readData c
  let gs ← if c.has "-g" then genomes c else pure []
  checkSorted c rs gs
  let mut prev : Option Rec := none
  let mut out := []
  for r in rs do
    let gap := match prev with
      | some p => if p.chrom == r.chrom then toString (max (-1) (sweepLo r - sweepHi p)) else "."
      | none => "."
    out := (r.text ++ "\t" ++ gap) :: out
    prev := some r
  return ok (withHead c out.reverse)

private def complementCmd (c : Ctx) : Except Res Res := do
  let gs ← genomes c
  let rs ← readData c
  checkSorted c rs gs
  let mut bins : Std.HashMap String (List Rec) := {}
  for r in rs do bins := bins.insert r.chrom (r :: bins.getD r.chrom [])
  let mut out := []
  let mut warnings := []
  let limited := c.has "-L"
  for (chr,len) in gs do
    let bin := bins.getD chr []
    if limited && bin.isEmpty then continue
    let mut cursor := 0
    for r in bin.reverse do
      let a := bound len (sweepLo r)
      let b := bound len (sweepHi r)
      if b < sweepHi r then
        warnings := ("***** WARNING: " ++ chr ++ ":" ++ toString r.start ++ "-" ++ toString r.stop ++
          " exceeds the length of chromosome (" ++ chr ++ ")") :: warnings
      if cursor < a then out := bed3 chr cursor a :: out
      cursor := max cursor b
    if cursor < len then out := bed3 chr cursor len :: out
  return {out := withHead c out.reverse, err := lines warnings.reverse}

private def allowedOps : List String :=
  ["sum","min","max","absmin","absmax","mean","median","mode","antimode","stdev","sstdev",
   "count","count_distinct","first","last","collapse","concat","distinct","distinct_only",
   "distinct_sort_num","distinct_sort_num_desc","freqasc","freqdesc"]

private def columnError (s : String) : Res := {err := "\n*****\n***** ERROR: " ++ s ++ "\n"}

-- Expand the two one-to-many forms only; multi-column, multi-operation
-- specifications are zipped (they are not Cartesian products).
private def columnPlan (c : Ctx) (fields : Nat) : Except Res (List (Nat × String)) := do
  if !(c.has "-c" || c.has "-o") then return []
  if c.has "-c" != c.has "-o" then throw (columnError "There must be at least one column and at least one operation named.")
  let params := (c.val "-c" "5").splitOn ","
  let ops := (c.val "-o" "sum").splitOn ","
  let cols ← params.mapM fun s => do
    let some col := s.toNat? | throw (fail ("***** ERROR: illegal number \"" ++ s ++ "\". Exiting...\n"))
    if col == 0 || col > fields then throw (columnError ("Requested column " ++ s ++
      ", but database file " ++ c.val "-i" "stdin" ++ " only has fields 1 - " ++ toString fields ++ "."))
    return col
  for op in ops do
    if !allowedOps.contains op then throw (columnError (op ++ " is not a valid operation. "))
  match cols, ops with
  | [col], _ => return ops.map fun op => (col,op)
  | _, [op] => return cols.map fun col => (col,op)
  | _, _ =>
    if cols.length != ops.length then throw (columnError ("There are " ++ toString cols.length ++
      " columns given, but there are " ++ toString ops.length ++ " operations.\n" ++
      "\tPlease provide either a single operation that will be applied to all listed columns, \n" ++
      "\ta single column to which all operations will be applied,\n" ++
      "\tor an operation for each column."))
    return cols.zip ops

private def stripSign (s : String) : String :=
  if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s

private def numeric (s : String) : Bool := Id.run do
  let parts := (stripSign s).toLower.splitOn "e"
  if parts.length > 2 then return false
  if let some e := parts[1]? then
    let digits := stripSign e
    if digits.isEmpty || !(digits.toList.all Char.isDigit) then return false
  let parts := (atS parts 0).splitOn "."
  let digits := String.join parts
  return parts.length <= 2 && !digits.isEmpty && digits.toList.all Char.isDigit

private def freqTable (xs : List String) : List (String × Nat) := Id.run do
  let mut freq : Std.HashMap String Nat := {}
  for x in xs do freq := freq.insert x (freq.getD x 0 + 1)
  return freq.toList.mergeSort fun a b => a.1 <= b.1

private def freqOp (op delim : String) (xs : List String) : String := Id.run do
  let tabulated := freqTable xs
  match op with
  | "distinct" => return delim.intercalate (tabulated.map Prod.fst)
  | "distinct_only" => return delim.intercalate ((tabulated.filter (·.2 == 1)).map Prod.fst)
  | "count_distinct" => return toString tabulated.length
  | _ =>
    let asc := op == "antimode" || op == "freqasc"
    let ranked := tabulated.mergeSort fun a b => if asc then a.2 <= b.2 else b.2 <= a.2
    if op == "mode" || op == "antimode" then return (ranked.headD ("",0)).1
    return delim.intercalate (ranked.map fun (x,n) => x ++ ":" ++ toString n)

private def numericOp (op delim missing : String) (p : Nat) (xs : List Float) : String := Id.run do
  let f := fun v => if v.isNaN then missing else if v.isInf then (if v < 0 then "-inf" else "inf") else fmt v p
  let n := xs.length
  if n == 0 then return missing
  let first := xs.headD 0
  match op with
  | "min" => return f (xs.foldl min first)
  | "max" => return f (xs.foldl max first)
  | "absmin" => return f (xs.foldl (fun a b => min a b.abs) first.abs)
  | "absmax" => return f (xs.foldl (fun a b => max a b.abs) first.abs)
  | "median" =>
    let sorted := xs.mergeSort (· <= ·)
    let mid := (sorted[n/2]?).getD 0
    return f (if n % 2 == 0 then (mid + (sorted[n/2-1]?).getD 0)/2 else mid)
  | "distinct_sort_num" | "distinct_sort_num_desc" =>
    let asc := op == "distinct_sort_num"
    let sorted := xs.mergeSort fun a b => if asc then a <= b else b <= a
    let mut prev := none
    let mut strs := []
    for x in sorted do
      if prev != some x then strs := f x :: strs
      prev := some x
    return delim.intercalate strs.reverse
  | _ =>
    let sum := xs.foldl (· + ·) 0
    if op == "sum" then return f sum
    let mean := sum / Float.ofNat n
    if op == "mean" then return f mean
    if op == "sstdev" && n == 1 then return missing
    let ss := xs.foldl (fun a x => a + (x - mean) * (x - mean)) 0
    return f (ss / Float.ofNat (if op == "sstdev" then n-1 else n)).sqrt

-- The optional second result records a non-numeric datum for stderr. Text
-- operators intentionally never coerce numeric-looking labels to numbers.
private def aggregate (op delim missing : String) (p : Nat) (xs : List String) : String × Option String :=
  match op with
  | "count" => (toString xs.length, none)
  | "first" => (xs.headD missing, none)
  | "last" => (xs.getLastD missing, none)
  | "collapse" => (delim.intercalate xs, none)
  | "concat" => (String.join xs, none)
  | "distinct" | "distinct_only" | "count_distinct" | "freqasc" | "freqdesc" | "mode" | "antimode" =>
    (freqOp op delim xs, none)
  | _ =>
    match xs.reverse.find? (fun s => !numeric s) with
    | some bad => (missing, some bad)
    | none => (numericOp op delim missing p (xs.map decimal), none)

private def mergeCmd (c : Ctx) : Except Res Res := do
  let d ← distanceFor c
  if c.has "-S" && !["+","-"].contains (c.val "-S") then
    throw (argError "-S option must be followed by + or -.")
  
  let rs ← readData c
  let fst := rs.head?
  let alignment := c.alignmentFile (c.val "-i" "stdin")
  let plan ← columnPlan c (if alignment then 11 else (fst.map (fun r => r.fields.length)).getD 0)
  if c.has "-s" || c.has "-S" then
    if let some r := fst then
      if r.kind == "vcf" || (r.kind == "bed" && (r.fields.length == 5 || (r.fields.length == 4 && numeric (atS r.fields 3)))) then
        throw (argError ("stranded merge requested, but input file " ++ c.val "-i" "stdin" ++ " does not have strands."))
  let gs ← if c.has "-g" then genomes c else pure []
  checkSorted c rs gs
  let p := num (c.val "-prec" "10") 10
  let delim := c.val "-delim" ","
  let missing := c.val "-null" "."
  let mut out := []
  let mut warnings := []
  for g in groupRows c rs d do
    let (lo,hi) := match g.membersRev with
      | [r] => (r.start,r.stop)
      | _ => (g.lo,g.hi)
    let members := g.membersRev.reverse
    let mut extra := []
    for (col,op) in plan do
      let xs := members.map (fun (r : Rec) => atS r.fields ((if alignment then 12 else 0)+col-1))
      let (value,bad) := aggregate op delim missing p xs
      extra := value :: extra
      if let some v := bad then
        warnings := (" ***** WARNING: Non numeric value " ++ v ++ " in " ++ toString col ++ ".") :: warnings
    out := tab ([g.chr,toString lo,toString hi] ++ extra.reverse) :: out
  return {out := withHead c out.reverse, err := lines warnings.reverse}
-- Keep option parsing local to the selected command: for example -i names a
-- file in sort, but an output-label convention in makewindows. Consume values
-- (including signed numbers and stdin "-") before looking at the next flag.
private def options (cmd : String) : List String × List String :=
  let commonVals := ["-i","-g","-iobuf"]
  let commonFlags := ["-header","-nobuf","-bed","-sorted","-nonamecheck","-ubam"]
  match cmd with
  | "merge" => (commonVals ++ ["-d","-S","-c","-o","-prec","-delim","-null"], commonFlags ++ ["-s"])
  | "cluster" => (["-i","-d"], ["-s","-header"])
  | "complement" => (commonVals, commonFlags ++ ["-L"])
  | "spacing" => (commonVals, commonFlags)
  | "sort" => (["-i","-g","-faidx"], ["-header"] ++ orderKeys.take 6)
  | "slop" | "flank" => (["-i","-g","-b","-l","-r"], ["-s","-pct","-header"])
  | "shift" => (["-i","-g","-s","-p","-m"], ["-pct","-header"])
  | "makewindows" => (["-g","-b","-w","-s","-n","-i"], ["-reverse"])
  | _ => ([],[])

private def checkArgs (c : Ctx) : Except Res Unit := do
  let (values,flags) := options c.cmd
  let err := if modern c.cmd then argError else legacyArg
  let args := c.args.dropWhile (fun k => k == c.cmd || k == "bedtools")
  let mut waiting := none
  for k in args do
    if let some param := waiting then
      if values.contains k || flags.contains k then
        throw (err ("Missing value for " ++ param ++ "."))
      waiting := none
    else if values.contains k then waiting := some k
    else if !flags.contains k then
      if c.cmd == "merge" && ["-n","-nms","-scores"].contains k then
        throw (argError (k ++ " option is deprecated. Please see the documentation for the -c and -o column operation options."))
      throw (err ("Unrecognized parameter: " ++ k))
  if let some k := waiting then throw (err ("Missing value for " ++ k ++ "."))

private def compute (c : Ctx) : Except Res Res := do
  checkArgs c
  match c.cmd with
  | "merge" => mergeCmd c
  | "cluster" => clusterCmd c
  | "complement" => complementCmd c
  | "spacing" => spacingCmd c
  | "sort" => sortCmd c
  | "slop" | "flank" | "shift" => resizeCmd c
  | "makewindows" => windowsCmd c
  | _ => .error (fail ("Unknown command: " ++ c.cmd ++ "\n"))

def run (c : Ctx) : Res :=
  match compute c with
  | .ok r | .error r => r

end Bed.Unary


