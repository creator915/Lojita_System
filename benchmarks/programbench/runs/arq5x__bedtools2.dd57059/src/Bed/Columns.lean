import Bed.Types
import Std.Data.HashMap.Basic
namespace Bed.Columns
open Bed.Types

-- All columns are kept as text until a numeric operator is selected.  In
-- particular first/last and the histogram operations do not normalize numbers.
private def signPart (s : String) : Bool × String :=
  match s.toList with
  | '-' :: cs => (true, String.ofList cs)
  | '+' :: cs => (false, String.ofList cs)
  | _ => (false, s)

private def quotientNearest (a b : Nat) : Nat :=
  let q := a / b
  let r := a % b
  if 2*r > b || (2*r == b && q % 2 == 1) then q+1 else q

private def timesPower (base : Nat) (a b : Nat) (expo : Int) : Nat × Nat :=
  if expo < 0 then (a, b * base ^ expo.natAbs) else (a * base ^ expo.toNat, b)

private def atLeastPower (base a b : Nat) (expo : Int) : Bool :=
  let (x,y) := timesPower base a b (-expo)
  x >= y

-- Round an unsigned rational to binary64, including the subnormal range.
private def toBinary64 (a b : Nat) : Float :=
  if a == 0 then 0 else
  let k := (a.log2 : Int) - (b.log2 : Int)
  let e := if atLeastPower 2 a b k then k else k - 1
  if e > 1023 then Float.ofBits 0x7ff0000000000000
  else if e < -1075 then 0
  else
    let eff := max e (-1022)
    let (x,y) := timesPower 2 a b (52-eff)
    let m := quotientNearest x y
    -- At a power-of-two carry, addition automatically increments the exponent.
    Float.ofBits (UInt64.ofNat ((eff + 1022).toNat * 2^52 + m))

private def number? (raw : String) : Option Float := do
  let (neg, txt) := signPart raw.trimAscii.toString
  let parts := txt.toLower.splitOn "e"
  let (mant, exponent) ← match parts with
    | [m] => some (m, (0 : Int))
    | [m,e] => do
      let (minus, digits) := signPart e
      let n ← digits.toNat?
      pure (m, if minus then -(n:Int) else (n:Int))
    | _ => none
  let (intPart, fract) ← match mant.splitOn "." with
    | [i] => some (i, "")
    | [i,f] => some (i,f)
    | _ => none
  let digits := intPart ++ fract
  let n ← digits.toNat?
  let k := exponent - (fract.length : Int)
  let magnitude := k + (toString n).length
  let x := if n == 0 then 0
           else if magnitude > 310 then Float.ofBits 0x7ff0000000000000
           else if magnitude < -324 then 0
           else
             let (a,b) := timesPower 10 n 1 k
             toBinary64 a b
  pure (if neg then -x else x)

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

private def stripFrac (whole frac : String) : String :=
  let f := String.ofList ((frac.toList.reverse.dropWhile (· == '0')).reverse)
  if f.isEmpty then whole else whole ++ "." ++ f

-- %g-style rendering: round before choosing scientific versus fixed format.
-- Working from the bits also avoids the six-decimal truncation of Float.toString.
private def generalFormat (x : Float) (precision : Nat) : String :=
  let bits := x.toBits.toNat
  let sign := if bits >= 2^63 then "-" else ""
  let field : Nat := bits / 2^52 % 2048
  let mant : Nat := bits % 2^52
  if field == 2047 then (if mant == 0 then sign ++ "inf" else ".")
  else if field == 0 && mant == 0 then sign ++ "0"
  else
    let m := if field == 0 then mant else 2^52 + mant
    let e₂ := Int.ofNat (max 1 field) - 1075
    let (a,b) := timesPower 2 m 1 e₂
    let k := ((toString a).length : Int) - ((toString b).length : Int)
    let e := if atLeastPower 10 a b k then k else k-1
    let p := min 1100 (max 1 precision)
    let (num,den) := timesPower 10 a b ((p:Int)-1-e)
    let coeff := quotientNearest num den
    let (digits,expo) := if coeff >= 10^p then (toString (coeff/10), e+1) else (toString coeff,e)
    if expo < -4 || expo >= (p : Int) then
      let sExp := toString expo.natAbs
      sign ++ stripFrac (digits.take 1).toString (digits.drop 1).toString ++
        (if expo < 0 then "e-" else "e+") ++ zeros (2 - sExp.length) ++ sExp
    else if expo < 0 then
      sign ++ stripFrac "0" (zeros (expo.natAbs-1) ++ digits)
    else
      let cut := expo.toNat+1
      sign ++ stripFrac (digits.take cut).toString (digits.drop cut).toString

private def numericOps : List String :=
  ["sum", "min", "max", "absmin", "absmax", "mean", "median", "stdev", "sstdev",
   "distinct_sort_num", "distinct_sort_num_desc"]

private def textOps : List String :=
  ["count", "count_distinct", "collapse", "concat", "distinct", "distinct_only",
   "freqasc", "freqdesc", "mode", "antimode", "first", "last"]

private def histogram (xs : List String) : List (String × Nat) :=
  let counts := xs.foldl (init := ({} : Std.HashMap String Nat)) fun h x =>
    h.insert x (h.getD x 0 + 1)
  counts.toList.mergeSort (fun a b => a.1 <= b.1)

private def byFreq (ascending : Bool) (h : List (String × Nat)) : List (String × Nat) :=
  h.mergeSort fun a b => if a.2 == b.2 then a.1 <= b.1 else
    if ascending then a.2 < b.2 else a.2 > b.2

private def numeric (op : String) (vs : List Float) (delim : String) (prec : Nat) : String :=
  let fmt x := generalFormat x prec
  let first := vs.headD 0
  let size := vs.length.toFloat
  match op with
  | "sum" => fmt (vs.foldl (· + ·) 0)
  | "mean" => fmt (vs.foldl (· + ·) 0 / size)
  | "min" => fmt (vs.foldl min first)
  | "max" => fmt (vs.foldl max first)
  | "absmin" => fmt (vs.foldl (fun a b => min a b.abs) first.abs)
  | "absmax" => fmt (vs.foldl (fun a b => max a b.abs) first.abs)
  | "median" =>
    let sorted := vs.mergeSort (fun a b => a <= b)
    let n := vs.length
    let hi := sorted[n/2]?.getD first
    fmt (if n % 2 == 1 then hi else ((sorted[n/2-1]?.getD first) + hi) / 2)
  | "stdev" | "sstdev" =>
    let avg := vs.foldl (· + ·) 0 / size
    let ss := vs.foldl (fun a v => a + (v-avg)*(v-avg)) 0
    fmt ((ss / (if op == "sstdev" then size-1 else size)).sqrt)
  | "distinct_sort_num" | "distinct_sort_num_desc" =>
    let sorted := vs.mergeSort (fun a b => if op == "distinct_sort_num" then a <= b else b <= a)
    let (_,rev) := sorted.foldl (init := ((none, []) : Option Float × List String)) fun (prev,acc) v =>
      if prev == some v then (prev,acc) else (some v,fmt v :: acc)
    String.intercalate delim rev.reverse
  | _ => "."

def aggregate (op : String) (values : List String) (delim : String := ",") (prec : Nat := 10) : String :=
  if op == "count" then toString values.length
  else if values.isEmpty then (if op == "count_distinct" then "0" else ".")
  else match op with
  | "first" => values.headD "."
  | "last" => values.getLast?.getD "."
  | "collapse" => String.intercalate delim values
  | "concat" => String.join values
  | "count_distinct" => toString (histogram values).length
  | "distinct" => String.intercalate delim ((histogram values).map Prod.fst)
  | "distinct_only" =>
    String.intercalate delim (((histogram values).filter (fun e => e.2 == 1)).map Prod.fst)
  | "mode" | "antimode" => ((byFreq (op == "antimode") (histogram values)).headD (".",0)).1
  | "freqasc" | "freqdesc" =>
    let fs := byFreq (op == "freqasc") (histogram values)
    String.intercalate delim (fs.map (fun (x,n) => x ++ ":" ++ toString n))
  | _ =>
    match values.mapM number? with
    | some vs => numeric op vs delim prec
    | none => "."


-- Column selections stay one-based until validation has finished.
private structure ColumnOp where
  col : Nat
  op : String

private def valAny (c : Ctx) (keys : List String) (fallback : String) : String :=
  match keys.find? c.has with
  | some k => c.val k
  | none => fallback

private def helpErr (message : String) : Res := {err := message, code := 2}

private def positiveCol (s : String) : Option Nat := do
  let n ← s.toNat?
  if n == 0 then none else some n

private def colError (col file : String) (n : Nat) : Res :=
  fail ("\n*****\n***** ERROR: Requested column " ++ col ++ ", but database file " ++ file ++
        " only has fields 1 - " ++ toString n ++ ".\n")

private def columnPlan (cols ops file : String) (width : Option Nat) : Except Res (List ColumnOp) := do
  let ordinals := cols.splitOn ","
  let names := ops.splitOn ","
  let ns ← ordinals.mapM fun s => do
    match positiveCol s with
    | none => throw (colError s file (width.getD 0))
    | some n =>
      if (width.getD 0) < n then throw (colError s file (width.getD 0))
      return n
  if let some op := names.find? (fun s => !(numericOps.contains s || textOps.contains s)) then
    throw (fail ("\n*****\n***** ERROR: " ++ op ++ " is not a valid operation. \n"))
  match ns,names with
  | [n],ops => return ops.map fun op => ⟨n,op⟩
  | ns,[op] => return ns.map fun n => ⟨n,op⟩
  | _,_ =>
    if ns.length != names.length then
      throw (fail ("\n*****\n***** ERROR: There are " ++ toString ns.length ++
        " columns given, but there are " ++ toString names.length ++ " operations.\n" ++
        "\tPlease provide either a single operation that will be applied to all listed columns, \n" ++
        "\ta single column to which all operations will be applied,\n" ++
        "\tor an operation for each column.\n"))
    return ns.zipWith ColumnOp.mk names

private structure SummaryFormat where
  delim : String
  prec : Nat
  nullValue : String

private def summaryFormat (c : Ctx) : SummaryFormat :=
  ⟨c.val "-delim" ",", num (c.val "-prec" "10") 10, c.val "-null" "."⟩

private def evalColumn (cfg : SummaryFormat) (co : ColumnOp) (rows : List (List String)) :
    String × String :=
  if rows.isEmpty then
    (if co.op == "count" || co.op == "count_distinct" then "0" else cfg.nullValue, "")
  else
    let vs := rows.map (fun row => atS row (co.col-1))
    if numericOps.contains co.op then
      let numbers : Except String (List Float) := vs.reverse.mapM fun s =>
        match number? s with
        | some v => pure v
        | none => throw s
      match numbers with
      | .ok xs =>
        let result := numeric co.op xs.reverse cfg.delim cfg.prec
        (if result == "." then cfg.nullValue else result, "")
      | .error v =>
        (cfg.nullValue, " ***** WARNING: Non numeric value " ++ v ++ " in " ++ toString co.col ++ ".\n")
    else (aggregate co.op vs cfg.delim cfg.prec, "")

private def evalColumns (cfg : SummaryFormat) (plan : List ColumnOp) (rows : List (List String)) :
    List String × String :=
  let result := plan.map fun co => evalColumn cfg co rows
  (result.map Prod.fst, String.join (result.map Prod.snd))

-- Group selections accept inclusive ranges as well as individual ordinals.
private def groupSelection (s : String) (width : Option Nat) : Except Res (List Nat) := do
  let mut rev := []
  for piece in s.splitOn "," do
    let err := fail ("\n*****\n***** ERROR: Invalid grouping column: " ++ piece ++ ".\n")
    let (lo,hi) ← match piece.splitOn "-" with
      | [a] => match positiveCol a with
        | some k => pure (k,k)
        | none => throw err
      | [a,b] => match positiveCol a, positiveCol b with
        | some i, some j => pure (i,j)
        | _,_ => throw err
      | _ => throw err
    if hi < lo then throw err
    -- No data => no ordinals need materializing.
    if hi > 1000000 then throw err
    if width.isSome then
      for offset in [:hi-lo+1] do
        rev := (lo+offset) :: rev
  return rev.reverse

private def selectFields (sel : List Nat) (row : List String) : List String :=
  sel.map fun n => atS row (n-1)

private structure TableOut where
  rev : List String := []
  warn : String := ""

private def TableOut.finish (t : TableOut) (heading : List String := []) : Res :=
  {out := lines (heading ++ t.rev.reverse), err := t.warn}

private def flushGroup (cfg : SummaryFormat) (sel : List Nat) (plan : List ColumnOp)
    (full : Bool) (groupRev : List (List String)) (acc : TableOut) : TableOut :=
  let rows := groupRev.reverse
  match rows with
  | [] => acc
  | row :: _ =>
    let (values,warn) := evalColumns cfg plan rows
    let keys := if full then row else selectFields sel row
    ⟨tab (keys ++ values) :: acc.rev, acc.warn ++ warn⟩

private def groupTable (cfg : SummaryFormat) (sel : List Nat) (plan : List ColumnOp)
    (full ignoreCase : Bool) (rows : List (List String)) : TableOut := Id.run do
  let mut acc : TableOut := {}
  let mut groupRev := []
  let mut prevKey := []
  for row in rows do
    let fields := selectFields sel row
    let key := if ignoreCase then fields.map String.toLower else fields
    if key != prevKey then
      acc := flushGroup cfg sel plan full groupRev acc
      groupRev := []
    groupRev := row :: groupRev
    prevKey := key
  return flushGroup cfg sel plan full groupRev acc

private def finishResult : Except Res Res → Res
  | .ok r | .error r => r

private def groupBy (c : Ctx) : Res := finishResult do
  let text := c.input "-i"
  let raw := cleanLines text
  let pre := raw.takeWhile headerLine
  let data := dataLines text
  let useFirst := c.has "-header" || c.has "-inheader"
  let (title,data) := if useFirst && pre.isEmpty then
      (data.head?, data.drop 1)
    else (pre.getLast?, data)
  let rows := data.map (·.splitOn "\t")
  let title := title.map (·.splitOn "\t")
  let width := (rows.head?.orElse fun _ => title).map List.length
  let cols := valAny c ["-c","-opCols","-opCol"] ""
  let ops := valAny c ["-o","-ops","-op"] "sum"
  if cols.isEmpty then
    return helpErr "\n***** ERROR: Need -c (columns to summarize) argument. *****\n"
  let plan ← columnPlan cols ops (c.val "-i" "-") width
  let sel ← groupSelection (valAny c ["-g","-grp"] "1,2,3") width
  if let some (row,idx) := rows.zipIdx.find? (fun (r,_) => some r.length != width) then
    let skipped := pre.length + (if useFirst && pre.isEmpty then 1 else 0)
    return fail ("Error: line number " ++ toString (idx+skipped+1) ++ " of file " ++ c.val "-i" "stdin" ++
             " has " ++ toString row.length ++ " fields, but " ++ toString (width.getD 0) ++ " were expected.\n")
  let full := c.has "-full"
  let header := if c.has "-outheader" || c.has "-header" then Id.run do
      let names := title.getD ((List.range (width.getD 0)).map fun i => "col_" ++ toString (i+1))
      return if width.isNone then [] else [tab names]
    else []
  return (groupTable (summaryFormat c) sel plan full (c.has "-ignorecase") rows).finish header


-- Read a comma list, allowing a terminating comma (as in BED block fields).
private def commaFields (field : String) : List String :=
  if field.isEmpty then [] else
    let xs := field.splitOn ","
    if field.endsWith "," then xs.dropLast else xs

-- Line transformers preserve output already produced before a later malformed row.
private def transformLines (input : List String)
    (step : Nat → String → Except String (List String)) : Res := Id.run do
  let mut outRev := []
  let mut n := 0
  for row in input do
    n := n + 1
    match step n row with
    | .ok ls => outRev := ls.foldl (fun acc s => s :: acc) outRev
    | .error e => return {(fail e) with out := lines outRev.reverse}
  return ok (lines outRev.reverse)

private def expansionError (msg : String) (lineNo : Nat) : String :=
  "\n*****\n*****ERROR: " ++ msg ++ "\n***** This was violated at line: " ++ toString lineNo ++ "\n*****\n"

private def expand (c : Ctx) : Res := Id.run do
  let some cols := (c.val "-c").splitOn "," |>.mapM positiveCol
    | return helpErr "\n*****ERROR: Please specify the column(s) to expand using -c. *****\n"
  return transformLines (cleanLines (c.input "-i")) fun n line => do
    let fields := line.splitOn "\t"
    if cols.any (· > fields.length) then
      throw (expansionError "Requested column number exceeds number of columns." n)
    let streams := cols.map fun k => commaFields (atS fields (k-1))
    let count := (streams.headD []).length
    if streams.any (·.length != count) then
      throw (expansionError "Each expanded column must have the same number of elements." n)
    -- The selected slots receive streams in command-line order; other fields keep their position.
    let slots := ((List.range fields.length).filter fun i => cols.contains (i+1))
    return (List.range count).map fun i =>
      let values := streams.map fun xs => atS xs i
      tab ((slots.zip values).foldl (fun row (slot,val) => row.set slot val) fields)

private def integerPrefix (s : String) : Int :=
  let (neg, digits) := signPart s.trimAscii.toString
  let v := num (digits.takeWhile Char.isDigit).toString
  if neg then -(v : Int) else v

private def rowOverlap (c : Ctx) : Res := Id.run do
  let some [s₁,e₁,s₂,e₂] := (c.val "-cols").splitOn "," |>.mapM positiveCol
    | return helpErr "\n*****ERROR: Specify 4 columns for overlap calculation. *****\n"
  return transformLines (cleanLines (c.input "-i")) fun n line => do
    let fields := line.splitOn "\t"
    if (max (max s₁ e₁) (max s₂ e₂)) > fields.length then
      throw (expansionError "Requested column number exceeds number of columns." n)
    let coord := fun k => integerPrefix (atS fields (k-1))
    let ov := min (coord e₁) (coord e₂) - max (coord s₁) (coord s₂)
    return [line ++ "\t" ++ toString ov]

private abbrev Span := Int × Int

private def blockSpans (r : Rec) : Except String (List Span) := do
  let fs := r.fields
  let some n := (atS fs 9).toNat? | throw "Error: invalid BED12 block count.\n"
  let some sizes := (commaFields (atS fs 10)).mapM String.toInt?
    | throw "Error: invalid BED12 block sizes.\n"
  let some starts := (commaFields (atS fs 11)).mapM String.toInt?
    | throw "Error: invalid BED12 block starts.\n"
  if starts.length != n || sizes.length != n then
    throw "Error: found wrong block counts while splitting entry.\n"
  return starts.zipWith (fun rel len => (r.start+rel, r.start+rel+len)) sizes

private def bed12ToBed6 (c : Ctx) : Res :=
  transformLines (dataLines (c.input "-i")) fun _ line => do
    let some r := parseRec line | throw "Error: Input record is not in BED12 format.\n"
    let blocks ← if r.fields.length < 12 || r.kind != "bed" then pure [(r.start,r.stop)] else blockSpans r
    let numbered := c.has "-n"
    return blocks.zipIdx.map fun ((lo,hi),i) =>
      let score := if numbered then toString (if r.strand == "-" then blocks.length-i else i+1) else atS r.fields 4
      tab [r.chrom, toString lo, toString hi, atS r.fields 3, score, atS r.fields 5]

private def location (chrom : String) (lo hi : Int) : String :=
  chrom ++ ":" ++ toString lo ++ "-" ++ toString hi

private def igv (c : Ctx) : Res :=
  let session := c.val "-sess"
  let path := c.val "-path" "./"
  let sortBy := c.val "-sort"
  let slop := int (c.val "-slop")
  let pre := (if session.isEmpty then [] else ["load " ++ session]) ++ ["snapshotDirectory " ++ path]
  let steps := (c.recs "-i").flatMap fun r =>
    let label := if r.kind == "bed" then atS r.fields 3 else r.name
    let name := r.chrom ++ "_" ++ toString r.start ++ "_" ++ toString r.stop ++
                (if c.has "-name" then "_" ++ label else "") ++
                (if slop == 0 then "" else "_slop" ++ toString slop) ++ "." ++ c.val "-img" "png"
    ["goto " ++ location r.chrom (max 0 (r.start-slop)) (r.stop+slop)] ++
      (if sortBy.isEmpty then [] else ["sort " ++ sortBy]) ++
      (if c.has "-clps" then ["collapse"] else []) ++ ["snapshot " ++ name]
  ok (lines (pre ++ steps))

private def htmlText (s : String) : String :=
  ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"

private def htmlAttr (s : String) : String :=
  ((((htmlText s).replace "\"" "&quot;").replace "'" "&#39;").replace " " "&#32;").replace "\t" "&#9;"

private def links (c : Ctx) : Res :=
  let pre := ["<html>", "\t<body>", "<title>" ++ htmlText (c.val "-i" "stdin") ++ "</title>",
    "<br>Firefox users: Press and hold the \"apple\" or \"alt\" key and click link to open in new tab.",
    "<p style=\"font-family:courier\">", "<table border=\"0\" align=\"justify\"", "<h3>BED Entries from: stdin </h3>"]
  let browser := htmlAttr (c.val "-base" "http://genome.ucsc.edu") ++ "/cgi-bin/hgTracks?org=" ++
    htmlAttr (c.val "-org" "human") ++ "&db=" ++ htmlAttr (c.val "-db" "hg18") ++ "&position="
  let rows := (c.recs "-i").flatMap fun r =>
    let href := browser ++ htmlAttr (location r.chrom r.start r.stop)
    let text := htmlText (location r.chrom (r.start+1) r.stop)
    let details := if r.kind == "gff" then (r.fields.drop 1).take 2 ++ r.fields.drop 5
                   else if r.kind == "vcf" then r.fields.drop 2 else r.fields.drop 3
    ["<tr>", "\t<td>", "\t\t<a href=" ++ href ++ ">" ++ text ++ "</a>", "\t</td>"] ++
      (details.flatMap fun v => ["\t<td>", htmlText v, "\t</td>"]) ++ ["</tr>"]
  ok (lines (pre ++ rows ++ ["</table>", "</p>", "\t</body>", "</html>"]))


private structure Feature where
  row : Rec
  lo : Int
  hi : Int
  spans : List Span
  size : Int

private def toFeature (split : Bool) (r : Rec) : Except Res Feature := do
  -- A point BED record participates on either side of its coordinate, but
  -- neither its printed coordinates nor its fields used in summaries change.
  let lo := if r.start == r.stop then r.start-1 else r.start
  let hi := if r.start == r.stop then r.stop+1 else r.stop
  let spans ← if split && r.kind == "bed" && r.fields.length >= 12 then
      (blockSpans r).mapError fail
    else pure [(lo,hi)]
  let size := spans.foldl (fun n (l,h) => n + max 0 (h-l)) 0
  return ⟨r,lo,hi,spans,size⟩

private def unidentified (file : String) : Res :=
  fail ("Error: unable to open file or unable to determine types for file " ++ file ++ "\n\n" ++
        "- Please ensure that your file is TAB delimited (e.g., cat -t FILE).\n" ++
        "- Also ensure that your file has integer chromosome coordinates in the \n" ++
        "  expected columns (e.g., cols 2 and 3 for BED).\n")

private def mapInput (c : Ctx) (key : String) : Except Res (List Feature) := do
  let file := c.val key "stdin"
  let mut rev := []
  let mut width := none
  let mut lineNum := 0
  let parse := if vcfInput (c.file file) then vcfLine else parseRec
  for line in cleanLines (c.file file) do
    lineNum := lineNum+1
    if headerLine line then continue
    let some r := parse line | throw (unidentified file)
    if let some w := width then
      if r.fields.length != w then
        throw (fail ("Error: line number " ++ toString lineNum ++ " of file " ++ file ++ " has " ++
                    toString r.fields.length ++ " fields, but " ++ toString w ++ " were expected.\n"))
    width := some r.fields.length
    if r.start < 0 || r.stop < r.start then
      throw (fail ("Error: Invalid record in file " ++ file ++ ". Record is \n" ++ line ++ "\n"))
    let f ← toFeature (c.has "-split") r
    rev := f :: rev
  return rev.reverse

private inductive StrandRule | any | same | opposite

private structure Criteria where
  strand : StrandRule
  minA : Float32
  minB : Float32
  either : Bool

private def cliError (s : String) : Res := helpErr ("\n***** ERROR: " ++ s ++ " *****\n")

private def threshold (c : Ctx) (key : String) : Except Res Float32 := do
  let err := cliError (key ++ " must be in the range (0.0, 1.0].")
  let some x := number? (c.val key "1e-9") | throw err
  let f := x.toFloat32
  if f <= 0 || f > 1 then throw err
  return f

private def criteria (c : Ctx) : Except Res Criteria := do
  if c.has "-s" && c.has "-S" then
    throw (cliError "request either -s OR -S, not both.")
  if c.has "-r" && c.has "-F" then
    throw (cliError "-r must be used solely with -f.")
  if c.has "-e" && !c.has "-f" && c.has "-F" then
    throw (cliError "-e must be used with -f.")
  let a ← threshold c "-f"
  let b ← threshold c "-F"
  let strand := if c.has "-s" then StrandRule.same else if c.has "-S" then .opposite else .any
  return ⟨strand, a, if c.has "-r" then a else b, c.has "-e"⟩

private def strandOK (rule : StrandRule) (a b : Rec) : Bool :=
  match rule with
  | .any => true
  | rule =>
    let x := if a.kind == "vcf" then "." else a.strand
    let y := if b.kind == "vcf" then "." else b.strand
    match rule with
    | .same => (x == "+" && y == "+") || (x == "-" && y == "-")
    | _ => (x == "+" && y == "-") || (x == "-" && y == "+")

-- Merge the two ordered sequences of disjoint exons. Each step consumes
-- one list head, even on a tie; introns contribute to neither denominator.
private def sharedBases (as bs : List Span) (acc : Int) : Int :=
  match as,bs with
  | u :: us,v :: vs =>
    let n := acc + max 0 (min u.2 v.2 - max u.1 v.1)
    if u.2 <= v.2 then sharedBases us (v::vs) n else sharedBases (u::us) vs n
  | _,_ => acc
termination_by as.length + bs.length

private def isHit (p : Criteria) (a b : Feature) : Bool :=
  if a.hi <= b.lo || b.hi <= a.lo || !(strandOK p.strand a.row b.row) then false
  else
    let n := sharedBases a.spans b.spans 0
    if n <= 0 then false else
    let bases := (Float.ofInt n).toFloat32
    let okA := bases / (Float.ofInt a.size).toFloat32 >= p.minA
    let okB := bases / (Float.ofInt b.size).toFloat32 >= p.minB
    if p.either then okA || okB else okA && okB

private abbrev RankMap := Std.HashMap String Nat

private def ranks (chroms : List String) : RankMap :=
  chroms.zipIdx.foldl (fun m (chr,i) => m.insert chr i) {}

private def checkSorted (features : List Feature) (file : String) (genomeFile : Option String)
    (rank : RankMap) : Except Res (List String) := do
  let mut chroms := []
  let mut seen : RankMap := {}
  let mut chrom := none
  let mut prev := 0
  let mut prevRank := 0
  for f in features do
    let r := f.row
    let disorder := fail ("Error: Sorted input specified, but the file " ++ file ++
       " has the following out of order record\n" ++ r.text ++ "\n")
    if some r.chrom == chrom then
      if r.start < prev then throw disorder
    else
      if let some g := genomeFile then
        let some id := rank.get? r.chrom | throw (fail ("Error: requested chromosome " ++ r.chrom ++
          " does not exist in the genome file " ++ g ++ ". Exiting.\n"))
        if id < prevRank then throw (fail ("Error: Sorted input specified, but the file " ++ file ++
          " has the following record with a different sort order than the genomeFile " ++ g ++
          "\n" ++ r.text ++ "\n"))
        prevRank := id
      if seen.contains r.chrom then throw disorder
      chroms := r.chrom :: chroms
      seen := seen.insert r.chrom 0
      chrom := some r.chrom
    prev := r.start
  return chroms.reverse

private def checkOrders (aChroms bChroms : List String) (bs : List Feature) (bFile : String) :
    Except Res Unit := do
  let order := ranks aChroms
  let mut prev := 0
  for name in bChroms do
    if let some i := order.get? name then
      if prev > i then
        let line := (bs.find? (fun f => f.row.chrom == name)).map (fun f => f.row.text)
        throw (fail ("ERROR: chromosome sort ordering for file " ++ bFile ++
          " is inconsistent with other files. Record was:\n" ++ line.getD name ++ "\n"))
      prev := i

private def blockedRows (project : Rec → List String) (p : Criteria) (a : Feature) (active : List Feature) : List (List String) := Id.run do
  let mut size := (0 : Int)
  let mut clips := []
  let mut rows := []
  for b in active do
    if a.hi <= b.lo || b.hi <= a.lo || !strandOK p.strand a.row b.row then continue
    size := size + b.size
    let mut hit := false
    for (l,h) in a.spans do
      for (bl,bh) in b.spans do
        let u := max l bl
        let v := min h bh
        if u < v then
          hit := true
          clips := (u,v)::clips
    if hit then rows := project b.row :: rows
  let n := (Float.ofNat (blockMeasure clips)).toFloat32
  return if n / (Float.ofInt a.size).toFloat32 >= p.minA && n / (Float.ofInt size).toFloat32 >= p.minB then rows.reverse else []

private def mapTable (project : Rec → List String) (split : Bool) (cfg : SummaryFormat) (p : Criteria) (plan : List ColumnOp)
    (as bs : List Feature) : TableOut := Id.run do
  -- Reverse then prepend to retain the database order within each chromosome.
  let db := bs.reverse.foldl (init := ({} : Std.HashMap String (List Feature))) fun m b =>
    m.insert b.row.chrom (b :: m.getD b.row.chrom [])
  let mut chrom := none
  let mut pending := []
  let mut active := []
  let mut out : TableOut := {}
  for a in as do
    if some a.row.chrom != chrom then
      chrom := some a.row.chrom
      pending := db.getD a.row.chrom []
      active := []
    -- Keep one base of lookahead/lookbehind for point records having an
    -- equal (unadjusted) start. Actual membership is always tested by isHit.
    let pastStart := fun b : Feature => b.row.start <= a.hi
    let newItems := pending.takeWhile pastStart
    pending := pending.dropWhile pastStart
    active := (active ++ newItems).filter (fun b => b.hi > a.row.start-1)
    let rows := if split then blockedRows project p a active else active.filterMap fun b => if isHit p a b then some (project b.row) else none
    let (values,warn) := evalColumns cfg plan rows
    out := ⟨tab (a.row.fields ++ values) :: out.rev, out.warn ++ warn⟩
  return out


-- Sorted-file naming checks distinguish a missing "chr" prefix from zero
-- padding of numeric chromosome names. Non-numeric contigs do not, on their
-- own, establish a zero-padding policy.
private def nameWarning (files : List (String × List Feature)) : String := Id.run do
  let mut chrStyle := none
  let mut zeroStyle := none
  for (file,rs) in files do
    for f in rs do
      let chr := f.row.chrom
      let prefixed := chr.toLower.startsWith "chr"
      let suffix := if prefixed then (chr.drop 3).toString else chr
      let msg := "***** WARNING: File " ++ file
      if chrStyle.any (· != prefixed) then
        return msg ++ " has inconsistent naming convention for record:\n" ++ f.row.text ++ "\n\n"
      chrStyle := some prefixed
      if suffix.toNat?.isSome && suffix != "0" then
        let padded := suffix.startsWith "0"
        if zeroStyle.any (· != padded) then
          return msg ++ " has a record where naming convention (leading zero) is inconsistent with other files:\n" ++
            f.row.text ++ "\n\n"
        zeroStyle := some padded
  return ""

private def mapCmd (c : Ctx) : Res := finishResult do
  if !c.has "-b" then return cliError "A database file (-b) must be specified."
  let p ← criteria c
  let as ← mapInput c "-a"
  let bs ← mapInput c "-b"
  let alignment := c.alignmentFile (c.val "-b")
  let project := fun (r : Rec) => if alignment then r.fields.drop 12 else r.fields
  let plan ← columnPlan (c.val "-c" "5") (c.val "-o" "sum") (c.val "-b")
    (if alignment then some 11 else bs.head?.map fun f => f.row.fields.length)
  let gFile := if c.has "-g" then some (c.val "-g") else none
  let rank := ranks (c.genome.map Prod.fst)
  let aChroms ← checkSorted as (c.val "-a" "stdin") gFile rank
  let bChroms ← checkSorted bs (c.val "-b") gFile rank
  if gFile.isNone then checkOrders aChroms bChroms bs (c.val "-b")
  let heading := if c.has "-header" then headers (c.input "-a") else []
  let result := (mapTable project (c.has "-split") (summaryFormat c) p plan as bs).finish heading
  let note := if c.has "-nonamecheck" || as.isEmpty || bs.isEmpty then "" else
    nameWarning [(c.val "-a" "stdin", as.take 1), (c.val "-b", bs), (c.val "-a" "stdin", as.drop 1)]
  return {result with err := note ++ result.err ++ note}


private def optionsFor (cmd : String) : List String × List String :=
  match cmd with
  | "groupby" => (["-i","-g","-grp","-c","-opCol","-opCols","-o","-op","-ops",
                    "-prec","-delim","-null","-iobuf"],
                  ["-full","-header","-inheader","-outheader","-ignorecase","-nobuf"])
  | "map" => (["-a","-b","-c","-o","-f","-F","-g","-null","-delim","-prec","-iobuf"],
               ["-r","-e","-s","-S","-split","-sorted","-bed","-header","-nobuf","-nonamecheck"])
  | "expand" => (["-i","-c"],[])
  | "overlap" => (["-i","-cols"],[])
  | "bed12tobed6" => (["-i"],["-n"])
  | "links" => (["-i","-base","-org","-db"],[])
  | "igv" => (["-i","-path","-sess","-sort","-slop","-img"],["-clps","-name"])
  | _ => ([],[])

-- Validate option arities separately from command computation. Code 2 is the
-- parent's request to render the command's help along with this diagnostic.
private def argIssue (c : Ctx) : Option Res :=
  let cmd := c.cmd
  let (parameters,switches) := optionsFor cmd
  let modern := cmd == "map" || cmd == "groupby"
  let diagnostic := fun (s : String) => helpErr ((if modern then "\n***** ERROR: " else "\n*****ERROR: ") ++ s ++ " *****\n")
  let rec scan : List String → Option Res
    | [] => none
    | k :: rest =>
      if switches.contains k then scan rest
      else if parameters.contains k then
        match rest with
        | [] => some (diagnostic (k ++ " requires a value."))
        | x :: xs =>
          if parameters.contains x || switches.contains x then some (diagnostic (k ++ " requires a value."))
          else scan xs
      else some (diagnostic ("Unrecognized parameter: " ++ k))
  if cmd == "map" && (c.vals "-b").length > 1 then
    some (cliError "Multiple database files currently not supported for map.")
  else scan (if c.args.head? == some cmd then c.args.drop 1 else c.args)


def run (c : Ctx) : Res :=
  if let some err := argIssue c then err else
  match c.cmd with
  | "map" => mapCmd c
  | "groupby" => groupBy c
  | "expand" => expand c
  | "overlap" => rowOverlap c
  | "bed12tobed6" => bed12ToBed6 c
  | "igv" => igv c
  | "links" => links c
  | _ => fail ("Unknown column command: " ++ c.cmd ++ "\n")

end Bed.Columns



