import Scc.Types
import Scc.McpJson
import Scc.FmtCost
import Scc.FmtNum
namespace Scc.McpReport

open Scc.Types Scc.McpJson

structure Options where
  path : String := "."
  sort : String := "files"
  byFile : Bool := false
  limit : Int := 10
  includeExt : String := ""
  excludeExt : String := ""
  noDuplicates : Bool := false
  noMinGen : Bool := false
  locomo : Bool := false
  preset : String := "medium"
  deriving Inhabited

-- A JSON number need not have integer syntax. Truncate toward zero as a
-- list bound, without constructing an unbounded power of ten for exponents.
private def listBound (v : Value) : Int := Id.run do
  let .num raw := v | return 10
  let neg := raw.startsWith "-"
  let s := if neg then (raw.drop 1).toString else raw
  let parts := s.toLower.splitOn "e"
  let mantissa := ((parts.head?).getD "").splitOn "."
  let exponentStr := ((parts[1]?).getD "0")
  let exponentStr := if exponentStr.startsWith "+" then (exponentStr.drop 1).toString else exponentStr
  let exponent := exponentStr.toInt?.getD 0
  let integral := mantissa.head?.getD ""
  let allDigits := (integral ++ (mantissa[1]?).getD "").toList
  let place := Int.ofNat integral.length + exponent
  let kept := (allDigits.take place.toNat).dropWhile (· == '0')
  if kept.isEmpty then return 0
  let zeros := place.toNat - allDigits.length
  let n := if kept.length + zeros > 20 then 10^20
    else ((String.ofList kept).toNat?.getD 0)*10^zeros
  return if neg then -(Int.ofNat n) else Int.ofNat n

def Options.decode (v : Value) : Options :=
  { path := (v.get "path").stringD "."
    sort := (v.get "sort").stringD "files"
    byFile := (v.get "by_file").trueValue
    limit := listBound (v.get "limit")
    includeExt := (v.get "include_ext").stringD
    excludeExt := (v.get "exclude_ext").stringD
    noDuplicates := (v.get "no_duplicates").trueValue
    noMinGen := (v.get "no_min_gen").trueValue
    locomo := (v.get "locomo").trueValue
    preset := (v.get "locomo_preset").stringD "medium" }

def Options.config (o : Options) (absolute : String) : Config :=
  { paths := [absolute]
    opts := [("sort", o.sort), ("limit", toString o.limit)] ++
      (if o.byFile then [("by-file", "true")] else []) ++
      (if o.includeExt.isEmpty then [] else [("include-ext", o.includeExt)]) ++
      (if o.excludeExt.isEmpty then [] else [("exclude-ext", o.excludeExt)]) ++
      (if o.noDuplicates then [("no-duplicates", "true")] else []) ++
      (if o.noMinGen then [("no-min-gen", "true")] else []) ++
      (if o.locomo then [("locomo", "true"), ("locomo-preset", o.preset)] else []) }

def absolutePath (base path : String) : String :=
  let joined := if path.startsWith "/" then path else base ++ "/" ++ path
  let parts := (joined.splitOn "/").foldl (fun (st : List String) part =>
    if part.isEmpty || part == "." then st
    else if part == ".." then st.drop 1
    else part :: st) []
  "/" ++ String.intercalate "/" parts.reverse

structure Target where
  cwd : String
  path : String
  directory : Bool

private def location (t : Target) (f : FileStat) : String :=
  let raw := if f.location.isEmpty then f.filename else f.location
  if raw.startsWith "/" then absolutePath t.cwd raw
  else if !t.directory then t.path
  else
    let fromCwd := absolutePath t.cwd raw
    if fromCwd.startsWith (t.path ++ "/") then fromCwd else absolutePath t.path raw

private def counts (s : Counts) : List (String × Value) :=
  [("lines", natVal s.lines), ("code", natVal s.code), ("comment", natVal s.comment),
   ("blank", natVal s.blank), ("complexity", natVal s.complexity), ("bytes", natVal s.bytes)]

private def fileObject (t : Target) (f : FileStat) : Value :=
  let loc := location t f
  .obj ([("location", .str loc), ("filename", .str (if f.filename.isEmpty then fname loc else f.filename)),
         ("language", .str f.lang)] ++ counts f.toCounts)

private def before (sort : String) (a b : FileStat) : Bool :=
  let wa := weight sort a.toCounts a.lines
  let wb := weight sort b.toCounts b.lines
  wa > wb || (wa == wb && (a.filename < b.filename ||
    (a.filename == b.filename && a.location <= b.location)))

private def langObject (o : Options) (t : Target) (g : Group) : Value :=
  let summary := [("name", Value.str g.name), ("files", natVal g.files.length)] ++ counts g.toCounts
  if !o.byFile then .obj summary
  else
    let sorted := g.files.mergeSort (before o.sort)
    let shown := if o.limit < 0 then sorted else sorted.take o.limit.toNat
    .obj (summary ++ [("fileList", .arr (shown.map (fileObject t)))])

def report (o : Options) (t : Target) (fs : List FileStat)
    (locomoValue : Option Value := none) : Value :=
  let langs := groups (o.config t.path) fs
  let total := langs.foldl (fun (s : Counts) g => s.plus g.toCounts) {}
  let m := Scc.FmtCost.cocomo {} total.code
  let num := fun v => Value.num (Scc.FmtNum.shortest v)
  let cost : Value := .obj [("estimatedCost",num m.cost),("estimatedScheduleMonths",num m.schedule),("estimatedPeople",num m.people)]
  let base : List (String × Value) := [("path", .str t.path), ("languages", .arr (langs.map (langObject o t))),
        ("totals", .obj ([("files", natVal fs.length)] ++ counts total)),
        ("cocomo", cost)]
  let model := if o.locomo then [("locomo", locomoValue.getD .null)] else []
  .obj (base ++ model ++ [("totalFiles", natVal fs.length), ("totalLines", natVal total.lines),
        ("totalCode", natVal total.code)])

end Scc.McpReport

