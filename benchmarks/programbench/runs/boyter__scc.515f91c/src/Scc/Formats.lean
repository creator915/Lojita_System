import Scc.Types
import Scc.FmtNum
import Scc.FmtCost
namespace Scc.Formats

open Scc.Types Scc.FmtNum Scc.FmtCost

private def n (x : Nat) := toString x

def ulocOn (cfg : Config) := cfg.flag "uloc" || cfg.flag "dryness"

def uloc (cfg : Config) (f : FileStat) : Nat := if ulocOn cfg && f.bytes != 0 then distinctCount f.uniqueLines else 0
def groupUloc (cfg : Config) (g : Group) : Nat := if ulocOn cfg then g.uloc else 0

def total (fs : List FileStat) : Counts := fs.foldl (fun a f => a.plus f.toCounts) {}

private def primarySort (s : String) : String :=
  match s.toLower with
  | "lang" | "langs" | "language" | "languages" | "names" => "name"
  | "byte" => "bytes"
  | k => k

def orderedGroups (cfg : Config) (fs : List FileStat) : List Group :=
  groups {cfg with opts := ("sort",primarySort (cfg.get "sort" "files")) :: cfg.opts} fs

private def hexDigit (x : Nat) : Char :=
  if x < 10 then Char.ofNat (48+x) else Char.ofNat (87+x)

def jsonChar (c : Char) : String :=
  let i := c.toNat
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\t' => "\\t"
  | '\r' => "\\r"
  | '<' => "\\u003c"
  | '>' => "\\u003e"
  | '&' => "\\u0026"
  | _ =>
    if i == 8 then "\\b" else if i == 12 then "\\f"
    else if i < 32 then "\\u00" ++ String.ofList [hexDigit (i/16),hexDigit (i%16)]
    else if i == 0x2028 then "\\u2028" else if i == 0x2029 then "\\u2029"
    else String.singleton c

def quote (s : String) : String := "\"" ++ String.join (s.toList.map jsonChar) ++ "\""

def arr (values : List String) : String := "[" ++ String.intercalate "," values ++ "]"
def members (fields : List (String × String)) : String :=
  String.intercalate "," (fields.map fun (k,v) => "\"" ++ k ++ "\":" ++ v)
def obj (fields : List (String × String)) : String := "{" ++ members fields ++ "}"

def countsFields (s : Counts) : List (String × String) :=
  [("Lines", n s.lines), ("Code", n s.code), ("Comment", n s.comment), ("Blank", n s.blank),
   ("Complexity", n s.complexity)]

def jsonFile (cfg : Config) (f : FileStat) := obj <|
  [("Language",quote f.lang),("PossibleLanguages",arr (f.possible.map quote)),("Filename",quote f.filename),
   ("Extension",quote f.ext),("Location",quote f.location),("Symlocation",quote f.symlocation),
   ("Bytes",n f.bytes)] ++ countsFields f.toCounts ++
  [("WeightedComplexity","0"),("Hash",if cfg.flag "no-duplicates" then "{}" else "null"),
   ("Binary",toString f.binary),("Minified",toString f.minified),("Generated",toString f.generated),
   ("EndPoint","0"),("Uloc",n (uloc cfg f))]

def jsonGroup (cfg : Config) (g : Group) := obj <|
  [("Name",quote g.name),("Bytes",n g.bytes),("CodeBytes","0")] ++ countsFields g.toCounts ++
  [("Count",n g.files.length),("WeightedComplexity","0"),
   ("Files",if cfg.flag "by-file" then arr (g.files.map (jsonFile cfg)) else "[]"),
   ("LineLength","null"),("ULOC",n (groupUloc cfg g))]

def locoOn (cfg : Config) := cfg.flag "locomo" || cfg.flag "cost-comparison"

def json2 (cfg : Config) (s : Counts) (summary : String) : String :=
  let c := cocomo cfg s.code
  let basic := [("languageSummary",summary), ("estimatedCost",shortest c.cost),
                ("estimatedScheduleMonths",shortest c.schedule), ("estimatedPeople",shortest c.people)]
  let fields := if !locoOn cfg then basic else
    let m := locomo cfg s.code s.complexity
    basic ++ [("estimatedLLMCost",shortest m.cost),("estimatedLLMInputTokens",shortest m.input),
       ("estimatedLLMOutputTokens",shortest m.output),("estimatedLLMGenerationSeconds",shortest m.generation),
       ("estimatedLLMReviewHours",shortest m.review),("estimatedLLMPreset",quote m.preset),
       ("estimatedLLMAverageComplexityMultiplier",shortest m.multiplier),("estimatedLLMCycles",shortest m.cycles)]
  if fields.any (fun f => ["NaN","+Inf","-Inf"].contains f.2) then "" else obj fields

private def csvQuoted (s : String) := "\"" ++ s.replace "\"" "\"\"" ++ "\""

def csvSpace (c : Char) : Bool :=
  let u := c.toNat
  (u >= 9 && u <= 13) || u == 32 || [0x85,0xa0,0x1680,0x2028,0x2029,0x202f,0x205f,0x3000].contains u ||
    (u >= 0x2000 && u <= 0x200a)

def csvField (s : String) : String :=
  if s == "\\." || s.toList.any (fun c => [',','"','\r','\n'].contains c) ||
      (s.toList.head?.any csvSpace) then csvQuoted s else s

private def csvNums (s : Counts) : List String :=
  [s.lines,s.code,s.comment,s.blank,s.complexity,s.bytes].map n

private def csvLine (a : List String) := String.intercalate "," a ++ "\n"

def csvFile (cfg : Config) (stream : Bool) (f : FileStat) : String :=
  let fields := if stream then [f.lang,csvQuoted f.location,csvQuoted f.filename]
                else [f.lang,f.location,f.filename].map csvField
  csvLine (fields ++ csvNums f.toCounts ++ [n (uloc cfg f)])

def csv (cfg : Config) (fs : List FileStat) (stream : Bool) : String :=
  if stream then
    "Language,Provider,Filename,Lines,Code,Comments,Blanks,Complexity,Bytes,Uloc\n" ++
    String.join (fs.map (csvFile cfg true))
  else if cfg.flag "by-file" then
    let key := (cfg.get "sort" "files").toLower
    let k := primarySort key
    let sorted := fs.mergeSort fun a b =>
      if ["lang","langs","language","languages"].contains key then a.lang <= b.lang
      else if ["blank","blanks","line","lines","code","comment","comments","complexity","bytes"].contains k then
        weight k a.toCounts 0 >= weight k b.toCounts 0
      else a.filename <= b.filename
    "Language,Provider,Filename,Lines,Code,Comments,Blanks,Complexity,Bytes,ULOC\n" ++
       String.join (sorted.map (csvFile cfg false))
  else
    "Language,Lines,Code,Comments,Blanks,Complexity,Bytes,Files,ULOC\n" ++
      String.join ((orderedGroups cfg fs).map fun g => csvLine <|
        [csvField g.name] ++ csvNums g.toCounts ++ [n g.files.length, n (groupUloc cfg g)])

def metricHeader : String :=
  "# TYPE scc_files gauge\n# HELP scc_files Number of sourcecode files.\n" ++
  "# TYPE scc_lines gauge\n# HELP scc_lines Number of lines.\n" ++
  "# TYPE scc_code gauge\n# HELP scc_code Number of lines of actual code.\n" ++
  "# TYPE scc_comments gauge\n# HELP scc_comments Number of comments.\n" ++
  "# TYPE scc_blanks gauge\n# HELP scc_blanks Number of blank lines.\n" ++
  "# TYPE scc_complexity gauge\n# HELP scc_complexity Code complexity.\n" ++
  "# TYPE scc_bytes gauge\n# UNIT scc_bytes bytes\n# HELP scc_bytes Size in bytes.\n"

def metricLine (label kind : String) (val : Nat) : String :=
  "scc_" ++ kind ++ "{" ++ label ++ "} " ++ n val ++ "\n"

def metricLines (label : String) (s : Counts) : String := String.join <|
  (["lines","code","comments","blanks","complexity","bytes"].zip
    [s.lines,s.code,s.comment,s.blank,s.complexity,s.bytes]).map (fun (k,v) => metricLine label k v)

def metrics (cfg : Config) (fs : List FileStat) : String := metricHeader ++
  if cfg.flag "by-file" then
    String.join (fs.map fun f => metricLines ("language=\"" ++ f.lang ++ "\",file=\"" ++ f.location ++ "\"") f.toCounts) ++ "# EOF\n"
  else String.join ((orderedGroups cfg fs).map fun g =>
    let lbl := "language=\"" ++ g.name ++ "\""
    metricLine lbl "files" g.files.length ++ metricLines lbl g.toCounts)

def elapsed (cfg : Config) (empty : Bool) : Float :=
  optionF cfg "elapsed" (if empty then 0 else 0.001)

def yamlFloat (f : Float) : String :=
  match shortest f true with
  | "NaN" => ".nan"
  | "+Inf" => ".inf"
  | "-Inf" => "-.inf"
  | s => s

private def yamlEscape (c : Char) : String :=
  let u := c.toNat
  if u == 0 then "\\0"
  else if u == 7 then "\\a" else if u == 8 then "\\b" else if u == 11 then "\\v"
  else if u == 12 then "\\f" else if u == 27 then "\\e"
  else if u == 9 then "\\t" else if u == 10 then "\\n" else if u == 13 then "\\r"
  else if u < 32 || u == 127 then "\\x" ++ (String.ofList [hexDigit (u/16), hexDigit (u%16)]).toUpper
  else if c == '"' then "\\\"" else if c == '\\' then "\\\\" else String.singleton c

private def yamlDouble (s : String) := "\"" ++ String.join (s.toList.map yamlEscape) ++ "\""

private def yamlNumLike (s : String) : Bool :=
  let unsigned := if s.startsWith "+" || s.startsWith "-" then (s.drop 1).toString else s
  let ds := unsigned.replace "_" ""
  if ds.startsWith "0x" then (ds.drop 2).toString.toList.all (fun c =>
    c.isDigit || "abcdef".toList.contains c)
  else if ds.startsWith "0b" then (ds.drop 2).toString.toList.all (fun c => c == '0' || c == '1')
  else if ds.startsWith "0o" then (ds.drop 2).toString.toList.all (fun c => c >= '0' && c <= '7')
  else (unsignedDecimal? ds).isSome

def yamlName (s : String) : String :=
  let l := s.toLower
  if s.isEmpty || s.toList.any (fun c => c.toNat < 32 || c.toNat == 127) ||
      ["null","~","y","n","yes","no","true","false","on","off",".nan",".inf","+.inf","-.inf"].contains l ||
      yamlNumLike l then yamlDouble s
  else if (s.toList.head?.any (fun c => "&*#!{}[],|>@`'\"%".toList.contains c || csvSpace c)) ||
      s.toList.getLast?.any csvSpace || s.contains " #" || s.contains ": " || s.endsWith ":" ||
      ["---","...","- ","? "].any (fun p => s.startsWith p) || s == "-" || s == "?" then
    "'" ++ s.replace "'" "''" ++ "'"
  else s

private def yamlBlock (s indent : String) : String :=
  let hint := if s.startsWith "\n" || s.startsWith " " then "2" else ""
  let mode := if s == "\n" || s.endsWith "\n\n" then "+" else if s.endsWith "\n" then "" else "-"
  let rows := s.splitOn "\n"
  let rows := if s.endsWith "\n" then rows.dropLast else rows
  "|" ++ hint ++ mode ++ "\n" ++ String.join (rows.map fun row =>
    (if row.isEmpty then "" else indent ++ row) ++ "\n")

def yamlLanguage (s : String) : String :=
  if s.contains "\n" || s.contains "\r" then
    if !s.toList.any (fun c => c.toNat < 32 && c != '\n') && !s.contains " \n" && !s.endsWith " " then
      "? " ++ yamlBlock s "  " ++ ": name: " ++ yamlBlock s "    "
    else "? " ++ yamlDouble s ++ "\n: name: " ++ yamlDouble s ++ "\n"
  else
    let v := yamlName s
    v ++ ":\n  name: " ++ v ++ "\n"

private def sortClass (c : Char) : Nat :=
  if c.isDigit then 1 else if c.isAlpha || c.toNat > 191 then 2 else 0

private def yamlLE : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a == b then yamlLE as bs
    else if sortClass a != sortClass b then sortClass a < sortClass b
    else if a.isDigit then
      let x := String.ofList (a :: as.takeWhile Char.isDigit)
      let y := String.ofList (b :: bs.takeWhile Char.isDigit)
      let nx := x.toNat?.getD 0
      let ny := y.toNat?.getD 0
      nx < ny || (nx == ny && x.length <= y.length)
    else a <= b

def yamlCounts (s : Counts) (count : Nat) : String :=
  "  code: " ++ n s.code ++ "\n  comment: " ++ n s.comment ++ "\n  blank: " ++ n s.blank ++
  "\n  nFiles: " ++ n count ++ "\n"

def yaml (cfg : Config) (fs : List FileStat) : String :=
  let gs := (orderedGroups cfg fs).mergeSort (fun a b => yamlLE a.name.toList b.name.toList)
  let s := total fs
  let sec := elapsed cfg fs.isEmpty
  let h := "# https://github.com/boyter/scc/\nheader:\n  url: https://github.com/boyter/scc/\n  version: 3.7.0\n" ++
     "  elapsed_seconds: " ++ yamlFloat sec ++ "\n  n_files: " ++ n fs.length ++ "\n  n_lines: " ++ n s.lines ++
     "\n  files_per_second: " ++ yamlFloat (natF fs.length / sec) ++
     "\n  lines_per_second: " ++ yamlFloat (natF s.lines / sec) ++ "\n"
  let body := if gs.isEmpty then "{}\n" else String.join (gs.map fun g =>
    yamlLanguage g.name ++ yamlCounts g.toCounts g.files.length)
  h ++ body ++ "SUM:\n" ++ yamlCounts s fs.length

def htmlRow (tag : String) (xs : List String) : String :=
  "<tr>" ++ String.join (xs.map fun s => "\n\t\t<" ++ tag ++ ">" ++ s ++ "</" ++ tag ++ ">") ++ "\n\t</tr>"

def htmlVals (s : Counts) (unique : Nat) : List String :=
  [s.lines,s.blank,s.comment,s.code,s.complexity,s.bytes,unique].map n

def sortHtmlFiles (key : String) (fs : List FileStat) : List FileStat := fs.mergeSort fun a b =>
  if key == "name" || key == "names" then a.location <= b.location else
    let k := if key == "bytes" then "lines" else key
    weight k a.toCounts a.lines >= weight k b.toCounts b.lines

def htmlGroup (cfg : Config) (g : Group) : String :=
  let row := htmlRow "th" ([g.name,n g.files.length] ++ htmlVals g.toCounts (groupUloc cfg g))
  if !cfg.flag "by-file" then row else
  let fs := sortHtmlFiles (primarySort (cfg.get "sort")) g.files
  row ++ String.join (fs.map fun f => htmlRow "td" ([f.location,""] ++ htmlVals f.toCounts (uloc cfg f)))

private def htmlMessage (xs : List String) :=
  "\n\t<tr>\n\t\t<th colspan=\"9\">" ++ String.join (xs.map (· ++ "<br>")) ++ "</th>\n\t</tr>"

def htmlTable (cfg : Config) (fs : List FileStat) : String :=
  let s := total fs
  let u := if ulocOn cfg then distinctCount (fs.flatMap (·.uniqueLines)) else 0
  let t := "<table id=\"scc-table\">\n\t<thead>" ++
     htmlRow "th" ["Language","Files","Lines","Blank","Comment","Code","Complexity","Bytes","Uloc"] ++
     "</thead>\n\t<tbody>" ++ String.join ((orderedGroups cfg fs).map (htmlGroup cfg)) ++ "</tbody>\n\t<tfoot>" ++
     htmlRow "th" (["Total",n fs.length] ++ htmlVals s u)
  let c := if cfg.flag "no-cocomo" && !cfg.flag "cost-comparison" then "" else htmlMessage (cocoText cfg (cocomo cfg s.code))
  let l := if locoOn cfg then htmlMessage (locoText cfg (locomo cfg s.code s.complexity)) else ""
  t ++ c ++ l ++ (if c.isEmpty && l.isEmpty then "</tfoot></table>" else "</tfoot>\n\t</table>")

def html (cfg : Config) (fs : List FileStat) : String :=
  "<html lang=\"en\"><head><meta charset=\"utf-8\" /><title>scc html output</title><style>table { border-collapse: collapse; }td, th { border: 1px solid #999; padding: 0.5rem; text-align: left;}</style></head><body>" ++ htmlTable cfg fs ++ "</body></html>\n"

def sqlSchema : String :=
  "create table metadata (   -- github.com/boyter/scc v 3.7.0\n" ++
  "             timestamp text,\n             Project   text,\n             elapsed_s real,\n" ++
  "             estimated_cost real,\n             estimated_schedule_months real,\n             estimated_people real);\n" ++
  "create table t        (\n             Project       text   ,\n             Language      text   ,\n" ++
  "             File          text   ,\n             File_dirname  text   ,\n             File_basename text   ,\n" ++
  "             nByte         integer,\n             nBlank        integer,\n             nComment      integer,\n" ++
  "             nCode         integer,\n             nComplexity   integer,\n             nUloc         integer    \n);"

def sqlQuote (s : String) := "'" ++ s.replace "'" "''" ++ "'"

def sqlFile (project : String) (cfg : Config) (f : FileStat) : String :=
  let base := fname f.location
  let dir := (f.location.dropEnd base.length).toString
  let cols := [project,f.lang,f.location,dir,base].map sqlQuote ++
     [f.bytes,f.blank,f.comment,f.code,f.complexity,uloc cfg f].map n
  "insert into t values(" ++ String.intercalate ", " cols ++ ");\n"

def utc (unix : Nat) : String :=
  let z := unix / 86400 + 719468
  let era := z / 146097
  let doy4 := z % 146097
  let yo := (doy4 - doy4/1460 + doy4/36524 - doy4/146096) / 365
  let doy := doy4 - (365*yo + yo/4 - yo/100)
  let mp := (5*doy + 2) / 153
  let month := if mp < 10 then mp+3 else mp-9
  let day := doy - (153*mp+2)/5 + 1
  let year := yo + 400*era + (if month <= 2 then 1 else 0)
  let two := fun k => pad 2 (n k)
  pad 4 (n year) ++ "-" ++ two month ++ "-" ++ two day ++ " " ++ two (unix / 3600 % 24) ++
    ":" ++ two (unix / 60 % 60) ++ ":" ++ two (unix % 60)

def sql (cfg : Config) (fs : List FileStat) (schema : Bool) : String :=
  let p := cfg.get "sql-project"
  let project := if p.isEmpty then (if cfg.paths.isEmpty then "." else String.intercalate "," cfg.paths) else p
  let m := cocomo cfg (total fs).code
  let now := utc (cfg.num "now" 0)
  let metaCols := ["'" ++ now ++ "'","'" ++ project ++ "'"] ++
    [elapsed cfg fs.isEmpty,m.cost,m.schedule,m.people].map (fun x => fixed x 6)
  let extra := if locoOn cfg then
      let s := total fs
      let l := locomo cfg s.code s.complexity
      let cols := ["'" ++ now ++ "'","'" ++ project ++ "'"] ++
        ([l.cost,l.input,l.output,l.generation,l.review].map (fun x => fixed x 6)) ++
        ["'" ++ l.preset ++ "'",fixed l.cycles 6]
      "\nbegin transaction;\ninsert into locomo_metadata values(" ++ String.intercalate ", " cols ++ ");\ncommit;"
    else ""
  let rows := String.join (fs.zipIdx.map fun (f,i) =>
      sqlFile project cfg f ++ (if (i+1) % 1000 == 0 then "commit;\nbegin transaction;\n" else ""))
  (if schema then sqlSchema else "") ++ "\nbegin transaction;\n" ++ rows ++
    "commit;\nbegin transaction;\ninsert into metadata values(" ++ String.intercalate ", " metaCols ++ ");\ncommit;" ++ extra

def render (fmt : String) (cfg : Config) (files : List FileStat) : String :=
  match fmt.toLower with
  | "json" => arr ((orderedGroups cfg files).map (jsonGroup cfg))
  | "json2" => json2 cfg (total files) (arr ((orderedGroups cfg files).map (jsonGroup cfg)))
  | "csv" => csv cfg files false
  | "csv-stream" => csv cfg files true
  | "cloc-yaml" => yaml cfg files
  | "openmetrics" => metrics cfg files
  | "html" => html cfg files
  | "html-table" => htmlTable cfg files
  | "sql" => sql cfg files true
  | "sql-insert" => sql cfg files false
  | _ => ""

end Scc.Formats

