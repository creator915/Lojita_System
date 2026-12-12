import Aln.Core
namespace Aln.Export
open Aln.Core

-- Accumulate records in reverse so that shared destinations (including "-")
-- retain the order of emission and are only opened once by the caller.
abbrev Writes := List (String × String)

def finish (paths : Strs) (ws : Writes) (r : Resp) : Resp := Id.run do
  let mut result := r
  for p in paths.eraseDups do
    if p != "/dev/null" then
      let chunks := ws.filterMap fun (k,s) => if k == p then some s else none
      result := result.put p (String.join chunks.reverse)
  return result

def side (r : Rec) : Nat :=
  match r.flag &&& 192 with
  | 64 => 1
  | 128 => 2
  | _ => 0

def selectTags (o : Opts) (tags : Strs) : Strs :=
  let wanted := (o.all "T").flatMap (·.splitOn ",")
  let all := wanted.contains "*" || wanted.contains ""
  tags.filter fun t =>
    let k := take t 2
    all || wanted.contains k || (o.has "t" && ["RG","BC","QT"].contains k)

def rev (s : String) := String.ofList s.toList.reverse

def render (o : Opts) (fa suffixOn : Bool) (r : Rec) (bc : String) : String := Id.run do
  let i := side r
  let mut name := (if fa then ">" else "@") ++ r.name
  if suffixOn && i != 0 then name := name ++ "/" ++ toString i
  if o.has "i" then
    let idx := String.ofList (bc.toList.map fun ch => if ch.isAlpha then ch else '+')
    name := name ++ " " ++ toString (max i 1) ++ (if r.has 512 then ":Y:0:" else ":N:0:") ++
      (if idx.isEmpty then "0" else idx)
  name := tabs (name :: selectTags o r.tags)
  let s := if r.seq == "*" then "" else r.seq.toUpper
  let s := if r.has 16 then revComp s else s
  if fa then return unlines [name,s]
  let q := if o.has "O" then r.tag "OQ" r.qual else r.qual
  let q := if q == "*" then String.ofList (List.replicate s.length ('B'))
           else if r.has 16 then rev q else q
  return unlines [name,s,"+",q]

def indexParts (fmt bc qt : String) : List (String × String) := Id.run do
  let mut mode := 'n'
  let mut ds := ""
  let mut off := 0
  let mut parts := []
  for ch in fmt.toList ++ ['!'] do
    if ch.isDigit || ch == '*' then ds := ds.push ch
    else
      if ds != "" then
        let n := if ds == "*" then ((drop bc off).toList.takeWhile Char.isAlpha).length else nat ds
        if mode == 'i' then
          parts := (take (drop bc off) n, take (drop qt off) n) :: parts
        off := off + n + (if ds == "*" then 1 else 0)
      mode := ch
      ds := ""
  return parts.reverse

-- One representative per category in a contiguous name group.
structure Group where
  name : String := ""
  other : Option Rec := none
  first : Option Rec := none
  second : Option Rec := none

def prefer (old : Option Rec) (r : Rec) : Option Rec :=
  match old with
  | none => some r
  | some x => if x.qual == "*" && r.qual != "*" then some r else old

def Group.add (g : Group) (r : Rec) : Group :=
  match side r with
  | 1 => {g with name := r.name, first := prefer g.first r}
  | 2 => {g with name := r.name, second := prefer g.second r}
  | _ => {g with name := r.name, other := prefer g.other r}

def dest (o : Opts) (i : Nat) :=
  o.get (toString i) (if i == 0 then "-" else o.get "o" "-")

def emit (o : Opts) (fa suffixOn : Bool) (g : Group) (acc : Writes × Nat) :
    Writes × Nat := Id.run do
  let mut (ws, count) := acc
  let singleton := g.first.isSome != g.second.isSome && o.has "s"
  if singleton then count := count + 1
  let rs := [g.first,g.second,g.other].filterMap id
  let tag := o.get "barcode-tag" "BC"
  let src := rs.find? fun r => r.tag tag != ""
  let bc := (src.map (·.tag tag)).getD ""
  for r in rs do
    let p := if singleton && side r != 0 then o.get "s" else dest o (side r)
    ws := (p, render o fa suffixOn r (r.tag tag bc)) :: ws
  if let some r := src then
    let qt := r.tag (o.get "quality-tag" "QT")
    let parts := indexParts (o.get "index-format") bc qt
    for (s,q) in parts, key in ["i1","i2"] do
      if o.has key then
        let ix : Rec := {name := r.name, seq := s, qual := if q.length == s.length then q else "*"}
        ws := (o.get key,render o fa false ix bc) :: ws
  return (ws,count)

def matchesTag (r : Rec) (d : String) (allowed : Option Strs) : Bool :=
  let key := take d 2
  let val := r.tag key
  match allowed with
  | some xs => xs.contains val
  | none => if d.length == 2 then r.tags.any (·.startsWith (key ++ ":")) else val == drop d 3

def outputReads (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let o := parse c.args "012osfFGTvc@dD" ["i1","i2","barcode-tag","quality-tag","index-format",
      "reference","input-fmt","input-fmt-option","threads","verbosity","rf","incl-flags"]
      [("incl-flags","rf"),("require-flags","f"),("excl-flags","F"),("exclude-flags","F")]
  let cmd := "samtools " ++ c.cmd ++ ": "
  if o.missing != "" then return fail (cmd ++ "option requires an argument -- '" ++ o.missing ++ "'\n")
  if o.pos.length > 1 then return fail (cmd ++ "Too many arguments.\n")
  for (k,v) in o.opts do
    if ["f","F","G","rf"].contains k && (flag? v).isNone then
      return fail (cmd ++ "Invalid flag '" ++ v ++ "'\n")
  let mask := fun k d => (flag? (o.get k d)).getD 0
  let incl := mask "f" "0"
  let excl := mask "F" "0x900"
  let skip := mask "G" "0"
  let anyOf := mask "rf" "0"
  let mut allowed := none
  if o.has "D" then
    let path := drop (o.get "D") 3
    if !c.exists path then return fail (cmd ++ "Failed to open " ++ path ++ "\n")
    allowed := some (lines (c.read path))
  if (o.has "i1" || o.has "i2") && !o.has "index-format" then
    return fail (cmd ++ "You must specify an index format with --index-format\n")
  if !c.exists o.file then
    return fail (openErr o.file ++ "samtools bam2fq: Cannot read file \"" ++ o.file ++ "\": No such file or directory\n")
  let a := loadSam o.file
  if a.header.isEmpty && a.reads.isEmpty && a.bad == 0 then
    return fail (a.warn ++ "Failed to read header for \"" ++ o.file ++ "\"\n")
  let suffixOn := o.has "N" || !(o.has "n" || o.has "1" || o.has "2" || o.has "o")
  let flush := emit o (c.cmd == "fasta") suffixOn
  let mut g : Group := {}
  let mut n := 0
  let mut acc := ([],0)
  for r in a.reads do
    if r.flag &&& incl != incl || r.has excl || (skip != 0 && r.flag &&& skip == skip) ||
       (anyOf != 0 && !r.has anyOf) then continue
    if o.has "d" && !matchesTag r (o.get "d") none then continue
    if o.has "D" && !matchesTag r (o.get "D") allowed then continue
    n := n+1
    if g.name != r.name then
      acc := flush g acc
      g := {}
    g := g.add r
  let (ws,count) := flush g acc
  let paths := [dest o 0,dest o 1,dest o 2] ++
    (["s","i1","i2"].filter o.has).map fun k => o.get k
  let sortWarn := if a.header.any (·.contains "SO:coordinate") then cmd ++ "Coordinate sorted file.  Read pairs may be out of order\n" else ""
  let err := sortWarn ++ a.warn ++ "[M::bam2fq_mainloop] discarded " ++ toString count ++ " singletons\n" ++
    "[M::bam2fq_mainloop] processed " ++ toString n ++ " reads\n"
  if a.bad != 0 then
    return fail (sortWarn ++ a.warn ++ "samtools bam2fq: Failed to read bam record\nsamtools bam2fq: Error writing to FASTx files.: No such file or directory\n[M::bam2fq_mainloop] discarded " ++ toString count ++ " singletons\n[M::bam2fq_mainloop] processed " ++ toString n ++ " reads\n")
  return finish paths ws {err}

-- Parse wrapped text records; after '+' a line starting with '@' is data.
def parseText (o : Opts) (text : String) : Option (List Rec) := do
  let mut ls := lines text
  let mut rs := []
  for _ in [:ls.length] do
    let h :: rest := ls | break
    ls := rest
    if h == "" then continue
    if !(h.startsWith "@" || h.startsWith ">") then none
    let words := (((drop h 1).replace "\t" " ").splitOn " ").filter (· != "")
    let name :: comments := words | none
    let seg := if name.endsWith "/1" then 77 else if name.endsWith "/2" then 141 else 4
    let name := if seg == 4 then name else take name (name.length - 2)
    let mut flag := seg
    let mut tags := selectTags o (comments.filter fun t =>
      t.length >= 5 && take (drop t 2) 1 == ":" && take (drop t 4) 1 == ":")
    if o.has "C" || o.has "casava" || o.has "i" then
      if let [idx,qc,_,bc] := (comments.headD "").splitOn ":" then
        if idx == "1" then flag := 77
        if idx == "2" then flag := 141
        if qc == "Y" then flag := flag ||| 512
        if bc != "0" && bc != "" then tags := tags ++ [o.get "barcode-tag" "BC" ++ ":Z:" ++ bc]
    let fq := h.startsWith "@"
    let mut seq := ""
    let mut plus := false
    for line in ls do
      if !fq && (line.startsWith ">" || line.startsWith "@") then break
      ls := ls.drop 1
      if fq && line.startsWith "+" then
        plus := true
        break
      seq := seq ++ trim line
    let mut qual := ""
    if fq then
      if !plus then none
      for line in ls do
        if qual.length >= seq.length then break
        qual := qual ++ line
        ls := ls.drop 1
      if qual.length != seq.length then none
    let s := String.ofList (seq.toUpper.toList.map fun ch =>
      if "=ACMGRSVTWYHKDBN".contains ch then ch else 'N')
    let r : Rec := {name,flag,tags, seq := if s == "" then "*" else s,
                    qual := if qual == "" then "*" else qual}
    rs := r :: rs
  return rs.reverse

def mark (r : Rec) (i : Nat) : Rec :=
  let f := if i == 1 then 77 else if i == 2 then 141 else 4
  {r with flag := f ||| (r.flag &&& 512)}

def importText (c : Ctx) : Resp := Id.run do
  let o := parse c.args "012sorRT@O" ["output-fmt","output-fmt-option","input-fmt",
    "input-fmt-option","threads","reference","verbosity","order","barcode-tag","quality-tag","i1","i2"]
    [("output","o")]
  let cmd := "samtools import: "
  if o.missing != "" then return fail (cmd ++ "option requires an argument -- '" ++ o.missing ++ "'\n")
  if o.pos.length > 2 then return fail (cmd ++ "Too many input files\n")
  let mut header := ["@HD\tVN:1.6\tSO:unsorted\tGO:query"]
  let recipe := if o.has "0" then " -0 unpaired.fastq"
    else if o.pos.length == 2 || (o.has "1" && o.has "2") then " -1 R1.fastq -2 R2.fastq"
    else if o.has "1" then " -1 R1.fastq" else if o.has "2" then " -2 R2.fastq" else " -n -o paired.fastq"
  header := header ++ ["@CO\tReverse with: samtools fastq" ++ recipe ++
    (if o.has "i" then " -i --index-format 'i*i*'" else "")]
  if !o.has "no-PG" then header := pg c header
  let mut rg := ""
  if o.has "r" || o.has "R" then
    let s := if o.has "R" then "ID:" ++ o.get "R" else (tabs (o.all "r")).replace "\\t" "\t"
    let h := if s.startsWith "@RG" then s else "@RG\t" ++ s
    rg := field (h.splitOn "\t") "ID:"
    if rg == "" then return fail (cmd ++ "Invalid read group line\n")
    header := header ++ [h]
  let mut ins := (["0","s","1","2","i1","i2"].filter o.has).map fun k => (k,o.get k)
  match o.pos with
  | [a,b] => ins := ins ++ [("1",a),("2",b)]
  | [a] => ins := ins ++ [("single",a)]
  | _ => if ins.isEmpty then ins := [("single","-")]
  let mut sources := []
  for (k,p) in ins do
    if !c.exists p then
      return fail (openErr p ++ cmd ++ "Cannot open file \"" ++ p ++ "\": No such file or directory\n")
    let some rs := parseText o (c.read p) | return fail (cmd ++ "Error reading file \"" ++ p ++ "\"\n")
    sources := (k,rs) :: sources
  let get := fun (k : String) => (sources.lookup k).getD []
  let paired := (sources.lookup "1").isSome && (sources.lookup "2").isSome
  if paired && (get "1").length != (get "2").length then
    return fail (cmd ++ "Input files have differing numbers of records\n")
  let mut groups := []
  for r in get "0" do groups := [mark r 0] :: groups
  for r in get "s" ++ get "single" do groups := [r] :: groups
  if paired then
    for a in get "1", b in get "2" do
      groups := [mark a 1,mark b 2] :: groups
  else
    for a in get "1" do groups := [if a.has 1 then a else mark a 1] :: groups
    for b in get "2" do groups := [mark b 2] :: groups
  let mut inter := get "i"
  for _ in [:inter.length] do
    let a :: b :: rest := inter | break
    groups := [mark a 1,mark b 2] :: groups
    inter := rest
  if !inter.isEmpty then return fail (cmd ++ "Missing second read\n")
  let mut output := []
  let mut i1 := get "i1"
  let mut i2 := get "i2"
  let mut order := 0
  for group in groups.reverse do
    let indices := [i1.head?,i2.head?].filterMap id
    i1 := i1.drop 1
    i2 := i2.drop 1
    for r in group do
      let mut tags := r.tags
      if rg != "" then tags := tags ++ ["RG:Z:" ++ rg]
      if !indices.isEmpty then
        tags := tags ++ [o.get "barcode-tag" "BC" ++ ":Z:" ++ String.intercalate "-" (indices.map Rec.seq)]
        if indices.all (·.qual != "*") then
          tags := tags ++ [o.get "quality-tag" "QT" ++ ":Z:" ++ String.intercalate " " (indices.map Rec.qual)]
      if o.has "order" then tags := tags ++ [o.get "order" ++ ":i:" ++ toString order]
      output := {r with tags}.line :: output
      order := order+1
  return Resp.put {} (o.get "o" "-") (unlines (header ++ output.reverse))

def run (c : Ctx) (loadSam : String → Sam) : Resp :=
  if c.cmd == "import" then importText c else outputReads c loadSam

end Aln.Export
