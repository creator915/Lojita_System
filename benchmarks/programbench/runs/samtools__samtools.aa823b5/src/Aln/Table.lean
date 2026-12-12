import Aln.Core
namespace Aln.Table
open Aln.Core

def options (args : Strs) : Opts :=
  parse args "bCdfGlqQro"
    ["rf","ff","incl-flags","excl-flags","output-extra","output-sep","output-empty",
     "input-fmt-option","reference","verbosity"]
    [("count-orphans","A"),("illumina1.3+","6"),("bam-list","b"),("adjust-MQ","C"),
     ("max-depth","d"),("fasta-ref","f"),("exclude-RG","G"),("positions","l"),
     ("min-MQ","q"),("min-BQ","Q"),("region","r"),("ignore-RG","R"),
     ("incl-flags","rf"),("excl-flags","ff"),("output","o"),("output-BP","O"),
     ("output-MQ","s"),("ignore-overlaps-removal","x"),("disable-overlap-removal","x")]

def samples (o : Opts) (p : String) (s : Sam) : Strs :=
  let names := s.header.filterMap fun l =>
    let fs := l.splitOn "\t"
    let name := field fs "SM:"
    if fs.head? == some "@RG" && field fs "ID:" != "" && name != "" then some name else none
  if o.has "R" || names.isEmpty then [p] else names

def keep (o : Opts) (excluded : Strs) (r : Rec) : Bool :=
  let need := (flag? (o.get "rf")).getD 0
  let skip := (flag? (o.get "ff")).getD 0x704
  r.pos > 0 && r.ref != "*" && r.cigar != "*" && !r.has 4 &&
    !r.has skip && (need == 0 || r.has need) && r.mq >= o.num "q" &&
    (o.has "A" || !r.has 1 || r.has 2) && !excluded.contains (r.tag "RG")

def encode (q : Nat) : Char := Char.ofNat (33 + min 93 q)
def strand (r : Rec) (ch : Char) := if r.has 16 then ch.toLower else ch.toUpper
def star (o : Opts) (r : Rec) := if o.has "reverse-del" && r.has 16 then '#' else '*'
def base (seq : Array Char) (i : Nat) :=
  let ch := (seq[i]?.getD 'N').toUpper
  if "=ACMGRSVTWYHKDBN".contains ch then ch else 'N'

def annotation (o : Opts) (key sign body : String) : String :=
  match (o.all key).length with
  | 0 => sign ++ toString body.length ++ body
  | 1 => sign ++ toString body.length
  | _ => ""

-- Only reference-consuming runs create rows. Attach following insertions,
-- including internal pads, and the deletion preview to the preceding row.
def suffixFor (o : Opts) (r : Rec) (ref seq : Array Char) (p i : Nat)
    (rest : List (Nat × Char)) : String := Id.run do
  let mut ins := ""
  let mut del := ""
  let mut j := i
  for (n,k) in rest do
    if k == 'I' then
      for _ in [0:n] do
        ins := ins.push (strand r (base seq j))
        j := j+1
    else if k == 'P' then
      for _ in [0:n] do ins := ins.push (star o r)
    else
      if k == 'D' then
        for t in [p:p+n] do del := del.push (strand r (ref[t]?.getD 'N'))
      break
  return (if j == i then "" else annotation o "no-output-ins" "+" ins) ++
         (if del == "" then "" else annotation o "no-output-del" "-" del)

structure Hit where
  file : Nat
  pos : Nat
  read : Rec
  index : Nat
  len : Nat
  q : Nat
  glyph : Char
  mark : String
  deriving Inhabited

def expand (o : Opts) (ref : Array Char) (file : Nat) (r : Rec) : Array Hit := Id.run do
  let seq := if r.seq == "*" then #[] else r.seq.toList.toArray
  let qual := r.qual.toList.toArray
  let ops := cigarOps r.cigar
  let mut rest := ops
  let mut p := r.pos
  let mut i := 0
  let last := r.last
  let ends := !o.has "no-output-ends"
  let mut hits := #[]
  for (n,k) in ops do
    rest := rest.drop 1
    if "IS".contains k then i := i+n
    if !"M=XDN".contains k then continue
    for t in [0:n] do
      let q := if i >= seq.size then 0 else if r.qual == "*" then 255
               else (qual[i]?.getD '!').toNat - (if o.has "6" then 64 else 33)
      let b := base seq i
      let ch := if k == 'D' then star o r
        else if k == 'N' then (if r.has 16 then '<' else '>')
        else if b == '=' || (ref[p-1]?.map Char.toUpper) == some b then (if r.has 16 then ',' else '.')
        else strand r b
      let j := if "M=X".contains k then i+1 else i
      let start := if ends && p == r.pos then "^".push (encode r.mq) else ""
      let after := if t+1 == n then suffixFor o r ref seq p j rest else ""
      let stop := if ends && p == last then "$" else ""
      hits := hits.push (Hit.mk file p r i seq.size q ch ((start.push ch) ++ after ++ stop))
      p := p+1
      i := j
  return hits

def events (o : Opts) (ref : Array Char) (name : String) (reads : List (List Rec)) :=
  Id.run do
    let depth := o.num "d" 8000
    let mut hits := #[]
    for (rs,f) in reads.zipIdx do
      let mut active := []
      for r in rs do
        if r.ref != name then continue
        if depth != 0 then
          active := active.filter (fun e => e >= r.pos)
          if active.length >= depth then continue
          active := r.last :: active
        hits := hits ++ expand o ref f r
    return hits.toList.mergeSort (fun a b => a.pos <= b.pos)

-- Resolve overlapping mates before applying the base-quality threshold.
def overlaps (hs : List Hit) : List Hit := Id.run do
  let mut out : Array Hit := #[]
  for h in hs do
    let r := h.read
    if r.has 1 && r.has 2 && !r.has 8 && !"*#<>".contains h.glyph then
      let i := out.findIdx fun a => a.read.name == r.name && a.read.has 2 &&
        a.read.has 64 != r.has 64 && !"*#<>".contains a.glyph
      if let some a := out[i]? then
        let same := h.glyph.toUpper == a.glyph.toUpper
        let q := if same then min 200 (a.q + h.q) else max a.q h.q * 4 / 5
        let first := same || a.q >= h.q
        out := out.set! i {a with q := if first then q else 0}
        out := out.push {h with q := if first then 0 else q}
        continue
    out := out.push h
  return out.toList

def extra (h : Hit) (key empty : String) : String :=
  let r := h.read
  match key with
  | "QNAME" => r.name
  | "FLAG" => toString r.flag
  | "RNAME" => r.ref
  | "POS" => toString r.pos
  | "MAPQ" => toString r.mq
  | "RNEXT" => if r.mate == "=" then r.ref else r.mate
  | "PNEXT" => toString r.mpos
  | "RLEN" => toString h.len
  | _ => r.tag key empty

def columns (o : Opts) (hits : List Hit) : Strs := Id.run do
  let hs := (if o.has "x" then hits else overlaps hits).filter (·.q >= o.num "Q" 13)
  let showCol := fun (s : String) => if hs.isEmpty then "*" else s
  let mut cs := [toString hs.length, showCol (String.join (hs.map (·.mark))),
                 showCol (String.ofList (hs.map fun h => encode h.q))]
  if o.has "s" then cs := cs ++ [showCol (String.ofList (hs.map fun h => encode h.read.mq))]
  if o.has "O" then
    cs := cs ++ [showCol (String.intercalate "," (hs.map fun h => toString (h.index+1)))]
  let keys := (o.all "output-extra").flatMap (·.splitOn ",")
  for key in ["QNAME","FLAG","RNAME","POS","MAPQ","RNEXT","PNEXT","RLEN"] do
    if keys.contains key || (key == "QNAME" && o.has "output-QNAME") then
      cs := cs ++ [showCol (String.intercalate "," (hs.map fun h => extra h key "*"))]
  if o.has "output-BP-5" then
    cs := cs ++ [showCol (String.intercalate "," (hs.map fun h =>
      toString (if h.read.has 16 then h.len-h.index else h.index+1)))]
  for key in keys do
    if key.length == 2 then
      cs := cs ++ [showCol (String.intercalate (o.get "output-sep" ",")
        (hs.map fun h => extra h key (o.get "output-empty" "*")))]
  return cs

def reference (text name : String) : Array Char := Id.run do
  let mut found := false
  let mut seq := ""
  for l in lines text do
    if l.startsWith ">" then
      if found then break
      found := ((drop l 1).replace "\t" " " |>.splitOn " ").head? == some name
    else if found then seq := seq ++ trim l
  return seq.toList.toArray

def intervals (text name : String) : List (Nat × Nat) :=
  (lines text).filterMap fun l =>
    match ((l.replace "\t" " ").splitOn " ").filter (· != "") with
    | [s,p] => if s == name then some (nat p,nat p) else none
    | s::a::b::_ => if s == name then some (nat a+1,nat b) else none
    | _ => none

def render (c : Ctx) (o : Opts) (refs : List (String × Nat)) (reads : List (List Rec)) :
    String := Id.run do
  let all := (o.all "a").length
  let files := List.range reads.length
  let mut out := ""
  for (name,len) in refs do
    let ref := if o.has "f" then reference (c.read (o.get "f")) name else #[]
    let hs := events o ref name reads
    if hs.isEmpty && all < 2 then continue
    let ranges := if o.has "l" then intervals (c.read (o.get "l")) name else []
    let row := fun (p : Nat) (group : List Hit) =>
      if o.has "l" && !ranges.any (fun ab => ab.1 <= p && p <= ab.2) then ""
      else tabs ([name,toString p,String.singleton (ref[p-1]?.getD 'N')] ++
        files.flatMap (fun f => columns o (group.filter (·.file == f)))) ++ "\n"
    let mut prev := 0
    let mut group := []
    for h in hs do
      if h.pos != prev then
        if prev != 0 then out := out ++ row prev group.reverse
        if all > 0 then
          for p in [prev+1:h.pos] do out := out ++ row p []
        prev := h.pos
        group := []
      group := h::group
    if prev != 0 then out := out ++ row prev group.reverse
    if all > 0 then
      for p in [prev+1:len+1] do out := out ++ row p []
  return out

def run (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let o := options c.args
  let mut paths := o.pos
  if o.has "b" then
    let list := o.get "b"
    if !c.exists list then
      return fail ("[mpileup] failed to open " ++ list ++ ": No such file or directory\n")
    paths := ((lines (c.read list)).map trim).filter (· != "")
  for key in ["l","G","f"] do
    if o.has key && !c.exists (o.get key) then
      return fail ("[mpileup] failed to open " ++ o.get key ++ ": No such file or directory\n")
  let excluded := if o.has "G" then (lines (c.read (o.get "G"))).map trim else []
  let mut names := []
  let mut refs := []
  let mut inputs := #[]
  let mut warnings := ""
  for p in paths do
    if !c.exists p then
      return fail (openErr p ++ "[mpileup] failed to open " ++ p ++ ": No such file or directory\n")
    let s := loadSam p
    if (c.raw p).getD [] == [] then
      return fail ("[mpileup] fail to read the header of " ++ p ++ "\n")
    if o.has "r" then
      return fail ("[E::idx_find_and_load] Could not retrieve index file for '" ++ p ++
        "'\n[mpileup] fail to load index for " ++ p ++ "\n")
    if inputs.isEmpty then refs := s.refs
    names := names ++ samples o p s
    inputs := inputs.push (s.reads.filter (keep o excluded))
    warnings := warnings ++ s.warn
  let err := "[mpileup] " ++ toString names.eraseDups.length ++ " samples in " ++
    toString paths.length ++ " input files\n" ++
    (if o.num "d" 8000 == 0 then "[mpileup] Max depth set to maximum value (2147483647)\n"
     else "") ++ warnings
  for rs in inputs do
    let mut last := 0
    let mut name := ""
    for r in rs do
      if r.ref == name && r.pos < last then
        return fail (err ++ "[E::bam_plp_push] The input is not sorted (reads out of order)\nsamtools mpileup: error reading from input file\n")
      name := r.ref
      last := r.pos
  let result : Resp := {err}
  return result.put (o.get "o") (render c o refs inputs.toList)

end Aln.Table
