import Aln.Core
import Aln.SamIO
import Aln.Usage
import Aln.Filter
import Aln.Table
namespace Aln.Extra
open Aln.Core Aln.SamIO

def indexed (c : Ctx) (p : String) :=
  [p++".bai",p++".csi",p++".crai",(p.dropEnd 4).toString++".bai"].any c.exists

def bedcov (c : Ctx) (get : String → Sam) : Resp := Id.run do
  let o := parse c.args "QgGd" ["max-depth","input-fmt-option","reference","verbosity"] [("min-MQ","Q")]
  let ps := o.pos.drop 1
  if ps.isEmpty then return fail (Usage.usage c.cmd)
  for p in ps do
    if !indexed c p then
      return fail ((if c.exists p then noIndex p else openErr p) ++ "ERROR: fail to open index BAM file '" ++ p ++ "'\n") 2
  if !c.exists o.file then return fail ("ERROR: fail to open BED file '" ++ o.file ++ "'\n") 2
  let mask := 0x704 ||| ((flag? (o.get "G")).getD 0)
  let mask := mask - (mask &&& (flag? (o.get "g")).getD 0)
  let samples := ps.map fun p => (get p).reads.filter fun r => !r.has mask && r.mq >= o.num "Q"
  let mut out := ""
  if o.has "H" then
    out := tabs (["#chrom","chromStart","chromEnd"] ++ ps.map (· ++ "_cov") ++
      (if o.has "d" then ps.map (· ++ "_depth") else []) ++
      (if o.has "c" then ps.map (· ++ "_count") else [])) ++ "\n"
  for line in lines (c.read o.file) do
    if line.startsWith "#" then continue
    let some (name,lo,hi) := (Filter.bed line).head? | continue
    let mut covs := []
    let mut counts := []
    let mut depths := []
    for rs in samples do
      let group := rs.filter (fun r => r.ref == name && r.last >= lo && r.pos <= hi)
      let hits := (Table.events {} #[] name [group]).filter (fun h => h.pos >= lo && h.pos <= hi &&
        (!o.has "j" || !"*<>".contains h.glyph))
      counts := toString group.length :: counts
      covs := toString hits.length :: covs
      if o.has "d" then
        let mut sum := 0
        let mut pos := 0
        let mut n := 0
        for h in hits do
          if pos != h.pos then
            pos := h.pos
            n := 0
          n := n + 1
          if n == o.num "d" then sum := sum+1
        depths := toString sum :: depths
    out := out ++ tabs (line :: (covs.reverse ++ depths.reverse ++ if o.has "c" then counts.reverse else [])) ++ "\n"
  return {out}

def wrap (s : String) (n : Nat) : String := Id.run do
  if n == 0 || s.length <= n then return s ++ "\n"
  let mut result := ""
  for (c,i) in s.toList.zipIdx do
    if i != 0 && i%n == 0 then result := result.push '\n'
    result := result.push c
  return result ++ "\n"

def reference (c : Ctx) (get : String → Sam) : Resp := Id.run do
  let o := parse c.args "@ro"
  let p := o.file
  if !c.exists p then return fail (openErr p ++ "samtools reference: failed to open file '" ++ p ++ "': No such file or directory\n")
  if o.has "r" && !indexed c p then return fail (noIndex p ++ "samtools reference: Failed to load the index: No such file or directory\n")
  let s := get p
  if !valid s then return fail ""
  let mut out := ""
  let mut err := ""
  for ((name,len),tid) in s.refs.zipIdx do
    let group := s.reads.filter (fun r => r.ref == name)
    if group.isEmpty then continue
    let mut chars := Array.replicate (min len 16777216) 'N'
    let mut count := 0
    for r in group do
      let md := r.tag "MD"
      if md.isEmpty then continue
      let hits := (Table.expand {} #[] 0 r).filter (fun h => !"<>".contains h.glyph)
      let mut i := 0
      let mut n := 0
      for ch in (md.push '^').toList do
        if ch.isDigit then
          n := n*10 + digit ch
          continue
        for _ in [:min n hits.size] do
          let some h := hits[i]? | break
          if chars[h.pos-1]? == some 'N' then count := count+1
          chars := chars.setIfInBounds (h.pos-1) h.glyph.toUpper
          i := i+1
        if ch != '^' then
          let some h := hits[i]? | break
          if chars[h.pos-1]? == some 'N' then count := count+1
          chars := chars.setIfInBounds (h.pos-1) ch
          i := i+1
        n := 0
    out := out ++ ">" ++ name ++ "\n" ++ wrap (String.ofList chars.toList) 60
    if !o.has "q" then err := err ++ "Dump ref " ++ toString tid ++ " len " ++ toString len ++
      ", coverage " ++ frac (100*count) len 2 ++ "%\n"
  return Resp.put {err} (o.get "o") out

def consensus (c : Ctx) (get : String → Sam) : Resp := Id.run do
  let o := parse c.args "rflomdZcHCtXT@" ["min-MQ","min-BQ","ff","rf","regions-file","show-del","show-ins","verbosity"]
    [("region","r"),("format","f"),("line-len","l"),("output","o"),("mode","m"),("min-depth","d"),("reference","T")]
  let p := o.file
  let tail := "samtools consensus: failed\n"
  if !c.exists p then return fail (openErr p ++ "samtools consensus: Cannot open input file \"" ++ p ++ "\": No such file or directory\n" ++ tail)
  if o.has "r" && !indexed c p then return fail (noIndex p ++ "samtools consensus: Cannot load index for input file \"" ++ p ++ "\"\n" ++ tail)
  let s := get p
  let fmt := (o.get "f").toLower
  let all := (o.all "a").length
  let simple := o.get "m" == "simple"
  let mask := (flag? (o.get "ff")).getD 0x704
  let reads := s.reads.filter (fun r => !r.has mask && r.mq >= o.num "min-MQ")
  let mut out := ""
  for (name,len) in s.refs do
    let hits := (Table.events {} #[] name [reads]).filter (fun h => h.q >= o.num "min-BQ")
    if hits.isEmpty && all < 2 then continue
    let lo := if all > 0 then 1 else (hits.headD default).pos
    let hi := if all > 0 then len else (hits.getLast?.getD default).pos
    let mut hs := hits
    let mut seq := ""
    let mut qual := ""
    for pos in [lo:hi+1] do
      let group := hs.takeWhile (·.pos == pos)
      hs := hs.drop group.length
      let mut base := 'N'
      let mut best := 0
      let mut q := 0
      for ch in "ACGT*".toList do
        let n := (group.filter (fun h => h.glyph.toUpper == ch)).length
        if n > best then
          base := ch
          best := n
        else if n == best then base := 'N'
      if group.length < o.num "d" 1 || (simple && 4*best < 3*group.length) then base := 'N'
      if base != 'N' then
        if simple then q := 100*best/group.length
        else
          let high := group.foldl (fun a h => max a (min h.read.mq h.q)) 0
          q := if high >= 20 then min 93 (33 + 25*(best-1)) else high
          if q < o.num "C" 10 then base := 'N'
      if fmt == "pileup" then
        out := out ++ tabs [name,toString pos,"0",toString group.length,String.singleton base,toString q,
          String.ofList (group.map (·.glyph)), String.ofList (group.map (fun h => Table.encode h.q))] ++ "\n"
      if base == '*' && o.get "show-del" != "yes" then continue
      seq := seq.push base
      qual := qual.push (Table.encode q)
    let n := o.num "l" 70
    if fmt == "fastq" then out := out ++ "@" ++ name ++ "\n" ++ wrap seq n ++ "+\n" ++ wrap qual n
    else if fmt != "pileup" then out := out ++ ">" ++ name ++ "\n" ++ wrap seq n
  return Resp.put {out := "",err := s.warn} (o.get "o") out

def phaseHeader := "CC\nCC\tDescriptions:\nCC\nCC\t  CC      comments\nCC\t  PS      start of a phase set\nCC\t  FL      filtered region\nCC\t  M[012]  markers; 0 for singletons, 1 for phased and 2 for filtered\nCC\t  EV      supporting reads; SAM format\nCC\t  //      end of a phase set\nCC\nCC\tFormats of PS, FL and M[012] lines (1-based coordinates):\nCC\nCC\t  PS  chr  phaseSetStart  phaseSetEnd\nCC\t  FL  chr  filterStart    filterEnd\nCC\t  M?  chr  PS  pos  allele0  allele1  hetIndex  #supports0  #errors0  #supp1  #err1\nCC\nCC\n"

def misc (c : Ctx) (get : String → Sam) : Resp := Id.run do
  let cmd := c.cmd
  let o := parse c.args (match cmd with
    | "tview" => "dpws"
    | "depad" => "T@o"
    | "phase" => "kFqbQ"
    | "targetcut" => "Qi0f12"
    | "ampliconclip" => "bo@"
    | _ => "@o") ["verbosity","reference","output-fmt","input-fmt-option"]
  let p := o.file
  if cmd == "cram-size" then
    if !c.exists p then return fail ("samtools cram_size: failed to open file '" ++ p ++ "': No such file or directory\n")
    return fail "samtools cram_size: Input is not a CRAM file\nsamtools cram_size: Failed in decoding CRAM file\n"
  if cmd == "ampliconclip" || cmd == "ampliconstats" then
    if cmd == "ampliconclip" && !o.has "b" then return fail (Usage.usage cmd)
    let f := o.get "b" p
    let err := if !c.exists f then "samtools amplicon: unable to open file " ++ f ++ ".: No such file or directory\n"
               else
                 let cols := ((lines (c.read f)).headD "").splitOn "\t"
                 let n := if (cols[1]?.getD "").toNat?.isNone then 1 else cols.length
                 "[amplicon] error: invalid bed file format in line 1 of " ++ f ++ ".\nParsed " ++ toString n ++
                   " columns, but need at least 6\n(N.B. ref/chrom name limited to 1023 characters.)\n"
    if cmd == "ampliconclip" then return fail (err ++ "[ampliconclip] error: unable to load bed file.\n")
    return fail (err ++ "samtools ampliconstats: Could not read file \"" ++ f ++ "\": No such file or directory\n")
  if !c.exists p then
    if cmd == "phase" then return fail (openErr p ++ "samtools phase: Couldn't open '" ++ p ++ "': No such file or directory\n")
    if cmd == "depad" then return missing cmd p
    return fail (openErr p ++ "samtools " ++ cmd ++ ": can't open \"" ++ p ++ "\": No such file or directory\n")
  if cmd == "phase" then return {out := phaseHeader}
  if cmd == "tview" && !indexed c p then
    return fail (noIndex p ++ "samtools tview: cannot read index for \"" ++ p ++ "\"\n")
  if cmd == "depad" then
    let s := get p
    let h := if o.has "no-PG" then s.header else pg c s.header
    let r := s.reads.headD default
    if !o.has "T" && r.name != r.ref then
      return (fail ("[depad] Warning - reference lengths will not be corrected without FASTA reference\n" ++
        "[depad] ERROR: Missing " ++ r.ref ++ " embedded reference sequence (and no FASTA file)\n")).put (o.get "o") (unlines h)
    return Resp.put {} (o.get "o") (lined h (s.reads.map fun a => {a with cigar := a.cigar.replace "P" "D"}))
  return fail (Usage.usage cmd)

def run (c : Ctx) (get : String → Sam) : Resp :=
  match c.cmd with
  | "bedcov" => bedcov c get
  | "reference" => reference c get
  | "consensus" => consensus c get
  | _ => misc c get

end Aln.Extra
