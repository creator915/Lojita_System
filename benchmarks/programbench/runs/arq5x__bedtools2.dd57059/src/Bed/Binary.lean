import Bed.Types
import Bed.Help
import Bed.Inflate
import Bed.Bgz
import Bed.BamData
namespace Bed.Binary
open Bed.Types Bed.BamData

def bError (c : Ctx) (s : String) := fail ("\n*****\n*****ERROR: " ++ s ++ "\n*****\n" ++ (Bed.Help.help c.cmd).err)

def bedCigar (r : Rec) (use12 : Bool) : Cigar := Id.run do
  if !use12 then return [(r.width.toNat,'M')]
  let n := num (atS r.fields 9)
  let sizes := ((atS r.fields 10).splitOn ",").map num' |>.toArray
  let offsets := ((atS r.fields 11).splitOn ",").map num' |>.toArray
  let mut last := 0
  let mut cg := []
  for i in [:min n (min sizes.size offsets.size)] do
    let off := offsets[i]!
    let sz := sizes[i]!
    if off > last then cg := (off-last,'N')::cg
    cg := (sz,'M')::cg
    last := off+sz
  return cg.reverse
where num' := fun s => num s

def bedToBam (c : Ctx) : Res := Id.run do
  let pe := c.cmd == "bedpetobam"
  let file := c.val "-g"
  let refs := c.genome
  let m := int (c.val "-mapq" "255")
  if m < 0 || m > 255 then return bError c "MAPQ must be in range [0,255]. "
  let txt := "@HD\tVN:1.0\tSO:unsorted\n@PG\tID:BEDTools_" ++ (if pe then "bedpe" else "bed") ++ "ToBam\tVN:V9560abc\n" ++
    lines (refs.map fun (chr,n) => tab ["@SQ","SN:"++chr,"AS:"++file,"LN:"++toString n])
  let mut rs := []
  let mut lineno := 0
  for line in (c.input "-i").splitOn "\n" do
    lineno := lineno+1
    if line.isEmpty || headerLine line then continue
    let fs := (line.dropEndWhile (· == '\r')).toString.splitOn "\t"
    if fs.length < (if pe then 6 else 3) then return fail ("It looks as though you have less than " ++ (if pe then "6" else "3") ++ " columns.  Are you sure your files are tab-delimited?\n")
    if pe && ((atS fs 4).toInt?.isNone || (atS fs 5).toInt?.isNone) then return {code := 134, err := "terminate called after throwing an instance of 'std::invalid_argument'\n  what():  stoll\n"}
    if fs.length < (if pe then 7 else 4) then return fail ("Error: " ++ (if pe then "BEDPE" else "BED") ++ " entry without name found at line: " ++ toString lineno ++ ".  Exiting!\n")
    let ri := ridOf refs (atS fs 0)
    let lo := int (atS fs 1)
    let hi := int (atS fs 2)
    if pe then
      let ri2 := ridOf refs (atS fs 3)
      let p2 := int (atS fs 4)
      let e2 := int (atS fs 5)
      let rev1 := atS fs 8 == "-"
      let rev2 := atS fs 9 == "-"
      let fl := fun (fst : Bool) (r1 r2 : Int) (r m : Bool) => 1 + (if fst then 64 else 128) + (if r1 < 0 then 4 else 0) + (if r2 < 0 then 8 else 0) + (if r then 16 else 0) + (if m then 32 else 0)
      let proper := ri == ri2 && !rev1 && rev2 && lo <= p2
      let extra := if proper then 2 else 0
      let tlen := if ri == ri2 then p2-lo else 0
      let a : Aln := {template := tlen, name := atS fs 6, rid := ri, pos := lo, mateId := ri2, matePos := p2, mq := m.toNat,flag := fl true ri ri2 rev1 rev2 + extra,cigar := [((hi-lo).toNat,'M')]}
      let b : Aln := {template := tlen, name := atS fs 6, rid := ri2,pos := p2,mateId := ri,matePos := lo,mq := m.toNat,flag := fl false ri2 ri rev2 rev1 + extra,cigar := [((e2-p2).toNat,'M')]}
      rs := b::a::rs
    else
      if c.has "-bed12" && fs.length < 12 then return fail "You've indicated that the input file is in BED12 format, yet the relevant fields cannot be found.  Exiting.\n\n"
      let r : Rec := ⟨atS fs 0,lo,hi,fs,"bed"⟩
      rs := {name := r.name,rid := if ri < 0 then 0 else ri,pos := lo,mq := m.toNat, flag := if r.strand == "-" then 16 else 0, cigar := bedCigar r (c.has "-bed12")} :: rs
  return {rawOut := some (packed ⟨refs,txt,header refs txt,rs.reverse⟩)}

def score (c : Ctx) (a : Aln) : Option String :=
  if c.has "-ed" then a.tags.lookup "NM" else if c.has "-tag" then (a.tags.lookup (c.val "-tag")).map (fun x => toString (int x)) else some (toString a.mq)
def bedPErow (c : Ctx) (b : Bam) (a1 a2 : Aln) : String :=
  let endRow := fun (a : Aln) => if a.mapped then [chrOf b.refs a.rid,toString a.pos,toString a.stop] else [".","-1","-1"]
  let flip := if c.has "-mate1" then a2.has 64 else
    chrOf b.refs a2.rid < chrOf b.refs a1.rid || (a1.rid == a2.rid && a2.pos < a1.pos)
  let (x,y) := if flip then (a2,a1) else (a1,a2)
  let n := if c.has "-ed" then num ((x.tags.lookup "NM").getD "0") + num ((y.tags.lookup "NM").getD "0") else min x.mq y.mq
  tab (endRow x ++ endRow y ++ [x.name,toString n,if x.mapped then x.strand else ".",if y.mapped then y.strand else "."])

def pairWarning (s : String) := "*****WARNING: Query " ++ s ++ " is marked as paired, but its mate does not occur next to it in your BAM file.  Skipping. \n"

def toBed (c : Ctx) (b : Bam) : Res := Id.run do
  if c.has "-tag" && c.has "-bedpe" then return bError c "Cannot use -tag with -bedpe."
  if c.has "-ed" && c.has "-tag" then return bError c "Cannot use -ed with -tag.  Choose one or the other."
  if c.has "-color" && !c.has "-bed12" then return bError c "Cannot use color without BED12. "
  let mut out := #[]
  let mut err := ""
  if c.has "-bedpe" then
    let as_ := b.alns.toArray
    let mut i := 0
    let mut previous : Aln := {rid := 0,pos := 0,cigar := [(1,'M')]}
    for _ in [:as_.size] do
      if i >= as_.size then break
      let mut a := as_[i]!
      i := i+1
      let mut z := as_[i]?.getD previous
      i := min as_.size (i+1)
      let mismatch := a.name != z.name
      for _ in [:as_.size-i+1] do
        if a.name == z.name then break
        if a.has 1 then err := err ++ pairWarning a.name
        a := z
        z := as_[i]?.getD z
        i := min as_.size (i+1)
      if mismatch || a.has 1 then out := out.push (bedPErow c b a z)
      previous := z
    return {out := lines out.toList,err}
  for a in b.alns do
    if !a.mapped then continue
    let r := bedRec b.refs a (c.val "-color" "255,0,0") false (c.has "-splitD")
    let some s := score c a | return {out := lines out.toList ++ tab (r.fields.take 4) ++ "\t",code := 1,err := "The requested tag (" ++ c.val "-tag" "NM" ++ ") was not found in the BAM file.  Exiting\n"}
    let f := r.fields.set 4 s
    if c.has "-bed12" then out := out.push (tab f)
    else if c.has "-split" || c.has "-splitD" then
      for (i,j) in a.blocks (c.has "-splitD") do out := out.push (tab (((f.take 6).set 1 (toString i)).set 2 (toString j)))
    else out := out.push (tab (f.take 6 ++ (if c.has "-cigar" then [opText a.cigar] else [])))
  return ok (lines out.toList)

def compl (c : Char) : Char := match c.toUpper with
  | 'A' => 'T' | 'C' => 'G' | 'G' => 'C' | 'T' => 'A' | 'R' => 'Y' | 'Y' => 'R' | 'K' => 'M' | 'M' => 'K' | 'B' => 'V' | 'V' => 'B' | 'D' => 'H' | 'H' => 'D' | x => x
def fastq (a : Aln) (suffix : String) := lines ["@" ++ a.name ++ suffix,if a.has 16 then String.ofList (a.bases.toList.reverse.map compl) else a.bases,"+",if a.has 16 then String.ofList a.qual.toList.reverse else a.qual]

def toFastq (c : Ctx) (b : Bam) : Res := Id.run do
  let first := c.val "-fq"
  let mut w1 := ""
  let mut w2 := ""
  let mut errs := ""
  let mut rest := b.alns
  for _ in [:rest.length] do
    match rest with
    | [] => break
    | a::as' =>
      if c.has "-fq2" then
        if c.has "-tags" && !a.has 1 then
          rest := as'
          continue
        if let z::zs := as' then
          if z.name == a.name then
            if c.has "-tags" then
              let mate : Aln := {name := a.name, bases := (a.tags.lookup "R2").getD "",qual := (a.tags.lookup "Q2").getD ""}
              let (x,y) := if a.has 64 then (a,mate) else (mate,a)
              w1 := w1 ++ fastq x "/1"
              w2 := w2 ++ fastq y "/2"
            else
              let (x,y) := if z.has 64 then (z,a) else (a,z)
              w1 := w1 ++ fastq x "/1"
              w2 := w2 ++ fastq y "/2"
            rest := zs
            continue
        errs := errs ++ (if c.has "-tags" then (pairWarning a.name).replace "its mate" "it's mate" else pairWarning a.name)
      else
        let f := fastq a ""
        w1 := w1 ++ f ++ f
      rest := as'
  return {writes := [(first,w1)] ++ (if c.has "-fq2" then [(c.val "-fq2",w2)] else []),err := errs}

def tagged (c : Ctx) (b : Bam) : Res := Id.run do
  let fs := c.vals "-files"
  if fs.isEmpty || !c.has "-i" then return bError c "Need -i, -files"
  if !c.has "-labels" && !c.has "-names" && !c.has "-scores" then return bError c "Need -labels or -names or -scores"
  if c.has "-labels" && c.has "-names" then return bError c "Use -labels or -names, not both. "
  let labels := c.vals "-labels"
  let tracks := fs.map fun p => (records (c.file p)).reverse.foldl (init := ({} : Std.HashMap String (List Rec))) fun m r =>
    m.insert r.chrom (r :: m.getD r.chrom [])
  let mut rev := []
  for a in b.alns do
    let r := bedRec b.refs a
    let mut vals := []
    for (track,i) in tracks.zipIdx do
      let lab := atS labels i
      let mut hits := []
      for s in track.getD r.chrom [] do
        let o := overlap r s
        if o <= 0 || Float.ofInt o < Float.ofInt r.width * decimal (c.val "-f" "0.000000001") then continue
        if (c.has "-s" && r.strand != s.strand) || (c.has "-S" && r.strand == s.strand) then continue
        let v := if c.has "-names" then s.name else if c.has "-scores" then atS s.fields 4 else if c.has "-intervals" then lab ++ ":" ++ s.chrom ++ ":" ++ toString s.start ++ "-" ++ toString s.stop ++ "," ++ atS s.fields 3 ++ "," ++ atS s.fields 4 ++ "," ++ atS s.fields 5 else lab
        hits := v :: hits
      if !hits.isEmpty then vals := (if c.has "-intervals" || c.has "-scores" || c.has "-names" then String.intercalate "," hits.reverse else lab) :: vals
    if vals.isEmpty then rev := a::rev
    else
      let raw := (encode a).extract 4 (encode a).size ++ (c.val "-tag" "YB").toUTF8 ++ "Z".toUTF8 ++ (String.intercalate ";" vals.reverse).toUTF8.push 0
      rev := {a with raw := Bed.Bgz.little 4 raw.size ++ raw} :: rev
  return {rawOut := some (packed {b with alns := rev.reverse})}

def bedPieces (r : Rec) : List (Int × Int) :=
  if r.kind != "bed" || r.fields.length != 12 then [(r.start,r.stop)] else
    let starts := ((atS r.fields 11).splitOn ",").filterMap String.toInt?
    let sizes := ((atS r.fields 10).splitOn ",").filterMap String.toInt?
    ((starts.zip sizes).take (num (atS r.fields 9))).map (fun (l,n) => (r.start+l,r.start+l+n))

def multicov (c : Ctx) : Res := Id.run do
  let mut sets := []
  for p in c.vals "-bams" do
    if !(c.file? (p ++ ".bai")).isSome && !(c.file? ((p.dropEnd 4).toString ++ ".bai")).isSome then return fail "Could not find/load indexes.\n\n"
    let some b := read c p | return fail "Could not open input BAM files.\n\n"
    sets := b::sets
  let f := (decimal (c.val "-f" "0.000000001")).toFloat32
  let cv := fun (n : Int) => (Float.ofInt n).toFloat32
  let mut out := []
  for r in c.recs "-bed" do
    let rs := bedPieces r
    let cs := sets.reverse.map fun b => (b.alns.filter fun a => Id.run do
      if !a.mapped || a.mq < num (c.val "-q") || (a.has 1024 && !c.has "-D") || (a.has 512 && !c.has "-F") || (c.has "-p" && !a.has 2) then return false
      let s := bedRec b.refs a
      let o := overlap r s
      if o <= 0 || (c.has "-s" && r.strand != s.strand) || (c.has "-S" && r.strand == s.strand) then return false
      if !c.has "-split" then return cv o / cv r.width >= f && (!c.has "-r" || cv o / cv s.width >= f)
      let bl := a.blocks
      let rn := rs.foldl (fun k (l,h) => k+h-l) 0
      let an := bl.foldl (fun k (l,h) => k+h-l) 0
      let bases := rs.foldl (fun k (l,h) => bl.foldl (fun v (p,q) => v + max 0 (min h q - max l p)) k) 0
      return cv bases / cv an > f && (!c.has "-r" || cv bases / cv rn > f)).length
    out := tab (r.fields ++ cs.map toString) :: out
  return ok (lines out.reverse)

def run (c : Ctx) : Res :=
  if ["bedtobam","bedpetobam"].contains c.cmd then bedToBam c
  else if c.cmd == "multicov" then multicov c
  else
    let p := c.val "-i" "stdin"
    match read c p with
    | none => fail ("[W::sam_read1] Parse error at line 1\nFailed to open BAM file " ++ p ++ "\n")
    | some b =>
      if c.cmd == "bamtobed" then toBed c b else if c.cmd == "tag" then tagged c b else toFastq c b

end Bed.Binary

