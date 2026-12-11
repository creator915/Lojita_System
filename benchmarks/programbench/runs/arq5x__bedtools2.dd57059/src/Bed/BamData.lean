import Bed.Types
import Bed.Inflate
import Bed.Bgz
import Bed.Deflate
namespace Bed.BamData
open Bed.Types Bed.Inflate Bed.Bgz

abbrev Cigar := List (Nat × Char)
def ops : Array Char := "MIDNSHP=XB".toList.toArray
def opText (cig : Cigar) : String := if cig.isEmpty then "*" else String.join (cig.map fun (n,c) => toString n ++ String.singleton c)
def parseCig (s : String) : Cigar := Id.run do
  let mut n := 0
  let mut result := []
  for c in s.toList do
    if c.isDigit then n := n*10+c.toNat-48
    else
      if c != '*' then result := (n,c)::result
      n := 0
  return result.reverse
def refOp (x : Char) : Bool := ['M','D','N','=','X'].contains x

structure Aln where
  name : String := ""
  flag : Nat := 0
  rid : Int := -1
  pos : Int := -1
  mq : Nat := 0
  cigar : Cigar := []
  mateId : Int := -1
  matePos : Int := -1
  template : Int := 0
  bases : String := ""
  qual : String := ""
  tags : List (String × String) := []
  raw : ByteArray := ByteArray.empty
  deriving Inhabited
def Aln.has (a : Aln) (mask : Nat) := a.flag &&& mask != 0
def Aln.stop (a : Aln) := a.pos + a.cigar.foldl (fun (k : Nat) (n,op) => if refOp op then k+n else k) 0
def Aln.strand (a : Aln) := if a.has 16 then "-" else "+"
def Aln.idName (a : Aln) := a.name ++ (if a.has 64 then "/1" else if a.has 128 then "/2" else "")
def Aln.mapped (a : Aln) := !a.has 4 && a.rid >= 0
def Aln.blocks (a : Aln) (splitD : Bool := false) (splitN : Bool := true) : List (Int × Int) := Id.run do
  let mut atRef := a.pos
  let mut beginP := atRef
  let mut res := []
  for (n,op) in a.cigar do
    if (op == 'D' && splitD) || (op == 'N' && splitN) then
      if atRef > beginP then res := (beginP,atRef) :: res
      atRef := atRef + n
      beginP := atRef
    else if refOp op then atRef := atRef+n
  if atRef > beginP then res := (beginP,atRef)::res
  return res.reverse

abbrev Refs := List (String × Int)
structure Bam where
  refs : Refs := []
  headText : String := ""
  headBytes : ByteArray := ByteArray.empty
  alns : List Aln := []
  deriving Inhabited

def chrOf (refs : Refs) (id : Int) := if id < 0 then "." else (refs[id.toNat]?.map Prod.fst).getD "."
def ridOf (refs : Refs) (chr : String) : Int := (refs.findIdx? fun (k,_) => k == chr).map Int.ofNat |>.getD (-1)
def bytesStr (ba : ByteArray) (start stop : Nat) := (String.fromUTF8? (ba.extract start stop)).getD ""
def signed (n bits : Nat) : Int := if n < 2^(bits-1) then n else (n : Int) - 2^bits
def ztext (ba : ByteArray) (i : Nat) := bytesStr ba i (skipZ ba i - 1)

def parseTags (ba : ByteArray) (start fin : Nat) : List (String × String) := Id.run do
  let mut ret := []
  let mut i := start
  for _ in [:(fin-start)/3] do
    if i+3 >= fin then break
    let tag := bytesStr ba i (i+2)
    let t := Char.ofNat (byte ba (i+2))
    let j := i+3
    if ['Z','H'].contains t then
      i := skipZ ba j
      ret := (tag,bytesStr ba j (i-1)) :: ret
    else if t == 'B' then
      let e := Char.ofNat (byte ba j)
      let n := dword ba (j+1)
      let w := if ['c','C'].contains e then 1 else if ['s','S'].contains e then 2 else 4
      i := j+5+n*w
    else
      let w := if ['c','C','A'].contains t then 1 else if ['s','S'].contains t then 2 else 4
      let value := if w == 1 then byte ba j else if w == 2 then word ba j else dword ba j
      let v := if t == 'A' then String.singleton (Char.ofNat value) else if ['i','s','c'].contains t then toString (signed value (8*w)) else toString value
      ret := (tag,v)::ret
      i := j+w
  return ret.reverse

def basesMap := "=ACMGRSVTWYHKDBN".toList.toArray
def alnAt (ba : ByteArray) (i : Nat) : Option (Aln × Nat) := do
  let size := dword ba i
  let j := i+4
  let fin := j+size
  if size < 32 || fin > ba.size then failure
  let nameLen := byte ba (j+8)
  let n := word ba (j+12)
  let l := dword ba (j+16)
  let off := j+32+nameLen
  let start := off+4*n
  let q := start+(l+1)/2
  if q+l > fin then failure
  let cg := (List.range n).map fun k =>
    let v := dword ba (off+k*4)
    (v/16,ops[v%16]?.getD 'M')
  let bases := (List.range l).map fun k =>
    let v := byte ba (start+k/2)
    basesMap[if k%2 == 0 then v/16 else v%16]!
  let qual := (List.range l).map fun k => Char.ofNat ((byte ba (q+k)+33)%256)
  return (⟨bytesStr ba (j+32) (off-1),word ba (j+14),signed (dword ba j) 32,signed (dword ba (j+4)) 32,byte ba (j+9),cg,signed (dword ba (j+20)) 32,signed (dword ba (j+24)) 32,signed (dword ba (j+28)) 32,String.ofList bases,String.ofList qual,parseTags ba (q+l) fin,ba.extract i fin⟩,fin)

def isBam (ba : ByteArray) := dword ba 0 == 0x014d4142
def fromBam (ba : ByteArray) : Option Bam := do
  if !isBam ba then failure
  let textLen := dword ba 4
  if 12+textLen > ba.size then failure
  let numRefs := dword ba (textLen+8)
  let mut refs := []
  let mut j := 12+textLen
  for _ in [:numRefs] do
    let n := dword ba j
    if j+8+n > ba.size then failure
    refs := (bytesStr ba (j+4) (j+3+n), Int.ofNat (dword ba (j+4+n))) :: refs
    j := j+8+n
  let head := ba.extract 0 j
  let mut rs := []
  for _ in [:ba.size/36+1] do
    if j >= ba.size then break
    let (a,k) ← alnAt ba j
    rs := a::rs
    j := k
  return ⟨refs.reverse,bytesStr ba 8 (8+textLen),head,rs.reverse⟩

def header (refs : Refs) (txt : String) := Id.run do
  let mut ba := (⟨#[66,65,77,1]⟩ : ByteArray) ++ little 4 txt.toUTF8.size ++ txt.toUTF8 ++ little 4 refs.length
  for (chr,n) in refs do
    let name := chr.toUTF8.push 0
    ba := ba ++ little 4 name.size ++ name ++ little 4 n.toNat
  return ba

def fromSam (s : String) : Option Bam := do
  let ls := cleanLines s
  let hdr := ls.takeWhile (·.startsWith "@")
  let dh := lines hdr
  let refs := hdr.filterMap fun line => do
    if !line.startsWith "@SQ\t" then failure
    let parts := line.splitOn "\t"
    let chr ← parts.find? (·.startsWith "SN:")
    let n ← parts.find? (·.startsWith "LN:")
    return ((chr.drop 3).toString, int (n.drop 3).toString)
  let mut rs := []
  for line in ls.drop hdr.length do
    let f := line.splitOn "\t"
    if f.length < 11 then failure
    let flag ← (atS f 1).toNat?
    let ri := ridOf refs (atS f 2)
    let b := atS f 9
    let qs := atS f 10
    let a : Aln := {
      name := atS f 0,flag,rid := ri,pos := int (atS f 3)-1,mq := num (atS f 4),cigar := parseCig (atS f 5),
      mateId := if atS f 6 == "=" then ri else ridOf refs (atS f 6),matePos := int (atS f 7)-1,template := int (atS f 8),
      bases := if b == "*" then "" else b, qual := if qs == "*" then "" else qs,
      tags := (f.drop 11).map fun tag => (tag.take 2 |>.toString,tag.drop 5 |>.toString)}
    rs := a::rs
  return ⟨refs,dh,header refs dh,rs.reverse⟩

def read (c : Ctx) (p : String) : Option Bam :=
  let raw := c.rawFiles.lookup p |>.getD ByteArray.empty
  let bs := unpack raw
  if isBam bs then fromBam bs else fromSam (c.file p)

def bin (a b : Nat) : Nat := Id.run do
  let e := b-1
  for (bits,base) in [(14,4681),(17,585),(20,73),(23,9),(26,1)] do
    if a >>> bits == e >>> bits then return base + (a >>> bits)
  return 0

def leInt (n : Int) := little 4 ((n % 4294967296).toNat)

def encode (a : Aln) : ByteArray := Id.run do
  if !a.raw.isEmpty then return a.raw
  let name := a.name.toUTF8.push 0
  let bases := a.bases.toList.toArray
  let mut ba := leInt a.rid ++ leInt a.pos ++ little 1 name.size ++ little 1 a.mq ++ little 2 (bin a.pos.toNat a.stop.toNat) ++ little 2 a.cigar.length ++ little 2 a.flag ++ little 4 bases.size ++ leInt a.mateId ++ leInt a.matePos ++ leInt a.template ++ name
  for (n,op) in a.cigar do ba := ba ++ little 4 (16*n+(ops.toList.idxOf op))
  for i in [:(bases.size+1)/2] do
    let hi := basesMap.toList.idxOf (bases[2*i]?.getD '=').toUpper
    let lo := basesMap.toList.idxOf (bases[2*i+1]?.getD '=').toUpper
    ba := ba.push ((min 15 hi * 16 + min 15 lo).toUInt8)
  for ch in a.qual.toList do ba := ba.push ((ch.toNat-33).toUInt8)
  if a.qual.isEmpty then for _ in [:bases.size] do ba := ba.push 255
  for (k,v) in a.tags do
    ba := ba ++ k.toUTF8 ++ (if let some n := v.toInt? then (⟨#[105]⟩ : ByteArray) ++ leInt n else (⟨#[90]⟩ : ByteArray) ++ v.toUTF8.push 0)
  return little 4 ba.size ++ ba

def packed (b : Bam) : ByteArray := Id.run do
  let mut out := Bed.Deflate.chunks b.headBytes
  let mut block := ByteArray.empty
  for a in b.alns do
    let record := encode a
    if block.size+record.size > 65280 then
      out := out ++ Bed.Deflate.chunks block
      block := ByteArray.empty
    block := block ++ record
  return out ++ Bed.Deflate.chunks block ++ Bed.Deflate.eof

def bedRec (refs : Refs) (a : Aln) (color : String := "0,0,0") (commas : Bool := true) (sd : Bool := false) : Rec :=
  let bl := a.blocks sd
  let csv := fun (xs : List Int) => String.intercalate "," (xs.map toString) ++ (if commas then "," else "")
  let chr := chrOf refs a.rid
  let fs := [chr,toString a.pos,toString a.stop,a.idName,toString a.mq,a.strand,toString a.pos,toString a.stop,color,toString bl.length,csv (bl.map (fun (i,j) => j-i)),csv (bl.map (fun (i,_) => i-a.pos))]
  ⟨chr,a.pos,a.stop,fs,"bed"⟩

end Bed.BamData
