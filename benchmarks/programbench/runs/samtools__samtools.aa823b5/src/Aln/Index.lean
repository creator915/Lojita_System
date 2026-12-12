import LojitaCtx.Posix.Types
import Aln.Core
import Aln.Usage
import Aln.Bam
import Aln.Formats
import Aln.Inflate
import Aln.SamIO
namespace Aln.Index
open LojitaCtx.Posix Aln.Core Aln.Bam

def readWord (a : Array UInt8) (i : Nat) (n := 4) : Nat :=
  (List.range n).reverse.foldl (fun v j => v*256+(a[i+j]?.getD 0).toNat) 0

-- Each pointer into BGZF consists of a compressed block address and
-- the offset into the decompressed payload of that block.
def offsets (b : Bytes) : List (Nat × Nat) := Id.run do
  let a := b.toArray
  let mut xs := [(0,0)]
  let mut start := 0
  let mut total := 0
  for _ in [:a.size / 26+1] do
    if start + 26 > a.size then break
    let len := readWord a (start+16) 2 + 1
    if len < 26 || start+len > a.size then break
    start := start+len
    let size := readWord a (start-4)
    if size == 0 then break
    total := total+size
    xs := (total,start)::xs
  return xs

def virtual (blocks : List (Nat × Nat)) (off : Nat) : Nat :=
  let (u,p) := (blocks.find? (·.1 <= off)).getD (0,0)
  p*65536 + (off-u)

structure Item where
  r : Rec
  lo : Nat
  hi : Nat
  deriving Inhabited

def items (raw dec : Bytes) (s : Sam) : List Item := Id.run do
  let b := offsets raw
  let a := dec.toArray
  let mut i := 12 + readWord a 4
  for _ in s.refs do i := i + 8 + readWord a i
  let mut out := []
  for r in s.reads do
    let j := i+4+readWord a i
    out := {r,lo := virtual b i,hi := virtual b j} :: out
    i := j
  return out.reverse

def firstBin (depth : Nat) := (8^depth-1)/7

def bin (r : Rec) (depth shift : Nat) : Nat := Id.run do
  for i in [:depth+1] do
    let a := (r.pos - 1) >>> (shift + i*3)
    if a == (r.last - 1) >>> (shift + i*3) then return firstBin (depth-i)+a
  return 0

def refIndex (xs : List Item) (depth shift : Nat) (csi : Bool) : Bytes := Id.run do
  if xs.isEmpty then return word 0 ++ (if csi then [] else word 0)
  let lo := (xs.headD default).lo
  let hi := (xs.getLast?.getD default).hi
  let bins := (xs.map fun x => bin x.r depth shift).eraseDups
  let mut data := word (bins.length + 1)
  for k in bins do
    let ys := xs.filter (fun x => bin x.r depth shift == k)
    let beg := (ys.headD default).lo
    let stop := (ys.getLast?.getD default).hi
    data := data ++ word k ++ (if csi then le 8 beg else []) ++ word 1 ++ le 8 beg ++ le 8 stop
  let n := (xs.filter (·.r.has 4)).length
  data := data ++ word (firstBin (depth+1)+1) ++ (if csi then le 8 0 else []) ++ word 2 ++
    le 8 lo ++ le 8 hi ++ le 8 (xs.length-n) ++ le 8 n
  if !csi then
    let intervals := (((xs.map (·.r.last)).foldl max 0) + 16383)/16384
    let mut index := []
    for i in [:min 32768 intervals] do
      let it := (xs.find? (fun x => x.r.last > i*16384)).getD default
      index := le 8 it.lo :: index
    data := data ++ word intervals ++ index.reverse.flatten
  return data

def make (raw dec : Bytes) (s : Sam) (shift := 14) (csi := false) : Bytes := Id.run do
  let xs := items raw dec s
  let longest := (s.refs.map Prod.snd).foldl max 0
  let mut depth := if csi then 0 else 5
  for _ in [:10] do
    if !csi || 2^(depth*3+shift) >= longest+256 then break
    depth := depth+1
  let start := if csi then bytes "CSI\x01" ++ word shift ++ word depth ++ word 0 else bytes "BAI\x01"
  let chunks := s.refs.map fun (name,_) => refIndex (xs.filter (·.r.ref == name)) depth shift csi
  let b := start ++ word s.refs.length ++ chunks.flatten ++ le 8 (xs.filter (·.r.ref == "*")).length
  return if csi then Formats.blocks b 6 ++ Formats.eof else b

def run (c : Ctx) (raw : Ctx) : Resp := Id.run do
  let o := parse c.args "mo@" ["verbosity"] [("output","o"),("min-shift","m"),("bai","b"),("csi","c"),("threads","@")]
  if o.missing != "" then return Usage.invalid "index" o.missing true
  for (k,_) in o.opts do
    if !"bcmMo@".contains k && k != "verbosity" then return Usage.invalid "index" k
  if o.pos.isEmpty then return Usage.noArgs "index"
  if o.has "M" && o.has "o" && o.pos.length > 1 then
    return fail "samtools index: can't use -o with multiple input alignment files\n"
  if !o.has "M" && (o.pos.length > 2 || (o.has "o" && o.pos.length > 1)) then
    return fail "samtools index: use -M to enable indexing more than one alignment file\n"
  let csi := o.has "c" || o.has "m"
  let mut files := []
  for p in (if o.has "M" then o.pos else [o.file]) do
    let some b := c.raw p | return fail (openErr p ++ "samtools index: failed to open \"" ++ p ++ "\": No such file or directory\n")
    let s := Formats.load c p
    if b.take 4 != magic then
      if SamIO.valid s && ![62,64].contains ((b.headD 0).toNat) || !s.header.isEmpty then
        return fail ("[E::sam_index_build3] SAM file \"" ++ p ++ "\" not BGZF compressed\nsamtools index: failed to create index for \"" ++ p ++ "\": No such file or directory\n")
      return fail ("samtools index: \"" ++ p ++ "\" is in a format that cannot be usefully indexed\n")
    let path := p ++ if csi then ".csi" else ".bai"
    let path := if o.has "M" then path else o.get "o" (o.pos[1]?.getD path)
    files := (path,make ((raw.raw p).getD []) b s (min 31 (o.num "m" 14)) csi) :: files
  return {files}

def automatic (c : Ctx) (r : Resp) : Resp := Id.run do
  if !c.args.contains "--write-index" || r.code != 0 || ["faidx","fqidx"].contains c.cmd then return r
  let mut files := []
  for (p,b) in r.files do
    if p == "-" || p.endsWith ".fai" then files := (p,b)::files
    else
      let data := Inflate.gunzip b
      if data.take 4 != magic then
        let head := unlines (SamIO.parseSam (str b)).header
        let msg := "samtools auto_index: failed to open index \"" ++ p ++ ".csi\" for writing: No such file or directory\n"
        return {code := 1,err := msg ++ if c.cmd == "sort" then "samtools sort: failed to create \"" ++ p ++ "\": No such file or directory\n" else "",files := [(p,bytes head)]}
      files := (p++".csi",make b data (decode data) 14 true)::(p,b)::files
  return {r with files := files.reverse}

end Aln.Index
