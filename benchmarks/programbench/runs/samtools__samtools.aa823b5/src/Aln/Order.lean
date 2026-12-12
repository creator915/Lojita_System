import Aln.Core
import Aln.Usage
import Aln.SamIO
namespace Aln.Order
open Aln.Core Aln.Usage Aln.SamIO

def cmpName (a b : String) : Ordering := Id.run do
  let mut x := a.toList
  let mut y := b.toList
  for _ in [:a.length+1] do
    let h::tx := x | return if y.isEmpty then .eq else .lt
    let k::ty := y | return .gt
    if h.isDigit && k.isDigit then
      let u := x.takeWhile (·.isDigit)
      let v := y.takeWhile (·.isDigit)
      let ord := compare (nat (String.ofList u)) (nat (String.ofList v))
      if ord != .eq then return ord
      x := x.drop u.length
      y := y.drop v.length
    else
      if h != k then return compare h k
      x := tx
      y := ty
  return .eq

def byTag (key : String) (a b : Rec) : Ordering :=
  let ta := a.tag key
  let tb := b.tag key
  if a.tags.any (·.startsWith (key ++ ":i:")) && b.tags.any (·.startsWith (key ++ ":i:"))
  then compare (int ta) (int tb)
  else compare ta tb

def less (names : Strs) (key : String) (byName lex : Bool) (a b : Rec) : Bool := Id.run do
  if key != "" then
    let ord := byTag key a b
    if ord != .eq then return ord == .lt
  if byName then
    let ord := if lex then compare a.name b.name else cmpName a.name b.name
    if ord != .eq then return ord == .lt
    let rank := fun (r : Rec) => (r.flag &&& 192)*8 + (if r.has 256 then 2 else 0) + (if r.has 2048 then 1 else 0)
    return rank a <= rank b
  if a.ref != b.ref then return names.idxOf a.ref <= names.idxOf b.ref
  if a.pos != b.pos then return a.pos < b.pos
  return !a.has 16 || b.has 16

def sortedHeader (s : Sam) (key : String) (byName lex mm : Bool) : Strs :=
  let hd := (s.header.find? (·.startsWith "@HD\t")).getD "@HD\tVN:1.6"
  let fields := (hd.splitOn "\t").filter fun t => !t.startsWith "SS:" && !t.startsWith "GO:"
  let so := if key != "" || (mm && s.refs.isEmpty) then "unsorted" else if byName then "queryname" else "coordinate"
  let sort := "SO:" ++ so
  let typ := if byName then "queryname:" ++ (if lex then "lexicographical" else "natural") else "coordinate"
  let ss := if key != "" then "\tSS:unsorted:" ++ key ++ ":" ++ typ else
            if byName then "\tSS:" ++ typ else if mm then "\tSS:" ++ so ++ ":minhash" else ""
  let fields := if fields.any (·.startsWith "SO:") then fields.map (fun f => if f.startsWith "SO:" then sort else f)
                else fields ++ [sort]
  (tabs fields ++ ss) :: s.header.filter (!·.startsWith "@HD\t")

def opts (c : Ctx) := parse c.args "lmKIwtoTO@" ["verbosity","input-fmt-option","output-fmt-option","reference"] [("output-fmt","O"),("threads","@")]

def sortFile (c : Ctx) (loadSam : String → Sam) : Resp := Id.run do
  let o := opts c
  if !o.missing.isEmpty then return invalid "sort" o.missing true
  for (k,_) in o.opts do
    if !"lumMRKIwHnNtoTO@".contains k && !["no-PG","template-coordinate","input-fmt-option","output-fmt-option","reference","write-index","verbosity"].contains k then
      return invalid "sort" k
  let p := o.file
  if o.pos.length > 1 then
    return fail ("[bam_sort] Use -T PREFIX / -o FILE to specify temporary and final output files\n" ++ usage "sort")
  if o.has "m" then
    let arg := (o.get "m").toUpper
    let unit := if arg.endsWith "G" then 1073741824 else if arg.endsWith "M" then 1048576 else if arg.endsWith "K" then 1024 else 1
    let n := nat (String.ofList (arg.toList.takeWhile (·.isDigit))) * unit
    if n < 1048576 then return fail ("[bam_sort] -m setting (" ++ toString n ++ " bytes) is less than the minimum required (1M).\n\nTrying to run with -m too small can lead to the creation of a very large number\nof temporary files.  This may make sort fail due to it exceeding limits on the\nnumber of files it can have open at the same time.\n\nPlease check your -m parameter.  It should be an integer followed by one of the\nletters K (for kilobytes), M (megabytes) or G (gigabytes).  You should ensure it\nis at least the minimum above, and much higher if you are sorting a large file.\n")
  if !c.exists p then return fail (openErr p ++ "samtools sort: can't open \"" ++ p ++ "\": No such file or directory\n")
  let s := loadSam p
  if !valid s then return fail ((if (c.raw p).getD [] == [] then "[W::hts_set_opt] Cannot change block size for this format\n" else "") ++ s.warn ++ "samtools sort: failed to read header from \"" ++ p ++ "\"\n")
  if s.bad != 0 then return fail (s.warn ++ "samtools sort: truncated file. Aborting\n")
  let lex := o.has "N"
  let byName := o.has "n" || lex
  let key := take (o.get "t") 2
  let h := sortedHeader s key byName lex (o.has "M")
  let rs := s.reads.mergeSort (less (s.refs.map Prod.fst) key byName lex)
  let head := if o.has "no-PG" then h else pg (c.permuted o.pos) h
  return Resp.put {err := s.warn} (o.get "o") (lined head rs)

end Aln.Order
