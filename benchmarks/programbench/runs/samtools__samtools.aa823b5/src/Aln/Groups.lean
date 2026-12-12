import Aln.Core
namespace Aln.Groups
open Aln.Core

private def options (c : Ctx) (arg : String) : Opts :=
  parse c.args arg ["output-fmt","input-fmt-option","output-fmt-option",
    "threads","reference","verbosity","max-split"] [("threads","@"),("max-split","M")]

private def stamp (c : Ctx) (o : Opts) (h : Strs) :=
  if o.has "no-PG" then h else pg c h

private def output (h : Strs) (rs : List Rec) :=
  unlines h ++ unlines (rs.map Rec.line)

private def ext (o : Opts) := (((o.get "output-fmt" "bam").splitOn ",").headD "bam").toLower

private def stem (p : String) :=
  let f := (p.splitOn "/").getLast?.getD p
  let xs := f.splitOn "."
  if xs.length > 1 then String.intercalate "." xs.dropLast else f

private def hdr (h : Strs) (k : String) := h.filter (·.startsWith (k ++ "\t"))
private def ident (line : String) := field (line.splitOn "\t") "ID:"

private def setField (line key val : String) : String :=
  let xs := line.splitOn "\t"
  let pre := key ++ ":"
  if xs.any (·.startsWith pre) then
    tabs (xs.map fun x => if x.startsWith pre then pre ++ val else x)
  else line ++ "\t" ++ pre ++ val

private def isBam (c : Ctx) (p : String) :=
  ((c.raw p).getD []).take 4 == [66,65,77,1]

private def inputs (c : Ctx) (o : Opts) (paths : Strs) : Except Resp Strs := do
  let mut fs := []
  for list in o.all "b" do
    if !c.exists list then
      throw (fail ("samtools " ++ c.cmd ++ ": failed to read the file list \"" ++ list ++ "\": No such file or directory\n"))
    fs := fs ++ (lines (c.read list)).filter (!·.isEmpty)
  return fs ++ paths

private def cat (c : Ctx) (load : String → Sam) : Resp := Id.run do
  let o := options c "bhopr"
  let paths ← match inputs c o o.pos with
    | .ok v => pure v
    | .error e => return e
  let mut h := []
  let mut chunks := []
  for p in paths do
    if !c.exists p then
      return fail (openErr p ++ "samtools cat: failed to open file '" ++ p ++ "': No such file or directory\n")
    if !isBam c p then return fail "[main_cat] ERROR: input is not BAM or CRAM\n"
    let s := load p
    if chunks.isEmpty then h := s.header
    chunks := unlines (s.reads.map Rec.line) :: chunks
  if o.has "h" then
    let p := o.get "h"
    if !c.exists p then return fail (openErr p ++ "[bam_cat] ERROR: failed to read header file '" ++ p ++ "'\n")
    h := (load p).header
  return ({} : Resp).put (o.get "o" "-") (unlines (stamp c o h) ++ String.join chunks.reverse)

-- Partition by low bits of a Wang-mixed X31 hash, then order within the file.
private def hashName (s : String) : Nat := Id.run do
  let mut x : UInt32 := 0
  for b in bytes s do x := x * 31 + b.toUInt32
  x := x + ~~~(x <<< 15)
  x := x ^^^ (x >>> 10)
  x := x + (x <<< 3)
  x := x ^^^ (x >>> 6)
  x := x + ~~~(x <<< 11)
  return (x ^^^ (x >>> 16)).toNat

private def grouped (rs : List Rec) (o : Opts) : List Rec := Id.run do
  let n := max 1 (o.num "n" 64)
  let mut pending : List Rec := []
  let mut done := []
  let mut spill := []
  let cap := o.num "r" 10000
  for r in rs do
    if !o.has "f" then spill := r :: spill
    else if !r.has 2304 && r.has 64 != r.has 128 then
      if let some old := pending.find? (·.name == r.name) then
        pending := pending.filter (·.name != r.name)
        done := if r.has 64 then old :: r :: done else r :: old :: done
      else
        pending := r :: pending
        if pending.length > cap then
          spill := pending.getLast?.getD r :: spill
          pending := pending.dropLast
  let keyed : List ((Nat × Nat × String × Nat) × Rec) := (pending ++ spill).reverse.map fun r =>
    let h := hashName r.name
    ((h % n, h, r.name, r.flag &&& 192), r)
  return done.reverse ++ ((keyed.mergeSort fun a b =>
    let x := a.1
    let y := b.1
    if x.1 != y.1 then x.1 < y.1
    else if x.2.1 != y.2.1 then x.2.1 < y.2.1
    else if x.2.2.1 != y.2.2.1 then x.2.2.1 < y.2.2.1
    else x.2.2.2 <= y.2.2.2).map Prod.snd)

private def collate (c : Ctx) (load : String → Sam) : Resp := Id.run do
  let o := options c "orl@nT"
  let p := o.file
  if !c.exists p then return fail (openErr p ++ "[bamshuf] fail to open \"" ++ p ++ "\" for reading.\n")
  let s := load p
  if s.header.isEmpty && s.reads.isEmpty && !isBam c p then
    return fail ("[bamshuf] failed to read header from \"" ++ p ++ "\".\n")
  let hd := (hdr s.header "@HD").headD "@HD\tVN:1.6"
  let hd := tabs ((hd.splitOn "\t").filter (!·.startsWith "SS:"))
  let h := setField (setField hd "SO" "unsorted") "GO" "query" ::
    s.header.filter (!·.startsWith "@HD\t")
  let dest := if o.has "O" then "-" else o.get "o" (o.pos[1]?.getD "" ++ "." ++ ext o)
  let r : Resp := if s.bad == 0 then {err := s.warn} else fail (s.warn ++ "[bamshuf] error reading input.\n")
  return r.put dest (output (stamp c o h) (grouped s.reads o))

private def expand (fmt base id : String) (i : Nat) (o : Opts) : Except String String := do
  let mut pct := false
  let mut path := ""
  for ch in fmt.toList do
    if pct then
      pct := false
      match ch with
      | '%' => path := path ++ "%"
      | '*' => path := path ++ base
      | '#' => path := path ++ pad (o.num "p") (toString i)
      | '!' => path := path ++ id
      | '.' => path := path ++ ext o
      | _ => throw ("Unknown format code '%" ++ String.singleton ch ++ "'\n")
    else if ch == '%' then pct := true
    else path := path.push ch
  if pct then throw "Trailing '%' in filename format string\n"
  return path

private def split (c : Ctx) (load : String → Sam) : Resp := Id.run do
  let o := options c "fuhdpM@"
  let p := o.file
  if !c.exists p then return fail (openErr p ++ "Could not open merged input file \"" ++ p ++ "\"\n")
  let s := load p
  let key := o.get "d" "RG"
  let dynamic := o.has "d"
  let fmt := o.get "f" (if dynamic then "%*_%!.%." else "%*_%#.%.")
  let ids := (hdr s.header "@RG").map ident
  let mut names := if dynamic then [] else ids
  let mut buckets : Array Strs := Array.replicate names.length []
  let mut left := []
  let limit := int (o.get "M" "100")
  let mut msg := if o.has "v" then "@RG's found " ++ toString ids.length ++ "\n" else ""
  let mut code := 0
  let mut other := s.header
  if o.has "u" && o.has "h" then
    let f := o.get "h"
    if !c.exists f then return fail (openErr f ++ "Could not open unaccounted header file \"" ++ f ++ "\"\n")
    other := (load f).header
    if refsOf other != refsOf s.header then return fail "Unaccounted header file has incompatible targets.\n"
  for r in s.reads do
    let raw := r.tags.find? (·.startsWith (key ++ ":"))
    let tag := (raw.getD "")
    let val := drop tag 5
    let valid := raw.isSome && (take (drop tag 3) 1 == "Z" || (dynamic && take (drop tag 3) 1 == "i"))
    let i := names.idxOf val
    if valid && i == names.length && dynamic && (limit < 0 || i < limit.toNat) then
      names := names ++ [val]
      buckets := buckets.push []
    if valid && i < buckets.size then
      buckets := buckets.setIfInBounds i (r.line :: buckets[i]?.getD [])
    else if o.has "u" then left := r.line :: left
    else
      code := 1
      msg := msg ++ "Read \"" ++ r.name ++ "\" " ++
        (if raw.isNone then "has no " ++ key ++ " tag.\n"
         else if !valid then "has a " ++ key ++ " tag which is not a string.\n"
         else "has a " ++ key ++ " tag with unrecognised ID \"" ++ val ++ "\".\n")
      break
  let mut resp : Resp := {err := msg ++ s.warn, code := if s.bad > 0 then 1 else code}
  if o.has "u" then
    resp := resp.put (o.get "u") (unlines (stamp c o other) ++ unlines left.reverse)
  for name in names, i in [0:names.length] do
    let path ← match expand fmt (stem p) name i o with
      | .ok v => pure v
      | .error err => return fail (msg ++ err)
    let h := if key != "RG" then s.header else
      s.header.filter fun l => !l.startsWith "@RG\t" || ident l == name
    resp := resp.put path (unlines (stamp c o h) ++ unlines (buckets[i]?.getD []).reverse)
  return resp

-- Compare digit runs numerically, without converting ordinary name characters.
private def byName (a b : String) : Ordering := Id.run do
  let mut xs := a.toList
  let mut ys := b.toList
  for _ in [0:a.length] do
    let x :: xt := xs | break
    let y :: yt := ys | return .gt
    if x.isDigit && y.isDigit then
      let u := xs.takeWhile Char.isDigit
      let v := ys.takeWhile Char.isDigit
      let cmp := compare (nat (String.ofList u)) (nat (String.ofList v))
      if cmp != .eq then return cmp
      xs := xs.drop u.length
      ys := ys.drop v.length
    else
      if x != y then return compare x y
      xs := xt
      ys := yt
  return if ys.isEmpty then .eq else .lt

private def decimal (s : String) : Int :=
  let parts := (if s.startsWith "-" then drop s 1 else s).splitOn "."
  let fracPart := take (parts[1]?.getD "" ++ "000000000") 9
  let n := int (parts.headD "0" ++ fracPart)
  if s.startsWith "-" then -n else n

private def tagCmp (k : String) (a b : Rec) : Ordering :=
  let ty := fun (r : Rec) => take (field r.tags (k ++ ":")) 1
  let t := ty a
  let u := ty b
  if ["i","f"].contains t && ["i","f"].contains u then
    compare (decimal (a.tag k)) (decimal (b.tag k))
  else if t != u then compare t u
  else compare (a.tag k) (b.tag k)

private def before (o : Opts) (refs : Strs) (a b : Rec) : Bool := Id.run do
  if o.has "t" then
    let ord := tagCmp (o.get "t") a b
    if ord != .eq then return ord == .lt
  if o.has "n" || o.has "N" then
    let ord := if o.has "N" then compare a.name b.name else byName a.name b.name
    if ord != .eq then return ord == .lt
    let rank := fun (r : Rec) => (r.flag &&& 192) * 4096 + (r.flag &&& 2304)
    return rank a <= rank b
  if a.ref != b.ref then return refs.idxOf a.ref <= refs.idxOf b.ref
  if a.pos != b.pos then return a.pos < b.pos
  return (a.flag &&& 16) <= (b.flag &&& 16)

-- Merge ordered streams. Never reorder records within a source, even on ties.
private def mergeTwo (le : Rec → Rec → Bool) (xs ys : List Rec) : List Rec := Id.run do
  let mut left := xs
  let mut right := ys
  let mut acc := []
  for _ in [0:xs.length+ys.length] do
    let x :: xt := left | break
    let y :: yt := right | break
    if le x y then
      acc := x :: acc
      left := xt
    else
      acc := y :: acc
      right := yt
  return acc.reverse ++ left ++ right

private def hex (n : Nat) : String := Id.run do
  let mut x := n
  let mut ds := []
  for _ in [0:8] do
    ds := ("0123456789ABCDEF".toList[x%16]?.getD '0') :: ds
    x := x / 16
    if x == 0 then break
  return String.ofList ds

abbrev IdMap := List (String × String)

-- Allocate fresh IDs with the 48-bit seeded generator on collisions.
private def combine (prev add : Strs) (collapse : Bool) (seed : Nat) (forced := "") :
    Strs × IdMap × Nat := Id.run do
  let mut all := prev
  let mut mapping := []
  let mut state := seed
  let mut rows := add
  if forced != "" && rows.isEmpty then rows := ["@RG\tID:" ++ forced]
  for row in rows do
    let old := ident row
    let mut id := if forced != "" then forced else old
    let ids := all.map ident
    if ids.contains id && !collapse && forced == "" then
      for _ in [0:ids.length+1] do
        state := (25214903917 * state + 11) % 281474976710656
        id := old ++ "-" ++ hex (state >>> 17)
        if !ids.contains id then break
    mapping := (old,id) :: mapping
    if !ids.contains id then all := all ++ [setField row "ID" id]
  return (all, mapping, state)

private def translate (rs : List Rec) (rg prog : IdMap) (forced path : String) :
    List Rec × String := Id.run do
  let mut msg := ""
  let mut seen := []
  let mut out := []
  for read in rs do
    let mut tags := read.tags
    for (k, mapping) in [("RG",rg),("PG",prog)] do
      let old := read.tag k
      if old != "" then
        tags := tags.filter (!·.startsWith (k ++ ":"))
        if let some id := mapping.lookup old then
          tags := tags ++ [k ++ ":Z:" ++ id]
        else if !seen.contains (k,old) then
          seen := (k,old) :: seen
          msg := msg ++ "[W::bam_translate] " ++ k ++ " tag \"" ++ old ++ "\" on read \"" ++ read.name ++
            "\" encountered with no corresponding entry in header of \"" ++ path ++ "\", tag lost. Unknown tags are only reported once per input file for each tag ID.\n"
    if forced != "" then tags := (tags.filter (!·.startsWith "RG:")) ++ ["RG:Z:" ++ forced]
    out := { read with tags } :: out
  return (out.reverse,msg)

private def merge (c : Ctx) (load : String → Sam) : Resp := Id.run do
  let o := options c "tolRhsbLO@"
  let dest := o.get "o" o.file
  let fs ← match inputs c o (if o.has "o" then o.pos else o.pos.drop 1) with
    | .ok paths => pure paths
    | .error e => return e
  if dest != "-" && c.exists dest && !o.has "f" then
    return fail ("[bam_merge] File '" ++ dest ++ "' exists. Please apply '-f' to overwrite. Abort.\n")
  if fs.isEmpty then return fail "samtools merge: You must specify at least one (and usually two or more) input files\n"
  if o.has "X" && fs.length % 2 != 0 then
    return fail "samtools merge: Odd number of filenames detected! Each BAM should have an associated index file\n"
  let fs := if o.has "X" then fs.take (fs.length / 2) else fs
  let mut hd := ""
  let mut sq := []
  let mut refs := []
  let mut rg := []
  let mut prog := []
  let mut co := []
  let mut seed := (o.num "s" 0) * 65536 + 13070
  let mut streams := []
  let mut msg := ""
  let mut warn := ""
  let mut failed := false
  let paths := (if o.has "h" then [o.get "h"] else []) ++ fs
  for p in paths, i in [0:paths.length] do
    let custom := i == 0 && o.has "h"
    if !c.exists p then
      return fail (msg ++ openErr p ++ "samtools merge: fail to open \"" ++ p ++ "\": No such file or directory\n")
    let s := load p
    if s.header.isEmpty && s.reads.isEmpty && !isBam c p then
      return fail (msg ++ s.warn ++ "samtools merge: failed to read header from \"" ++ p ++ "\"\n")
    if hd == "" then hd := (hdr s.header "@HD").headD ""
    let mut prev := 0
    for line in hdr s.header "@SQ" do
      let name := field (line.splitOn "\t") "SN:"
      let tid := refs.idxOf name
      if tid == refs.length then
        sq := sq ++ [line]
        refs := refs ++ [name]
      if tid < prev && !o.has "n" && !o.has "N" then
        msg := msg ++ "[bam_merge_core] Order of targets in file " ++ p ++ " caused coordinate sort to be lost\n"
      prev := tid
    if i == 0 then co := hdr s.header "@CO"
    let forced := if o.has "r" && !custom then stem p else ""
    let (newRG,rm,next) := combine rg (hdr s.header "@RG") (o.has "c") seed forced
    let (newPG,pm,state) := combine prog (hdr s.header "@PG") (o.has "p") next
    seed := state
    let fixLink := fun (k line : String) =>
      let id := field (line.splitOn "\t") (k ++ ":")
      match pm.lookup id with
      | none => line
      | some v => setField line k v
    rg := rg ++ (newRG.drop rg.length).map (fixLink "PG")
    prog := prog ++ (newPG.drop prog.length).map (fixLink "PP")
    if !custom then
      if o.has "R" || o.has "L" then
        return fail (msg ++ "[E::idx_find_and_load] Could not retrieve index file for '" ++ p ++ "'\n[bam_merge_core] Region requested, but no index available for \"" ++ p ++ "\".\n")
      let (rs,w) := translate s.reads rm pm forced p
      warn := warn ++ s.warn ++ w
      streams := rs :: streams
      if s.bad > 0 then
        failed := true
        warn := warn ++ "[bam_merge_core] truncated file. Aborting\n"
  if hd == "" then msg := msg ++ "[W::bam_merge_core2] No @HD tag found.\n"
  let h := (if hd.isEmpty then [] else [hd]) ++ sq ++ rg ++ prog ++ co
  let reads := streams.reverse.foldl (mergeTwo (before o refs)) []
  let r : Resp := {err := msg ++ warn, code := if failed then 1 else 0}
  return r.put dest (output (stamp c o h) reads)

def run (c : Ctx) (loadSam : String → Sam) : Resp :=
  match c.cmd with
  | "merge" => merge c loadSam
  | "split" => split c loadSam
  | "collate" => collate c loadSam
  | "cat" => cat c loadSam
  | _ => fail ""

end Aln.Groups
