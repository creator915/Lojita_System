import Aln.Core
import Aln.Usage
namespace Aln.Fa
open Aln.Core

-- Little-endian MD5 on a normalized dictionary entry.
private def constants : Array UInt32 := #[
  0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
  0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
  0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
  0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
  0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
  0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
  0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
  0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

private def shifts : Array UInt32 :=
  #[7,12,17,22, 5,9,14,20, 4,11,16,23, 6,10,15,21]

private def hexWord (x : UInt32) : String := Id.run do
  let digits := "0123456789abcdef".toList
  let mut s := ""
  for i in [0:4] do
    let b := (x >>> (8*i).toUInt32).toUInt8.toNat
    s := (s.push (digits[b/16]?.getD '0')).push (digits[b%16]?.getD '0')
  return s

def md5 (s : String) : String := Id.run do
  let n := s.utf8ByteSize
  let mut buf := s.toUTF8.push 128
  for _ in [0:(119 - n%64)%64] do buf := buf.push 0
  for i in [0:8] do buf := buf.push ((8*n) >>> (8*i)).toUInt8
  let mut a0 : UInt32 := 0x67452301
  let mut b0 : UInt32 := 0xefcdab89
  let mut c0 : UInt32 := 0x98badcfe
  let mut d0 : UInt32 := 0x10325476
  for block in [0:buf.size / 64] do
    let mut a := a0
    let mut b := b0
    let mut c := c0
    let mut d := d0
    for i in [0:64] do
      let (f,g) :=
        if i < 16 then ((b &&& c) ||| ((~~~b) &&& d), i)
        else if i < 32 then ((d &&& b) ||| ((~~~d) &&& c), (5*i+1)%16)
        else if i < 48 then (b ^^^ c ^^^ d, (3*i+5)%16)
        else (c ^^^ (b ||| (~~~d)), (7*i)%16)
      let mut x := a + f + constants[i]!
      for j in [0:4] do
        x := x + (buf[64*block + 4*g + j]!.toUInt32 <<< (8*j).toUInt32)
      let r := shifts[4*(i/16)+i%4]!
      a := d
      d := c
      c := b
      b := b + ((x <<< r) ||| (x >>> (32-r)))
    a0 := a0 + a
    b0 := b0 + b
    c0 := c0 + c
    d0 := d0 + d
  return hexWord a0 ++ hexWord b0 ++ hexWord c0 ++ hexWord d0

private def firstWord (s : String) :=
  String.ofList ((trim s).toList.takeWhile (!·.isWhitespace))

private def graphic (s : String) :=
  String.ofList (s.toList.filter (fun ch => ch.toNat > 32 && ch.toNat < 127))

private def uri (cwd p : String) :=
  let path := if p.startsWith "/" then p else cwd ++ "/" ++ p
  let parts := (path.splitOn "/").foldl (fun xs x =>
    if x == ".." then xs.drop 1 else if x == "." || x == "" then xs else x :: xs) ([] : Strs)
  "file:///" ++ String.intercalate "/" parts.reverse

private def aliases (name : String) : String :=
  if name == "MT" then "chrM,chrMT,M"
  else if name == "chrM" then "MT,M,chrMT"
  else if name.startsWith "chr" then drop name 3 else "chr" ++ name

private def optionError (cmd : String) (o : Opts) (keys : Strs) : Option Resp := do
  if o.missing != "" then
    return fail (cmd ++ ": option requires an argument -- '" ++ o.missing ++ "'\n")
  let (bad,_) ← o.opts.find? fun pair => !keys.contains pair.1
  return fail (cmd ++ (if bad.length == 1 then ": invalid option -- '" else ": unrecognized option '--") ++ bad ++ "'\n")

private def dict (c : Ctx) : Resp := Id.run do
  let o := parse c.args "alosu" [] [("assembly","a"),("alias","A"),("alternative-name","A"),("no-header","H"),
    ("alt","l"),("output","o"),("species","s"),("uri","u")]
  if let some err := optionError c.cmd o ["a","l","o","s","u","H","A"] then return err
  let p := o.file
  for path in (o.all "l" ++ [p]) do
    if !c.exists path then
      return fail ("samtools dict: Cannot open " ++ path ++ ": No such file or directory\n")
  let alt := if o.has "l" then (lines (c.read (o.get "l"))).map firstWord else []
  let tag := fun (k t : String) => if o.has k then "\t" ++ t ++ ":" ++ o.get k else ""
  let tags := 
    (if o.has "u" then tag "u" "UR" else if p == "-" then "" else "\tUR:" ++ uri c.cwd p) ++ tag "a" "AS" ++ tag "s" "SP"
  let mut out := if o.has "H" then "" else "@HD\tVN:1.0\tSO:unsorted\n"
  let mut name := ""
  let mut data := ""
  let ls := lines (c.read p)
  let ls := if (ls.headD "").startsWith "@" then ls.zipIdx.filterMap (fun (l,i) =>
    if i%4 == 0 then some (">" ++ drop l 1) else if i%4 == 1 then some l else none) else ls
  for l in ls ++ [">"] do
    if l.startsWith ">" then
      if name != "" then
        out := out ++ tabs ["@SQ", "SN:" ++ name, "LN:" ++ toString data.utf8ByteSize,
          "M5:" ++ md5 data] ++ (if alt.contains name then "\tAH:*" else "") ++
          (if o.has "A" then "\tAN:" ++ aliases name else "") ++ tags ++ "\n"
      name := firstWord (drop l 1)
      data := ""
    else data := data ++ (graphic l).toUpper
  return Resp.put {} (o.get "o") out

private structure Entry where
  name : String := ""
  size : Nat := 0
  offset : Nat := 0
  bases : Nat := 0
  width : Nat := 0
  qual : Nat := 0
  deriving Inhabited

private def row (e : Entry) (fq : Bool) : String :=
  tabs (e.name :: ([e.size,e.offset,e.bases,e.width] ++ if fq then [e.qual] else []).map toString)

private def readIndex (s : String) (fq : Bool) : Except String (List Entry) := do
  let mut entries := []
  for line in lines s do
    let fields := line.splitOn "\t"
    let nums := fields.drop 1
    if nums.length < (if fq then 5 else 4) || nums.any (·.toNat?.isNone) then
      throw "[E::fai_read] Could not understand FASTA index file\n"
    let n := fun (i : Nat) => nat (nums[i]?.getD "")
    entries := (⟨fields.headD "",n 0,n 1,n 2,n 3,n 4⟩ : Entry) :: entries
  return entries.reverse

-- Keep physical width separate from displayed characters (e.g. CRLF).
private def build (src : String) (fq : Bool) : Except String (List Entry × String) := do
  let mut entries : List Entry := []
  let mut e : Entry := {}
  let mut pos := 0
  let mut lineno := 0
  let mut qlen := 0
  let mut shortLine := false
  let mut warn := ""
  let ls := src.splitOn "\n"
  let ls := if ls.getLast? == some "" then ls.dropLast else ls
  if ls.isEmpty then throw "[E::fai_build_core] File truncated at line 1\n"
  let last := ls.length + 1
  for l in ls ++ [if fq then "@" else ">"] do
    lineno := lineno + 1
    let here := " at line " ++ toString lineno ++ "\n"
    let width := l.utf8ByteSize + 1
    let count := (graphic l).length
    pos := pos + width
    if fq && e.qual != 0 && qlen < e.size then
      if lineno == last then throw "[E::fai_build_core] Format error, unexpected end of file\n"
      qlen := qlen + count
      if qlen > e.size || (width != e.width && qlen < e.size) then
        throw ("[E::fai_build_core] Quality line length too long in '" ++ e.name ++ "'" ++ here)
    else if l.startsWith (if fq then "@" else ">") then
      if e.name != "" then
        if fq && e.qual == 0 then
          throw "[E::fai_build_core] Format error, unexpected end of file\n"
        if entries.any (·.name == e.name) then
          warn := warn ++ "[W::fai_insert_index] Ignoring duplicate sequence \"" ++ e.name ++
            "\" at byte offset " ++ toString e.offset ++ "\n"
        else entries := e :: entries
      e := {name := firstWord (drop l 1), offset := pos}
      shortLine := false
      qlen := 0
    else if fq && l.startsWith "+" then
      e := {e with qual := pos}
    else if count == 0 then
      if e.size != 0 then shortLine := true
      else e := {e with offset := pos}
    else if e.name == "" || e.qual != 0 then
      throw ("[E::fai_build_core] Format error, unexpected \"" ++ take l 1 ++ "\"" ++ here)
    else if e.size == 0 then
      e := {e with bases := count, width, size := count}
    else
      if shortLine then
        throw ("[E::fai_build_core] Format error, unexpected \"" ++ take l 1 ++ "\"" ++ here)
      if width > e.width then
        throw ("[E::fai_build_core] Different line length in sequence '" ++ e.name ++ "'" ++ here)
      shortLine := width < e.width
      e := {e with size := e.size + count}
  if entries.isEmpty || (fq && qlen != 0) then
    throw "[E::fai_build_core] Format error, unexpected end of file\n"
  return (entries.reverse, warn)

private def slice (buf : ByteArray) (e : Entry) (offset start stop : Nat) : String :=
  let loc := fun (i : Nat) => offset + i / e.bases * e.width + i % e.bases
  if start >= stop || e.bases == 0 || e.width < e.bases then ""
  else
    let data := buf.extract (min buf.size (loc start)) (min buf.size (loc (stop-1) + 1))
    take (graphic ((String.fromUTF8? data).getD "")) (stop-start)

private def interval (s : String) (size : Nat) : Option (Nat × Nat) := do
  match (s.replace "," "").splitOn "-" with
  | [a,b] =>
    let start ← if a == "" then some 0 else a.toNat?
    let stop ← if b == "" then some size else b.toNat?
    if start > stop && b != "" then none
    return (start-1, if a == "0" then 0 else stop)
  | [a] =>
    if a == "" then return (0,size)
    let start ← a.toNat?
    return (start-1,size)
  | _ => none

private def region (entries : List Entry) (s : String) : Option (Entry × Nat × Nat) := do
  if let some e := entries.find? (·.name == s) then return (e,0,e.size)
  let parts := s.splitOn ":"
  let key := if parts.length == 1 then s else String.intercalate ":" parts.dropLast
  let name := if key.startsWith "{" && key.endsWith "}" then take (drop key 1) (key.length-2) else key
  let e ← entries.find? (·.name == name)
  let (a,b) ← interval (if parts.length == 1 then "" else parts.getLast?.getD "") e.size
  return (e,a,b)

private def wrap (s : String) (n : Nat) : String := Id.run do
  if s.isEmpty then return ""
  if n == 0 || n >= s.length then return s ++ "\n"
  let mut out := ""
  let mut col := 0
  for ch in s.toList do
    out := out.push ch
    col := col+1
    if col == n then
      out := out.push '\n'
      col := 0
  return if col == 0 then out else out.push '\n'

private def reverseText (s : String) : String :=
  String.ofList (s.toList.reverse.map fun ch =>
    let i := "=ACMGRSVTWYHKDBNUacmgrsvtwyhkdbnu".toList.idxOf ch
    "=TGKCYSBAWRDMHVNAtgkcysbawrdmhvna".toList[i]?.getD ch)

private def mark (mode : String) (rev : Bool) : Option String :=
  match mode with
  | "rc" => some (if rev then "/rc" else "")
  | "no" => some ""
  | "sign" => some (if rev then "(-)" else "(+)")
  | _ => match mode.splitOn "," with
    | ["custom",pos,neg] => some (if rev then neg else pos)
    | _ => none

private def fetch (buf : ByteArray) (o : Opts) (entries : List Entry)
    (requests : Strs) (fq : Bool) (suffix : String) (base : Resp) : Resp := Id.run do
  let rev := o.has "i"
  let path := o.get "o" "-"
  let mut out := ""
  let mut r := base
  let badWidth := (o.get "n").startsWith "-"
  if badWidth then
    r := {r with err := "[faidx] bad line length '" ++ o.get "n" ++ "', using default:60\n" ++ r.err}
  for key in requests do
    out := out ++ (if fq then "@" else ">") ++ key ++ suffix ++ "\n"
    match region entries key with
    | none =>
      let w := "[W::fai_get_val] Reference " ++ key ++ " not found in FASTA file, returning empty sequence\n"
      let err := r.err ++ w ++ w ++ "[faidx] Failed to fetch sequence in " ++ key ++ "\n"
      if !o.has "c" then
        return Resp.put {r with err, code := 1} path out
      r := {r with err}
      if fq then out := out ++ "+\n"
    | some (e,a,b) =>
      let stop := min e.size b
      let data := slice buf e e.offset a stop
      if data.isEmpty then r := {r with err := r.err ++ "[faidx] Zero length sequence: " ++ key ++ "\n"}
      else if b > e.size || data.length < stop-a then
        r := {r with err := r.err ++ "[faidx] Truncated sequence: " ++ key ++ "\n"}
      let n := if !o.has "n" then e.bases else if badWidth then 60 else o.num "n"
      out := out ++ wrap (if rev then reverseText data else data) n
      if fq then
        let qual := slice buf e e.qual a stop
        out := out ++ "+\n" ++ wrap (if rev then String.ofList qual.toList.reverse else qual) n
  r := r.put path out
  if o.has "write-index" && path != "-" then
    if let .ok (idx,_) := build out fq then
      r := r.put (path ++ ".fai") (unlines (idx.map (row · fq)))
  return r

def run (c : Ctx) : Resp := Id.run do
  if c.cmd == "dict" then return dict c
  let o := parse c.args "nor@" ["mark-strand","fai-idx","gzi-idx","output-fmt-option","verbosity"]
    [("output","o"),("length","n"),("region-file","r"),("continue","c"),
     ("reverse-complement","i"),("fastq","f"),("threads","@")]
  if let some err := optionError c.cmd o ["n","o","r","@","mark-strand","fai-idx","gzi-idx",
      "output-fmt-option","verbosity","c","i","f","write-index"] then return err
  let fq := c.cmd == "fqidx" || o.has "f"
  let p := o.file
  let idx := o.get "fai-idx" (p ++ ".fai")
  let some suffix := mark (o.get "mark-strand" "rc") (o.has "i")
    | return fail ("[faidx] Unknown --mark-strand option \"" ++ o.get "mark-strand" ++ "\"\n" ++ Usage.usage c.cmd)
  let keys := (if o.has "r" then lines (c.read (o.get "r")) else []) ++ o.pos.drop 1
  let query := o.has "r" || o.pos.length > 1
  let existing := query && c.exists idx
  let failure := "[faidx] Could not " ++ (if query then "load" else "build") ++ " fai index " ++ idx ++ "\n"
  let some raw := c.raw p
    | return fail ((if existing then "[E::fai_load3_core] Failed to open FASTA file " ++ p ++
        " : No such file or directory\n" else "[E::fai_build3_core] Failed to open the file " ++ p ++ " : No such file or directory\n") ++ failure)
  let mut r : Resp := {}
  let mut entries := []
  if existing then
    match readIndex (c.read idx) false with
    | .error err => return fail (err ++ failure)
    | .ok es => entries := es
  else
    let src := str raw
    let fastqInput := src.trimAsciiStart.toString.startsWith "@"
    match build src fastqInput with
    | .error err => return fail (err ++ failure)
    | .ok (es,warn) =>
      entries := es
      r := Resp.put {err := warn} idx (unlines (es.map (row · fastqInput)))
  if !query then return r
  if fq && entries.any (·.qual == 0) then
    let err := "[E::fai_read] Possibly this is a FASTA index, try using faidx.  Problem in " ++ idx ++ " line 1\n" ++
      "[E::fai_load3_core] Failed to read FASTQ index " ++ idx ++ "\n"
    return {r with code := 1, err := r.err ++ err ++ failure}
  if o.has "r" && !c.exists (o.get "r") then
    return {r with code := 1, err := r.err ++ "[faidx] Failed to open \"" ++ o.get "r" ++ "\" for reading.\n"}
  return fetch raw.toByteArray o entries keys fq suffix r

end Aln.Fa
