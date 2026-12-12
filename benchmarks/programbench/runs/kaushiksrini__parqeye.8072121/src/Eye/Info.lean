import LojitaCtx.Posix.Types
import Eye.Types
import Eye.Screen
import Eye.View
import Eye.Format
namespace Eye.Info
open Eye.Types Eye.Screen Eye.View

def roundDiv (n d : Nat) : Nat :=
  if n%d*2 > d || (n%d*2 == d && n/d%2 == 1) then n/d+1 else n/d

def fixed (n d : Nat) (precision : Nat := 2) : String :=
  let unit := 10^precision
  let z := roundDiv (n*unit) d
  let digits := toString (z%unit)
  toString (z/unit) ++ "." ++ rep (precision-digits.length) '0' ++ digits

def bytes (n : Nat) (detail := true) : String :=
  if n < 1024 then toString n ++ " B" else
    let p := min (n.log2/10) 5
    let unit := #["","K","M","G","T","P"][p]!
    fixed n (1024^p) (if detail then 2 else 1) ++ " " ++ unit ++ if detail then "iB" else "B"

def commas (n : Nat) : String := Id.run do
  let s := toString n
  let mut out := ""
  for c in s.toList, i in [:s.length] do
    if i > 0 && (s.length-i)%3 == 0 then out := out.push ','
    out := out.push c
  return out

def codec (i : Nat) : String :=
  #["UNCOMPRESSED","SNAPPY","GZIP(GzipLevel(6))","LZO","BROTLI(BrotliLevel(1))","LZ4","ZSTD(ZstdLevel(1))","LZ4_RAW"][i]?.getD "UNKNOWN"
def encoding (i : Nat) : String :=
  #["PLAIN","","PLAIN_DICTIONARY","RLE","BIT_PACKED","DELTA_BINARY_PACKED","DELTA_LENGTH_BYTE_ARRAY",
    "DELTA_BYTE_ARRAY","RLE_DICTIONARY","BYTE_STREAM_SPLIT"][i]?.getD "UNKNOWN"
def physical (i : Nat) : String :=
  #["BOOLEAN","INT32","INT64","INT96","FLOAT","DOUBLE","BYTE_ARRAY","FIXED_LEN_BYTE_ARRAY"][i]?.getD "group"
def repetition (i : Nat) : String := #["REQUIRED","OPTIONAL","REPEATED"][i]?.getD ""
def colsOf (table : Table) := table.groups.toList.flatMap fun g => g.cols.toList
def sizes (cols : List Chunk) :=
  cols.foldl (fun (r,s) c => (r+c.raw,s+c.size)) (0,0)
def names (xs : List String) := String.intercalate ", " xs.eraseDups.mergeSort

def metadata (t : Table) (w h : Nat) : Paint := do
  let cols := colsOf t
  let (raw,size) := sizes cols
  let codecs := cols.map (fun c => codec c.codec)
  let summary := names (codecs.eraseDups.map fun s => s ++ "(" ++ toString (codecs.count s) ++ ")")
  let entries := [
    ("Format version", toString t.version),("Created by", t.creator),
    ("Rows", commas t.count),("Columns", commas (t.fields.filter (·.typ != 8)).size),
    ("Row groups", commas t.groups.size),("Size (raw)", bytes raw),
    ("Size (compressed)", bytes size),("Compression ratio", fixed raw size ++ "x"),
    ("Codecs (cols)",summary), ("Encodings",names (cols.flatMap fun c => c.encodings.map encoding)),
    ("Avg row size",bytes (raw/t.count))]
  let request := 23 + entries.foldl (fun m x => max m x.2.utf8ByteSize) 20
  let x := (w+2-request)/2
  let width := min (w-x) request
  let y := 3 + (h-15)/2
  let previous ← get
  box x y width (min 13 (h-y))
  if h > y && y+13 ≥ h then
    for j in [:width] do
      let k := (h-1)*w+x+j
      let ink := previous.grid[k]!.ink
      let symbol := if j == 0 then "╰" else if j == width-1 then "╯" else "─"
      put (x+j) (h-1) symbol ink
  center (x+1) y (width-2) [("File Metadata",bold 3)]
  for (k,v) in entries, i in [:entries.length] do
    put (x+1) (y+1+i) (rep (18-k.length) ++ k) (bold 4)
    if y+2+i == h then
      for c in v.toList, j in [:w-x-20] do
        let k := (h-1)*w+x+20+j
        put (x+20+j) (h-1) (String.singleton c) previous.grid[k]!.ink
    else put (x+20) (y+1+i) v

def hexDigit (x : Nat) := Char.ofNat (if x < 10 then 48+x else 87+x)

def statStr (f : Field) (v : Value) : String := Id.run do
  if v.absent then return "NULL"
  let bs := v.bytes
  if f.typ == 6 || f.typ == 7 then
    if let some s := String.fromUTF8? bs then return s
  if f.typ == 0 || f.typ ≥ 6 then
    return bs.data.foldl (fun s b => (s.push (hexDigit (b.toNat/16))).push (hexDigit (b.toNat%16))) ""
  if f.typ == 4 || f.typ == 5 then
    let s := Eye.Format.format f.typ 99 0 bs
    let parts := s.splitOn "."
    if let a::b::_ := parts then
      let neg := if a.startsWith "-" then "-" else ""
      let n := ((a.replace "-" "" ++ b).toNat?).getD 0
      return neg ++ fixed n (10^b.length) 4
    return s
  return Eye.Format.format f.typ 99 0 bs

def bound (f : Field) (stats : Value) (low : Bool) : String :=
  let s := stats.get (if low then 6 else 5)
  statStr f (if s.absent then stats.get (if low then 2 else 1) else s)

def statRow (t : Table) (f : Field) (index : Nat) : Array String := Id.run do
  let start := #[repetition f.rep,physical f.typ]
  if f.typ == 8 then return start
  let cols := t.groups.toList.filterMap (fun g => g.cols[index]?)
  let (raw,size) := sizes cols
  let a := cols.headD default
  let last := cols.getLast?.getD default
  return start ++ #[bytes size false,bytes raw false,if size == 0 then "N/A" else fixed raw size ++ "x",
    names (cols.flatMap fun c => c.encodings.map encoding),names (cols.map fun c => codec c.codec),
    bound f a.stats true, bound f last.stats false,
    toString (cols.foldl (fun n c => n+(c.stats.get 3).nat) 0)]

def treeWidth (t : Table) (groups := false) : Nat :=
  t.fields.foldl (fun w f => max w (f.name.utf8ByteSize + f.depth*3 + 8)) 25 - (if groups then 1 else 0)

def treeLabel (t : Table) (i : Nat) : String := Id.run do
  if i == 0 then return "└─ root"
  let f := t.fields[i-1]!
  let mut title := "   "
  for d in [1:f.depth+1] do
    let mut more := false
    for j in [i:t.fields.size] do
      let next := t.fields[j]!
      if next.depth ≤ d then
        more := next.depth == d
        break
    if d == f.depth then title := title ++ (if more then "├─ " else "└─ ")
    else title := title ++ (if more then "│  " else "   ")
  return title ++ f.name

def tree (t : Table) (width h field first : Nat) : Paint := do
  box 0 3 width (h-4)
  center 1 3 (width-2) [("Schema Tree",bold 3)]
  let key : Spans := [("Leaf",fg 15),(", ",{}),("Group",fg 2)]
  center 1 (h-2) (width-2) (if field == 0 then key else key ++ [(", ",{}),("Selected",bold 3)])
  let count := t.fields.size+1
  for y in [:h-6] do
    let i := first+y
    if i ≥ count then break
    let ink := if i == 0 then fg 11 else if i == field then selectInk
      else if t.fields[i-1]!.typ == 8 then fg 2 else fg 15
    put 1 (4+y) (pad (treeLabel t i) (width-2)) ink (width-2)
  if count > h-6 then
    let thumb := max 1 ((h-4)*(h-6)/count)
    let start := first*(h-4-thumb)/(count-(h-6))
    for i in [:h-4] do
      if i ≥ start && i < start+thumb then put width (3+i) "█" (fg 7)
      else put width (3+i) "│" (fg 3)

def headings := #["Repetition","Physical","Compressed","Uncompressed","Ratio","Encodings","Compression","Min","Max","Nulls"]

def schema (t : Table) (w h : Nat) (cur : Cursor) : Paint := do
  let tw := min (if t.fields.size+1 > h-6 then w-1 else w) (treeWidth t)
  tree t tw h cur.field cur.first
  let x := tw + (if t.fields.size+1 > h-6 then 1 else 0)
  let width := w-x-2
  box x 3 (w-x) (h-4)
  center (x+1) 3 width [("Column Statistics",bold 2)]
  let mut idx := 0
  let mut rows := #[]
  for f in t.fields do
    rows := rows.push (statRow t f idx)
    if f.typ != 8 then idx := idx+1
  let num := max 1 ((w-x-4)/12)
  let offset := min cur.stat (headings.size-num)
  for i in [:h-7] do
    if i+cur.first+1 == cur.field && cur.field > 0 then put (x+1) (5+i) (rep width) selectInk
  let mut dx := 0
  for j in [offset:min (offset+num) headings.size] do
    if dx ≥ width then break
    let title := headings[j]!
    let span := rows.foldl (fun n r => max n (r[j]?.getD "").utf8ByteSize) title.length + 1
    put (x+1+dx) 4 (pad title span) (bold 3) (width-dx)
    for i in [:h-7] do
      let k := cur.first+i
      if k ≥ rows.size then break
      let ink := if cur.field == k+1 then selectInk else if t.fields[k]!.typ == 8 then fg 2 else {}
      put (x+1+dx) (5+i) (rows[k]![j]?.getD "") ink (width-dx)
    dx := dx+span+1

end Eye.Info
