import LojitaCtx.Posix.Types
import Eye.Types
import Eye.Compact
import Eye.Screen
import Eye.View
import Eye.Info
namespace Eye.Groups
open Eye.Types Eye.Screen Eye.View Eye.Info

def ratioUnit := 1000000
def metrics (g : Group) : Array Nat :=
  let (r,s) := sizes g.cols.toList
  #[g.count,s,r,roundDiv (r*ratioUnit) s]

def measure (i n : Nat) :=
  if i == 0 then commas n else if i == 3 then fixed n ratioUnit else bytes n

def meter (x w i n : Nat) : Paint := do
  box x 3 w 3 (fg 7) false
  put (x+1) 3 s!" Row Group: {i+1} / {n} " (bold 7) (w-2)
  let a := i*(w-2)/n
  let b := (i+1)*(w-2)/n
  put (x+1) 4 (rep (w-2) '─') (fg 15)
  put (x+1+a) 4 (rep (b-a) '█') (fg 4)

def segment (w i : Nat) := (w*i+2)/4

def card (x w : Nat) (name value low high : String) : Paint := do
  box x 6 w 3 (fg 4) false
  put (x+1) 6 name (bold 12) (w-2)
  center (x+1) 7 (w-2) [(value,bold 3)]
  center (x+1) 8 (w-2) [(low,bold 14),(" / ",bold 15),(high,bold 13)]

def tickSize (n : Nat) : String :=
  if n < 1024 then toString n else if n < 1048576 then fixed n 1024 1 ++ "K"
  else fixed n 1048576 1 ++ "M"

def chart (x y w h : Nat) (data : Array (Array Nat)) (ratio : Bool) : Paint := do
  if h == 0 || w == 0 then return
  let n := data.size
  let top := data.foldl (fun m a => max m (if ratio then a[3]! else max a[1]! a[2]!)) 0
  let ceiling := if ratio then top*11/10 else top*3/2
  let base := if ratio then ratioUnit else 0
  let amplitude := ceiling-base
  let mut ticks := #[]
  for i in [:4] do
    let num := base * (1+i) + ceiling * (3-i)
    ticks := ticks.push (if ratio then fixed (num+1) (4*ratioUnit) 1 ++ "x" else tickSize (roundDiv (top*3*(3-i)) 8))
  let margin := ticks.foldl (fun m s => max m s.length) 0
  if ratio then put x y "Compression Ratio" (fg 3) w
  else center x y w [("Compressed",bold 12),(" vs ",{}),("Uncompressed",bold 9),(" (B)",{})]
  if h < 3 then
    if h ≥ 2 then put x (y+h-1) "Row Group" (fg 8) w
    return
  let plot := max 1 (h-4)
  let axis := x+margin
  let span := w-margin-1
  for j in [:plot] do put axis (y+1+j) "│" (fg 15)
  for i in [:min 4 plot] do
    let j := if plot < 4 then i else (i*(plot-1)+2)/3
    put x (y+1+j) ticks[i]!
  if h ≥ 5 then put axis (y+h-3) ("└" ++ rep span '─') (fg 15)
  if n > 1 && h ≥ 4 then
    let m := min 4 n
    for j in [:m] do
      let label := toString (if j == 0 then 1 else if j+1 == m then n else (j+1)*n/m)
      let dx := if j == 0 then 0 else if j+1 == m then span+1-label.length
        else (span*(j+1))/m - label.length/2
      put (axis+dx) (y+h-2) label
  put x (y+h-1) "Row Group" (fg 8) w
  for i in [:n] do
    let dx := (span-1)*(2*i+1)/(2*n)
    for k in (if ratio then [3] else [1,2]) do
      let v := data[i]![k]!
      if v < base || v > ceiling then continue
      let dy := if ratio then (plot-1)*(ceiling-v)/amplitude else (plot-1)*(3*top-2*v)/(3*top)
      put (axis+1+dx) (y+1+dy) "•" (fg (if k == 3 then 3 else if k == 2 then 1 else 4))

def summary (t : Table) (x w h group : Nat) : Paint := do
  let data := t.groups.map metrics
  let row := data[group]?.getD #[0,0,0,0]
  for k in [:4], name in ["Rows","Compressed","Uncompressed","Ratio"] do
    let small := data.foldl (fun m a => min m a[k]!) row[k]!
    let big := data.foldl (fun m a => max m a[k]!) row[k]!
    let dx := segment w k
    card (x+dx) (segment w (k+1)-dx) name (measure k row[k]!) (measure k small) (measure k big)
  let half := (h-9)/2
  chart x 9 ((w+1)/2) half data false
  chart x (9+half) ((w+1)/2) (h-10-half) data true

def pairs (x y w h col : Nat) (title : String) (kv : List (String × String)) : Paint := do
  if h == 0 then return
  box x y w h (fg col) false
  put (x+1) y title (fg col) (w-2)
  for (a,b) in kv, i in [:h-2] do
    put (x+1) (y+1+i) (pad a 18) (bold (if col == 4 then 6 else col)) (min 18 (w-2))
    put (x+20) (y+1+i) (pad b (w-21)) (fg 15) (w-21)

def pageRows (bs : ByteArray) (c : Chunk) (n : Nat) : Array (Array String) := Id.run do
  let mut a := #[#["#","Page Type","Size","Rows","Encoding"]]
  let mut pos := c.offset
  for i in [:n] do
    if pos ≥ c.offset+c.size then break
    let .ok (v,p) := Eye.Compact.record bs pos | break
    pos := p+(v.get 3).nat
    let kind := (v.get 1).nat
    let hdr := v.get (if kind == 2 then 7 else if kind == 3 then 8 else 5)
    let enc := (hdr.get (if kind == 3 then 4 else 2)).nat
    let encName := #["Plain","","Plain Dictionary","RLE","BitPacked","DeltaBinaryPacked","DeltaLengthByteArray",
       "DeltaByteArray","RLE Dictionary","ByteStreamSplit"][enc]?.getD "Unknown"
    a := a.push #[toString (i+1), if kind == 2 then "Dictionary Page" else if kind == 3 then "Data Page V2" else "Data Page",
      bytes (v.get 2).nat, toString (hdr.get 1).nat, encName]
  return a

def pages (bs : ByteArray) (c : Chunk) (x w h : Nat) : Paint := do
  box x 10 w h (fg 8) false
  put (x+1) 10 "Pages" (fg 8) (w-2)
  let rows := pageRows bs c (h-3)
  let a := w-9
  let layout := #[0,4,5+(a*3+5)/11,6+(a*6+5)/11,7+(a*8+5)/11,w-1]
  for row in rows, i in [:h-2] do
    for v in row, j in [:5] do
      let color := if i == 0 then bold 3 else fg (if j == 1 then 6 else if j == 4 then 2 else 15)
      let width := layout[j+1]!-layout[j]!-1
      put (x+1+layout[j]!) (11+i) (pad v width) color width

def details (bs : ByteArray) (f : Field) (c : Chunk) (x w h : Nat) : Paint := do
  put x 6 (rep w '─') (fg 4)
  let path := String.intercalate "." ((c.description.get 3).items.map fun item => item.str)
  center x 6 w [(" Column: ",fg 4),("\"" ++ (if path.isEmpty then f.name else path) ++ "\"",bold 3),(" ",fg 4)]
  let stats := !c.stats.absent
  let flags := [stats,!(c.description.get 11).absent,!(c.description.get 14).absent,!(c.description.get 13).absent]
  for name in ["Statistics","Dict Page","Bloom Filter","Page Stats"], yes in flags, i in [:4] do
    let p := x+segment w i
    let z := segment w (i+1) - segment w i
    let col := if yes then 2 else 1
    box p 7 z 3 (fg col) false
    put (p+1) 7 name (bold col) (z-2)
    put (p+z/2) 8 (if yes then "✓" else "✗") (bold col)
  let lw := (w*38+50)/100
  let height := h-11
  let mh := min 7 (if stats then (height+1)*7/13 else height)
  pairs x 10 lw mh 4 "Metadata" [("File Offset (B)",toString c.fileOffset),("Compressed Size",bytes c.size),
    ("Uncompressed Size",bytes c.raw),("Compression Ratio",fixed c.raw c.size ++ "x"),("Compression Type", codec c.codec)]
  if stats then
    pairs x (10+mh) lw (min 6 (height-mh)) 5 "Statistics" [("Min",bound f c.stats true),
      ("Max",bound f c.stats false),("Null Count",toString (c.stats.get 3).nat),
      ("Distinct Count", if (c.stats.get 4).absent then "N/A" else toString (c.stats.get 4).nat)]
  pages bs c (x+lw) (w-lw) height

def panel (bs : ByteArray) (t : Table) (w h : Nat) (cur : Cursor) : Paint := do
  let tw := min (treeWidth t true) w
  tree t tw h cur.groupField cur.groupTop
  let x := tw + (if t.fields.size+1 > h-6 then 1 else 0)
  meter x (w-x) cur.group t.groups.size
  if cur.groupField == 0 then summary t x (w-x) h cur.group
  else
    let f := t.fields[cur.groupField-1]?.getD default
    let index := ((t.fields.extract 0 (cur.groupField-1)).filter (·.typ != 8)).size
    let g := t.groups[cur.group]?.getD default
    if let some c := g.cols[index]? then details bs f c x (w-x) h

end Eye.Groups
