import Art.Base
import Art.Vp
namespace Art.Webp
open Art.Base

structure Bits where
  bs : ByteArray
  pos : Nat

abbrev D := StateT Bits (Except String)
def bad {α : Type} : D α := throw "invalid WebP"

def takeBits (n : Nat) : D Nat := do
  let s ← get
  if s.pos+n > s.bs.size*8 then bad
  else
    set {s with pos := s.pos+n}
    return (le32 s.bs (s.pos/8) >>> (s.pos%8)) % (1 <<< n)

-- Canonical codes grouped by length. Row zero is for a constant.
abbrev Huff := Array (Array Nat)
def build (lens : Array Nat) : D Huff := do
  let mut rows : Huff := Array.replicate 16 #[]
  let mut count := 0
  let mut last := 0
  for i in [:lens.size] do
    let n := lens[i]!
    if n != 0 then
      if n > 15 then return ← bad
      rows := rows.modify n (·.push i)
      count := count+1
      last := i
  if count == 1 then return #[#[last]]
  let mut free := 1
  for i in [1:16] do
    if rows[i]!.size > 2*free then return ← bad
    free := 2*free - rows[i]!.size
  if free != 0 then return ← bad
  return rows

def symbol (h : Huff) : D Nat := do
  if h.size == 1 then return h[0]![0]!
  let s ← get
  let mut bits := le32 s.bs (s.pos/8) >>> (s.pos%8)
  let mut k := 0
  for i in [1:h.size] do
    k := 2*k + bits%2
    let row := h[i]!
    if k < row.size then
      if s.pos+i > s.bs.size*8 then return ← bad
      set {s with pos := s.pos+i}
      return row[k]!
    k := k-row.size
    bits := bits >>> 1
  bad

def readTree (n : Nat) : D Huff := do
  if (← takeBits 1) == 1 then
    let two ← takeBits 1
    let a ← takeBits (1 + 7*(← takeBits 1))
    if a >= n then return ← bad
    if two == 0 then return #[#[a]]
    let b ← takeBits 8
    if b >= n || b == a then return ← bad
    return #[#[], #[min a b, max a b]]
  let order := #[17,18,0,1,2,3,4,5,16,6,7,8,9,10,11,12,13,14,15]
  let mut cl := Array.replicate 19 0
  for i in [:4+(← takeBits 4)] do
    cl := cl.set! order[i]! (← takeBits 3)
  let t ← build cl
  let limit ← if (← takeBits 1) == 0 then pure n
    else do pure (2+(← takeBits (2+2*(← takeBits 3))))
  if limit > n then return ← bad
  let mut lens := #[]
  let mut prev := 8
  for _ in [:limit] do
    if lens.size == n then break
    let v ← symbol t
    if v < 16 then
      lens := lens.push v
      if v != 0 then prev := v
    else
      let len := (if v == 18 then 11 else 3) +
        (← takeBits (if v == 16 then 2 else if v == 17 then 3 else 7))
      if lens.size+len > n then return ← bad
      for _ in [:len] do lens := lens.push (if v == 16 then prev else 0)
  build lens

def expand (c : Nat) : D Nat := do
  if c < 4 then return c+1
  let n := c/2-1
  return ((2+c%2) <<< n) + (← takeBits n) + 1

def distance (w d : Nat) : Nat :=
  if d > 120 then d-120 else
  let offsets := #[
    24,7,23,25,40,6,39,41,22,26,38,42,56,5,55,57,21,27,54,58,
    37,43,72,4,71,73,20,28,53,59,70,74,36,44,88,69,75,52,60,3,
    87,89,19,29,86,90,35,45,68,76,85,91,51,61,104,2,103,105,18,30,
    102,106,34,46,84,92,67,77,101,107,50,62,120,1,119,121,83,93,17,31,
    100,108,66,78,118,122,33,47,117,123,49,63,99,109,82,94,0,116,124,65,
    79,16,32,98,110,48,115,125,81,95,64,114,126,97,111,80,113,127,96,112]
  let x := offsets[d-1]!
  max 1 (x/16*w + 8 - x%16)

def tileSize (x n : Nat) := (x+(1 <<< n)-1) >>> n
def key (p : Pixel) := 256*p.r+p.g
def hashIndex (p : Pixel) (n : Nat) :=
  let argb := ((p.a*256+p.r)*256+p.g)*256+p.b
  ((argb * 0x1e35a7bd) % 4294967296) >>> (32-n)

-- Only the main image can use an entropy image to select code groups.
def stream (sub : Option (Nat → Nat → D Image)) (w h : Nat) : D Image := do
  let mut cb := 0
  if (← takeBits 1) == 1 then
    cb ← takeBits 4
    if cb == 0 || cb > 11 then return ← bad
  let size := if cb == 0 then 0 else 1 <<< cb
  let mut mb := 0
  let mut grid : Image := default
  let mut groups := 1
  if let some readSub := sub then
    if (← takeBits 1) == 1 then
      mb := 2+(← takeBits 3)
      grid ← readSub (tileSize w mb) (tileSize h mb)
      for p in grid.pixels do groups := max groups (key p + 1)
  let mut tables := #[]
  for _ in [:groups] do
    tables := tables.push #[← readTree (280+size), ← readTree 256,
      ← readTree 256, ← readTree 256, ← readTree 40]
  let mut cache := Array.replicate size clear
  let mut out : Array Pixel := #[]
  for _ in [:w*h] do
    let i := out.size
    if i == w*h then break
    let g := if groups == 1 then 0 else key (grid.atXY ((i%w) >>> mb) ((i/w) >>> mb))
    let t := tables[g]!
    let c ← symbol t[0]!
    let mut p := clear
    let mut len := 1
    let mut d := 0
    if c < 256 then
      p := ⟨← symbol t[1]!, c, ← symbol t[2]!, ← symbol t[3]!⟩
    else if c < 280 then
      len ← expand (c-256)
      d := distance w (← expand (← symbol t[4]!))
      if i+len > w*h || d > i then return ← bad
    else
      p := cache[c-280]!
    for _ in [:len] do
      if d != 0 then p := out[out.size-d]!
      out := out.push p
      if cb != 0 then cache := cache.set! (hashIndex p cb) p
  return ⟨w,h,out⟩

def zip (f : Nat → Nat → Nat) (p q : Pixel) : Pixel :=
  ⟨f p.r q.r, f p.g q.g, f p.b q.b, f p.a q.a⟩

def add := zip fun x y => (x+y)%256
def avg := zip fun x y => (x+y)/2

def diff (p q : Pixel) :=
  let z := zip (fun x y => x-y+(y-x)) p q
  z.r+z.g+z.b+z.a

def predict (mode : Nat) (l t tl tr : Pixel) : Pixel :=
  match mode with
  | 1 => l
  | 2 => t
  | 3 => tr
  | 4 => tl
  | 5 => avg (avg l tr) t
  | 6 => avg l tl
  | 7 => avg l t
  | 8 => avg tl t
  | 9 => avg t tr
  | 10 => avg (avg l tl) (avg t tr)
  | 11 => if diff t tl < diff l tl then l else t
  | 12 => zip (fun s c => min 255 (s-c)) (zip Nat.add l t) tl
  | 13 => zip (fun m c => min 255 (m+(m-c)/2-(c-m)/2)) (avg l t) tl
  | _ => gray 0

def delta (m c : Nat) :=
  let signed := fun (x : Nat) => if x < 128 then (x : Int) else (x : Int)-256
  ((signed m * signed c / 32) % 256).toNat

def recolor (m p : Pixel) : Pixel :=
  let r := (p.r + delta m.b p.g)%256
  ⟨r,p.g,(p.b + delta m.g p.g + delta m.r r)%256,p.a⟩

inductive Transform where
  | blocks (pred : Bool) (bits : Nat) (grid : Image)
  | green
  | palette (w n : Nat) (colors : Array Pixel)

def undo (im : Image) (t : Transform) : Image := Id.run do
  let w := im.w
  let mut out := #[]
  match t with
  | .green =>
    return {im with pixels := im.pixels.map fun p =>
      ⟨(p.r+p.g)%256,p.g,(p.b+p.g)%256,p.a⟩}
  | .palette orig n pal =>
    let bits := 8 >>> n
    for y in [:im.h] do
      for x in [:orig] do
        let g := (im.atXY (x >>> n) y).g
        let k := (g >>> (bits*(x%(1 <<< n)))) % (1 <<< bits)
        out := out.push (pal[k]?.getD clear)
    return ⟨orig,im.h,out⟩
  | .blocks pred n grid =>
    for y in [:im.h] do
      for x in [:w] do
        let i := out.size
        let p := im.pixels[i]!
        let m := grid.atXY (x >>> n) (y >>> n)
        if pred then
          let q := if y == 0 then (if x == 0 then gray 0 else out[i-1]!)
                   else if x == 0 then out[i-w]!
                   else predict m.g out[i-1]! out[i-w]! out[i-w-1]! out[i-w+1]!
          out := out.push (add p q)
        else out := out.push (recolor m p)
    return ⟨w,im.h,out⟩

def lossless : D Image := do
  if (← takeBits 8) != 47 then return ← bad
  let mut w := 1+(← takeBits 14)
  let h := 1+(← takeBits 14)
  let _ ← takeBits 1
  if (← takeBits 3) != 0 || w*h > 16777216 then return ← bad
  let readSub := stream none
  let mut ts : List Transform := []
  let mut seen : List Nat := []
  for _ in [:5] do
    if (← takeBits 1) == 0 then break
    let kind ← takeBits 2
    if seen.contains kind then return ← bad
    seen := kind :: seen
    if kind < 2 then
      let n := 2+(← takeBits 3)
      let grid ← readSub (tileSize w n) (tileSize h n)
      ts := .blocks (kind == 0) n grid :: ts
    else if kind == 2 then
      ts := .green :: ts
    else
      let count := 1+(← takeBits 8)
      let table ← readSub count 1
      let mut colors := #[]
      let mut prev := clear
      for p in table.pixels do
        prev := add prev p
        colors := colors.push prev
      let n := if count ≤ 2 then 3 else if count ≤ 4 then 2 else if count ≤ 16 then 1 else 0
      ts := .palette w n colors :: ts
      w := tileSize w n
  let im ← stream (some readSub) w h
  return ts.foldl undo im

def decode (bs : ByteArray) : Except String Image := do
  let mut i := 12
  let limit := min bs.size (8+le32 bs 4)
  for _ in [:limit/8] do
    if i+8 > limit then break
    let len := le32 bs (i+4)
    let stop := i+8+len
    if stop > limit then throw "truncated WebP"
    if matchesAt bs i "VP8L" then
      let (im,_) ← lossless ⟨bs.extract (i+8) stop,0⟩
      return im
    if matchesAt bs i "VP8 " then return ← Art.Vp.decode (bs.extract (i+8) stop)
    i := stop + len%2
  throw "no VP8L image in WebP"

end Art.Webp
