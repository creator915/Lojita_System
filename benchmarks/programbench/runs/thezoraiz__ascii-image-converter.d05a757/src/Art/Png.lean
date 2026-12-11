import Art.Base
namespace Art.Png
open Art.Base

def bad (s : String) := "png: invalid format: " ++ s
def unsupported (s : String) := "png: unsupported feature: " ++ s
def short := bad "not enough pixel data"
def extra := bad "too much pixel data"
def corrupt := bad "flate: corrupt input"

-- Bit positions are absolute, least significant bit first.
def bits (b : ByteArray) (p n : Nat) :=
  let i := p / 8
  ((le16 b i + byte b (i+2) * 65536) >>> (p%8)) % (1 <<< n)

structure Tree where
  width : Nat
  tab : Array Nat

-- Reverse canonical codes and fill all possible suffixes.
def tree (lens : Array Nat) : Except String Tree := do
  let m := lens.foldl max 0
  if m > 15 then throw corrupt
  let mut a := Array.replicate (1 <<< m) 0
  let mut c := 0
  for n in [1:m+1] do
    c := 2*c
    for i in [0:lens.size] do
      if lens[i]?.getD 0 == n then
        if c >= 1 <<< n then throw corrupt
        let mut r := 0
        for j in [0:n] do
          r := 2*r + (c >>> j)%2
        for j in [0:1 <<< (m-n)] do
          a := a.set! (r + (j <<< n)) (16*i+n)
        c := c+1
  if m > 1 && c != 1 <<< m then throw corrupt
  return ⟨m,a⟩

def sym (b : ByteArray) (p : Nat) (t : Tree) : Except String (Nat × Nat) := do
  let e := t.tab[bits b p t.width]?.getD 0
  if p + e%16 > 8*b.size then throw short
  if e == 0 then throw corrupt
  return (e/16, p+e%16)

def fixed : Except String (Tree × Tree) := do
  let t ← tree ((List.range 288).toArray.map fun i =>
    if i < 144 then 8 else if i < 256 then 9 else if i < 280 then 7 else 8)
  return (t, ← tree (Array.replicate 32 5))

def tables (b : ByteArray) (p k : Nat) : Except String (Tree × Tree × Nat) := do
  if k == 1 then
    let (l,d) ← fixed
    return (l,d,p)
  let l := bits b p 5 + 257
  let d := bits b (p+5) 5 + 1
  let h := bits b (p+10) 4 + 4
  if l > 286 || d > 30 then throw corrupt
  let order := #[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15]
  let mut cs := Array.replicate 19 0
  for i in [0:h] do
    cs := cs.set! (order[i]?.getD 0) (bits b (p+14+3*i) 3)
  let t ← tree cs
  let mut q := p+14+3*h
  let mut a := #[]
  for _ in [0:l+d] do
    if a.size == l+d then break
    let (s,u) ← sym b q t
    q := u
    if s < 16 then
      a := a.push s
    else
      if s == 16 && a.isEmpty then throw corrupt
      let n := if s == 16 then 2 else if s == 17 then 3 else 7
      let count := bits b q n + (if s == 18 then 11 else 3)
      let v := if s == 16 then a.back?.getD 0 else 0
      q := q+n
      for _ in [0:count] do a := a.push v
  if a.size != l+d || a[256]?.getD 0 == 0 then throw corrupt
  return (← tree (a.extract 0 l), ← tree (a.extract l (l+d)), q)

-- Lengths have four codes per extra-bit count, distances two.
def expand (b : ByteArray) (p i k base : Nat) :=
  let n := i/k-1
  let x := if n == 0 then i else (k+i%k) <<< n
  (base+x+bits b p n, p+n)

def inflate (b : ByteArray) (limit : Nat) (exactSize : Bool := true) : Except String ByteArray := do
  if b.size < 2 then throw "unexpected EOF"
  if byte b 0 % 16 != 8 || byte b 0 >= 128 || be16 b 0 % 31 != 0 then
    throw "zlib: invalid header"
  if byte b 1 &&& 32 != 0 then throw "zlib: invalid dictionary"
  let mut p := 16
  let mut out := ByteArray.empty
  for _ in [0:b.size] do
    let last := bits b p 1
    let k := bits b (p+1) 2
    p := p+3
    if p > b.size*8 then throw short
    if k == 3 then throw corrupt
    if k == 0 then
      let i := (p+7)/8
      let n := le16 b i
      if i+4+n > b.size then throw short
      if n + le16 b (i+2) != 65535 then throw corrupt
      if out.size+n > limit then throw extra
      out := out ++ b.extract (i+4) (i+4+n)
      p := (i+4+n)*8
    else
      let (lt,dt,q) ← tables b p k
      p := q
      for _ in [0:8*b.size] do
        let (s,u) ← sym b p lt
        p := u
        if s == 256 then break
        if out.size >= limit then throw extra
        if s < 256 then
          out := out.push s.toUInt8
        else
          if s > 285 then throw corrupt
          let (len,y) := if s == 285 then (258,p) else expand b p (s-257) 4 3
          let (j,z) ← sym b y dt
          if j >= 30 then throw corrupt
          let (dist,w) := expand b z j 2 1
          p := w
          if dist > out.size then throw corrupt
          if out.size + len > limit then throw extra
          for _ in [0:len] do
            let x := byte out (out.size-dist)
            out := out.push x.toUInt8
    if last == 1 then break
  let i := (p+7)/8
  if i+4 > b.size || (exactSize && out.size < limit) then throw short
  let mut a := 1
  let mut c := 0
  for v in out.data do
    a := (a + v.toNat) % 65521
    c := (c+a) % 65521
  if be32 b i != c*65536+a then throw (bad "zlib: invalid checksum")
  if i+4 < b.size then throw extra
  return out

def crcTable := (List.range 256).toArray.map fun x => Id.run do
  let mut c := x
  for _ in [0:8] do
    c := (c >>> 1) ^^^ (if c%2 == 1 then 0xedb88320 else 0)
  return c

def crc (b : ByteArray) (i j : Nat) := Id.run do
  let mut c := 0xffffffff
  for k in [i:j] do
    c := (c >>> 8) ^^^ (crcTable[(c%256) ^^^ byte b k]?.getD 0)
  return c ^^^ 0xffffffff

def delta (a b : Nat) := (a-b)+(b-a)
def paeth (a b c : Nat) :=
  let x := delta b c
  let y := delta a c
  let z := delta (a+b) (2*c)
  if x <= y && x <= z then a else if y <= z then b else c

def unfilter (raw prev : ByteArray) (i n step : Nat) : Except String ByteArray := do
  let f := byte raw i
  if f > 4 then throw (bad "invalid filter type")
  if f == 0 then return raw.extract (i+1) (i+1+n)
  let mut row := ByteArray.emptyWithCapacity n
  for j in [0:n] do
    let a := if j < step then 0 else byte row (j-step)
    let b := byte prev j
    let c := if j < step then 0 else byte prev (j-step)
    let v := match f with
      | 1 => a
      | 2 => b
      | 3 => (a+b)/2
      | _ => paeth a b c
    row := row.push (v + byte raw (i+1+j)).toUInt8
  return row

def sample (b : ByteArray) (d i : Nat) :=
  if d == 8 then byte b i
  else if d == 16 then be16 b (2*i)
  else (byte b (i*d/8) >>> (8-d-i*d%8)) % (1 <<< d)

def pixel (row pal tr : ByteArray) (c d i : Nat) : Pixel :=
  let x := sample row d i
  let div := if d == 16 then 256 else 1
  match c with
  | 3 => ⟨byte pal (3*x), byte pal (3*x+1), byte pal (3*x+2), (tr[x]?.getD 255).toNat⟩
  | 0 =>
    let g := if d < 8 then x*255/((1 <<< d)-1) else x/div
    ⟨g,g,g,if tr.size == 2 && be16 tr 0 == x then 0 else 255⟩
  | 4 => ⟨x/div,x/div,x/div,sample row d (i+1)/div⟩
  | _ =>
    let y := sample row d (i+1)
    let z := sample row d (i+2)
    let a := if c == 6 then sample row d (i+3)/div
      else if tr.size == 6 && be16 tr 0 == x && be16 tr 2 == y && be16 tr 4 == z then 0 else 255
    ⟨x/div,y/div,z/div,a⟩

-- Pass origin and spacing; filter history restarts for each pass.
def adam7 := [(0,0,8,8),(4,0,8,8),(0,4,4,8),(2,0,4,4),
  (0,2,2,4),(1,0,2,2),(0,1,1,2)]

def raster (w h c d inter : Nat) (z pal tr : ByteArray) : Except String Image := do
  let ch := match c with
    | 2 => 3
    | 4 => 2
    | 6 => 4
    | _ => 1
  let passes := if inter == 1 then adam7 else [(0,0,1,1)]
  let mut size := 0
  for (x,y,u,v) in passes do
    let n := (w-x+u-1)/u
    if n > 0 then size := size + ((h-y+v-1)/v)*(1+(n*d*ch+7)/8)
  let raw ← inflate z size
  let mut pixels := Array.replicate (w*h) clear
  let mut i := 0
  for (x,y,u,v) in passes do
    if x >= w || y >= h then continue
    let n := (w-x+u-1)/u
    let len := (n*d*ch+7)/8
    let mut prev := ByteArray.empty
    for r in [0:(h-y+v-1)/v] do
      let row ← unfilter raw prev i len ((d*ch+7)/8)
      i := i+len+1
      for k in [0:n] do
        pixels := pixels.set! ((y+r*v)*w+x+k*u) (pixel row pal tr c d (k*ch))
      prev := row
  return ⟨w,h,pixels⟩

def checksum := bad "invalid checksum"
def orderError := bad "chunk out of order"

def decode (bs : ByteArray) : Except String Image := do
  if bs.size < 8 then throw "unexpected EOF"
  if be32 bs 0 != 0x89504e47 || be32 bs 4 != 0x0d0a1a0a then throw (bad "not a PNG file")
  if bs.size < 16 then throw "unexpected EOF"
  if !matchesAt bs 12 "IHDR" then
    let size := be32 bs 8
    if size > 0x7fffffff then throw (bad "bad chunk length")
    if matchesAt bs 12 "IDAT" || matchesAt bs 12 "IEND" then throw orderError
    if size+20 > bs.size then throw "unexpected EOF"
    if crc bs 12 (16+size) != be32 bs (16+size) then throw checksum
    throw "unexpected EOF"
  if be32 bs 8 != 13 then throw (bad "bad IHDR length")
  if bs.size < 33 then throw "unexpected EOF"
  let w := be32 bs 16
  let h := be32 bs 20
  let d := byte bs 24
  let c := byte bs 25
  let inter := byte bs 28
  if be16 bs 26 != 0 then throw (unsupported "compression or filter method")
  if inter > 1 then throw (bad "invalid interlace method")
  if w == 0 || h == 0 || w >= 0x80000000 || h >= 0x80000000 then
    throw (bad "non-positive dimension")
  if w*h > 67108864 then throw (unsupported "dimension overflow")
  let valid := match c with
    | 0 => [1,2,4,8,16].contains d
    | 3 => [1,2,4,8].contains d
    | 2 | 4 | 6 => d == 8 || d == 16
    | _ => false
  if !valid then
    throw (unsupported ("bit depth " ++ toString d ++ ", color type " ++ toString c))
  if crc bs 12 29 != be32 bs 29 then throw checksum
  let mut pal := ByteArray.empty
  let mut tr := ByteArray.empty
  let mut data := ByteArray.empty
  let mut transparency := false
  let mut started := false
  let mut i := 33
  for _ in [0:bs.size/12+1] do
    if i+8 > bs.size then throw "unexpected EOF"
    let n := be32 bs i
    let tag := i+4
    let a := i+8
    let b := a+n
    if n > 0x7fffffff then throw (bad "bad chunk length")
    if b+4 > bs.size then throw "unexpected EOF"
    if crc bs tag b != be32 bs b then throw checksum
    if matchesAt bs tag "IDAT" then
      if c == 3 && pal.size == 0 then throw orderError
      started := true
      data := data ++ bs.extract a b
    else if matchesAt bs tag "IEND" then
      if !started then throw orderError
      if n != 0 then throw (bad "bad IEND length")
      return ← raster w h c d inter data pal tr
    else if matchesAt bs tag "PLTE" then
      if pal.size != 0 || transparency || started then throw orderError
      if n%3 != 0 || n == 0 || n > 768 || n/3 > 1 <<< d then throw (bad "bad PLTE length")
      if c == 0 || c == 4 then throw (bad "PLTE, color type mismatch")
      pal := bs.extract a b
    else if matchesAt bs tag "tRNS" then
      if transparency || started || (c == 3 && pal.size == 0) then throw orderError
      if c == 4 || c == 6 then throw (bad "tRNS, color type mismatch")
      if (c == 0 && n != 2) || (c == 2 && n != 6) || (c == 3 && n > 256) then
        throw (bad "bad tRNS length")
      tr := bs.extract a b
      transparency := true
    else if matchesAt bs tag "IHDR" then throw orderError
    i := b+4
  throw "unexpected EOF"

end Art.Png
