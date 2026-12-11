import Art.Base
namespace Art.Jpeg
open Art.Base

def bad := "invalid JPEG format: bad Huffman code"
def short := "unexpected EOF"

-- Entropy bytes are stuffed, marker bytes are not.
structure Bits where
  bs : ByteArray
  pos : Nat
  val : Nat := 0
  left : Nat := 0
  run : Nat := 0

abbrev Read := StateT Bits (Except String)

def bits (n : Nat) : Read Nat := do
  let s ← get
  let mut p := s.pos
  let mut v := s.val
  let mut k := s.left
  for _ in [:(n+7)/8] do
    if k >= n then break
    let x := byte s.bs p
    p := p+1
    if x == 255 then
      if p >= s.bs.size then throw short
      if byte s.bs p != 0 then throw "invalid JPEG format: missing 0xff00 sequence"
      p := p+1
    if p > s.bs.size then throw short
    v := v*256+x
    k := k+8
  k := k-n
  set {s with pos := p, val := v % (1 <<< k), left := k}
  return v >>> k

-- First code, exclusive limit and symbol offset at each length.
abbrev Huff := Array (Nat × Nat × Nat)

def symbol (t : Huff) : Read Nat := do
  let mut v := 0
  for (lo,hi,p) in t do
    v := 2*v + (← bits 1)
    if v < hi then return byte (← get).bs (p+v-lo)
  throw bad

def diff (n : Nat) : Read Int := do
  if n == 0 then return 0
  if n > 15 then throw bad
  let v ← bits n
  let z := 1 <<< n
  return if v*2 < z then (v : Int)+1-z else v

abbrev Block := Array Int

-- Sequential and successive-approximation scans share a zigzag cursor.
def unpack (dc ac : Huff) (pred : Int) (lo hi : Nat) (refine : Bool)
    (step : Int) (old : Block) : Read Block := do
  let mut b := if old.isEmpty then Array.replicate 64 (0 : Int) else old
  if lo == 0 then
    if refine then
      if (← bits 1) == 1 then b := b.set! 0 (b[0]! + step)
    else
      let d ← diff (← symbol dc)
      b := b.set! 0 ((d+pred)*step)
  let mut run := (← get).run
  let mut skip := 0
  let mut val := (0 : Int)
  for i in [max 1 lo:hi+1] do
    if run == 0 && skip == 0 then
      let c ← symbol ac
      let r := c/16
      let n := c%16
      if n == 0 && r < 15 then
        run := (1 <<< r) + (← bits r)
      else
        if refine && n > 1 then throw bad
        skip := r+1
        val := (← diff n)*step
    let x := b[i]!
    if refine && x != 0 then
      if (← bits 1) == 1 then b := b.set! i (if x < 0 then x-step else x+step)
    else if skip > 0 then
      skip := skip-1
      if skip == 0 then b := b.set! i val
    else if !refine then break
  if skip != 0 then throw bad
  modify fun s => {s with run := run-1}
  return b

structure Comp where
  id : Nat
  h : Nat
  v : Nat
  q : Nat
  stride : Nat
  start : Nat
  deriving Inhabited

def ceilDiv (x y : Nat) := (x+y-1)/y

def scan (bs : ByteArray) (i p w h ri : Nat) (cs : Array Comp) (ts : Array Huff)
    (data : Array Block) : Except String (Nat × Array Block) := do
  let n := byte bs i
  if n == 0 || n > cs.size || p != i+4+2*n then throw bad
  let lo := byte bs (p-3)
  let hi := byte bs (p-2)
  let a := byte bs (p-1)
  if hi > 63 || lo > hi then throw bad
  let step : Int := Int.ofNat (1 <<< (a%16))
  let mut sel := #[]
  for j in [:n] do
    let id := byte bs (i+1+2*j)
    let some c := cs.find? (fun c => c.id == id) | throw bad
    let t := byte bs (i+2+2*j)
    if t/16 > 3 || t%16 > 3 then throw bad
    sel := sel.push (c,ts[t/16]!,ts[4+t%16]!)
  let single := n == 1
  let c := sel[0]!.1
  let nx := ceilDiv (w*(if single then c.h else 1)) (8*cs[0]!.h)
  let ny := ceilDiv (h*(if single then c.v else 1)) (8*cs[0]!.v)
  let mut out := data
  let mut s : Bits := ⟨bs,p,0,0,0⟩
  let mut pred := Array.replicate n (0 : Int)
  for m in [:nx*ny] do
    if ri != 0 && m > 0 && m%ri == 0 then
      let mut q := s.pos
      for _ in [:bs.size] do
        if byte bs (q+1) != 255 then break
        q := q+1
      if be16 bs q != 0xffd0 + (m/ri-1)%8 then throw bad
      s := ⟨bs,q+2,0,0,0⟩
      pred := Array.replicate n 0
    for j in [:n] do
      let (ch,dc,ac) := sel[j]!
      let dx := if single then 1 else ch.h
      let dy := if single then 1 else ch.v
      for y in [:dy] do
        for x in [:dx] do
          let k := ch.start + (m/nx*dy+y)*ch.stride + m%nx*dx+x
          let old := out[k]!
          out := out.set! k #[]
          let (b,r) ← unpack dc ac pred[j]! lo hi (a >= 16) step old s
          s := r
          if lo == 0 then pred := pred.set! j (b[0]! / step)
          out := out.set! k b
  return (s.pos,out)

def zig : Array Nat := #[
  0,1,8,16,9,2,3,10,17,24,32,25,18,11,4,5,
  12,19,26,33,40,48,41,34,27,20,13,6,7,14,21,28,
  35,42,49,56,57,50,43,36,29,22,15,23,30,37,44,51,
  58,59,52,45,38,31,39,46,53,60,61,54,47,55,62,63]

def clip (v : Int) := min 255 v.toNat

-- Fixed-point inverse transform, with transposition between the passes.
def pass (b : Block) (vertical : Bool) : Block := Id.run do
  let scale : Int := if vertical then 256 else 2048
  let div : Int := if vertical then 16384 else 256
  let rot (x : Int) := if vertical then (x+4)/8 else x
  let mut out := Array.replicate 64 (0 : Int)
  for i in [:8] do
    let a := fun j => b[i*8+j]!
    let z := a 0 * scale + div/2
    let t := a 4 * scale
    let u := rot (2676*a 2 + 1108*a 6)
    let v := rot (1108*a 2 - 2676*a 6)
    let p := rot (2841*a 1 + 565*a 7)
    let q := rot (565*a 1 - 2841*a 7)
    let r := rot (1609*a 5 + 2408*a 3)
    let s := rot (2408*a 5 - 1609*a 3)
    let ev := #[z+t+u, z-t+v, z-t-v, z+t-u]
    let od := #[p+r, (181*(p-r+q-s)+128)/256, (181*(p-r-q+s)+128)/256, q+s]
    for j in [:4] do
      out := out.set! (8*j+i) ((ev[j]!+od[j]!)/div)
      out := out.set! (8*(7-j)+i) ((ev[j]!-od[j]!)/div)
  return out

def idct (b q : Block) : Block := Id.run do
  if b.isEmpty then return Array.replicate 64 128
  let mut tmp := Array.replicate 64 (0 : Int)
  let mut constant := true
  for i in [:64] do
    if b[i]! != 0 then
      if i != 0 then constant := false
      tmp := tmp.set! zig[i]! (b[i]!*q[i]!)
  if constant then return Array.replicate 64 (128+(tmp[0]!+4)/8)
  return (pass (pass tmp false) true).map (· + 128)

def ycc (y cb cr : Nat) : Pixel :=
  let l : Int := 65793*(y : Int)
  let u := (cb : Int)-128
  let v := (cr : Int)-128
  rgb (clip ((l+91881*v)/65536)) (clip ((l-22554*u-46802*v)/65536))
    (clip ((l+116130*u)/65536))

def render (w h : Nat) (cs : Array Comp) (qt data : Array Block)
    (jfif : Bool) (adobe : Nat) : Except String Image := do
  let mut blocks := data
  for j in [:cs.size] do
    let c := cs[j]!
    let q := qt[c.q]!
    if q.isEmpty then throw bad
    let stop := if j+1 == cs.size then blocks.size else cs[j+1]!.start
    for i in [c.start:stop] do
      blocks := blocks.set! i (idct blocks[i]! q)
  let direct := !jfif && (adobe == 0 || (cs.map (·.id)) == #[82,71,66])
  let mut px := Array.emptyWithCapacity (w*h)
  for y in [:h] do
    for x in [:w] do
      let sample := fun (c : Comp) =>
        let u := x*c.h/cs[0]!.h
        let v := y*c.v/cs[0]!.v
        clip blocks[c.start + v/8*c.stride + u/8]![(v%8)*8+u%8]!
      let l := sample cs[0]!
      if cs.size == 1 then
        px := px.push (gray l)
      else
        let u := sample cs[1]!
        let v := sample cs[2]!
        let p := if direct then rgb l u v else ycc l u v
        if cs.size == 4 then
          let k := sample cs[3]!
          let ink := fun t => (if direct then t else 255-t)*k*257/(255*256)
          px := px.push (rgb (ink p.r) (ink p.g) (ink p.b))
        else px := px.push p
  return ⟨w,h,px⟩

def decode (bs : ByteArray) : Except String Image := do
  if be16 bs 0 != 0xffd8 then throw bad
  let mut p := 2
  let mut cs : Array Comp := #[]
  let mut qt : Array Block := Array.replicate 4 #[]
  let mut ts : Array Huff := Array.replicate 8 #[]
  let mut blocks : Array Block := #[]
  let mut w := 0
  let mut h := 0
  let mut ri := 0
  let mut adobe := 255
  let mut jfif := false
  for _ in [:bs.size] do
    if p+2 > bs.size then throw short
    if byte bs p != 255 then
      p := p+1
      continue
    let m := byte bs (p+1)
    if m == 255 then
      p := p+1
      continue
    if m == 0xd9 then
      if cs.isEmpty || cs.any (fun c => blocks[c.start]!.isEmpty) then throw "invalid JPEG format: missing SOS marker"
      return ← render w h cs qt blocks jfif adobe
    let i := p+4
    if i > bs.size then throw short
    let nbytes := be16 bs (p+2)
    if nbytes < 2 then throw "invalid JPEG format: short segment length"
    p := p+2+nbytes
    if m == 0xda && cs.isEmpty then throw "invalid JPEG format: missing SOF marker"
    if (m == 0xc0 || m == 0xc1 || m == 0xc2) && ![11,17,20].contains nbytes then
      throw "unsupported JPEG feature: number of components"
    if m == 0xdb && nbytes > 2 && i < bs.size && byte bs i / 16 > 1 then
      throw "invalid JPEG format: bad Pq value"
    if m == 0xc4 && nbytes > 2 && nbytes < 19 then throw "invalid JPEG format: DHT has wrong length"
    if p > bs.size then throw short
    match m with
    | 0xc0 | 0xc1 | 0xc2 =>
      if !cs.isEmpty || byte bs i != 8 then throw bad
      h := be16 bs (i+1)
      w := be16 bs (i+3)
      let n := byte bs (i+5)
      if w*h == 0 || w*h > 40000000 || p != i+6+3*n then throw bad
      if n != 1 && n != 3 && n != 4 then throw bad
      let mut count := 0
      for j in [:n] do
        let o := i+6+3*j
        let id := byte bs o
        let t := if n == 1 then 17 else byte bs (o+1)
        let dx := t/16
        let dy := t%16
        let q := byte bs (o+2)
        if dx == 0 || dy == 0 || dx > 4 || dy > 4 || q > 3 then throw bad
        if cs.any (fun c => c.id == id) then throw bad
        let mx := if j == 0 then dx else cs[0]!.h
        let my := if j == 0 then dy else cs[0]!.v
        if mx%dx != 0 || my%dy != 0 then throw bad
        let stride := ceilDiv w (8*mx)*dx
        cs := cs.push ⟨id,dx,dy,q,stride,count⟩
        count := count+stride*ceilDiv h (8*my)*dy
      blocks := Array.replicate count #[]
    | 0xdb =>
      let mut o := i
      for _ in [:(p-i)] do
        if o == p then break
        let t := byte bs o
        let size := 1+t/16
        o := o+1
        if t%16 > 3 || size > 2 || o+64*size > p then throw bad
        let mut q := #[]
        for _ in [:64] do
          q := q.push (Int.ofNat (if size == 1 then byte bs o else be16 bs o))
          o := o+size
        qt := qt.set! (t%16) q
    | 0xc4 =>
      let mut o := i
      for _ in [:(p-i)] do
        if o == p then break
        let t := byte bs o
        if t/16 > 1 || t%16 > 3 || o+17 > p then throw bad
        let mut tbl : Huff := #[]
        let mut first := 0
        let mut k := o+17
        for j in [:16] do
          let len := byte bs (o+1+j)
          if first+len > 2 <<< j then throw bad
          tbl := tbl.push (first,first+len,k)
          first := (first+len)*2
          k := k+len
        if k > p || k > o+273 then throw bad
        ts := ts.set! (t/16*4+t%16) tbl
        o := k
    | 0xdd =>
      if p != i+2 then throw bad
      ri := be16 bs i
    | 0xda =>
      let (pos,arr) ← scan bs i p w h ri cs ts blocks
      p := pos
      blocks := arr
    | 0xe0 =>
      if matchesAt bs i "JFIF" then jfif := true
    | 0xee =>
      if p >= i+12 && matchesAt bs i "Adobe" then adobe := byte bs (i+11)
    | _ =>
      if m != 0xfe && (m < 0xe0 || m > 0xef) then
        throw (if m < 0xc0 then "invalid JPEG format: unknown marker" else "unsupported JPEG feature: unknown marker")
  throw short

end Art.Jpeg
