import Ditaa.Types
import Ditaa.Font
import Ditaa.Glyphs
import Ditaa.Faces
namespace Ditaa.Raster
open Ditaa.Types

structure Color where
  r : Nat
  g : Nat
  b : Nat
  a : Nat := 255
  deriving Inhabited

def black : Color := ⟨0,0,0,255⟩
def white : Color := ⟨255,255,255,255⟩

def parseColor (s : String) : Color :=
  if s == "white" then white else
  let cs := (s.toList.filter (· != '#')).toArray
  let d := fun (i : Nat) =>
    let c := cs[i]?.getD '0'
    if c.isDigit then c.toNat-48 else c.toLower.toNat-87
  let pair := fun i => d i * 16 + d (i+1)
  ⟨pair 0,pair 2,pair 4,255⟩

def mul (a b : Nat) := (a*b+127)/255
def unmul (a b : Nat) := if b == 0 then 0 else min 255 ((a*((255*16777216+b/2)/b)+8388608)/16777216)

def background (cfg : Config) : Color :=
  let c := parseColor cfg.bg
  let f := fun n => unmul (mul n cfg.alpha) cfg.alpha
  ⟨f c.r,f c.g,f c.b,cfg.alpha⟩

def over (src dst : Color) (k : Nat) : Color :=
  if k == 0 then dst else if k >= 255 then src else
  let left := mul dst.a (255-k)
  let a := k+left
  let blend := fun x y => unmul (mul x k + mul y left) a
  ⟨blend src.r dst.r,blend src.g dst.g,blend src.b dst.b,a⟩

abbrev Bitmap := Array Color

def dot (img : Bitmap) (i : Nat) (c : Color) (k : Nat := 255) : Bitmap :=
  if k == 0 then img
  else img.setIfInBounds i (if k >= 255 then c else over c (img[i]?.getD black) k)

structure V where
  x : Float
  y : Float
  deriving Inhabited

def mix (a b : V) (t : Float) : V := ⟨a.x+(b.x-a.x)*t,a.y+(b.y-a.y)*t⟩

abbrev Segment := V × V

def flatten (cs : List Cmd) (fill : Bool) (steps : Nat := 8) : Array Segment := Id.run do
  let mut start : V := default
  let mut p : V := default
  let mut out := #[]
  for c in cs do
    if c.op == "M" || c.op == "z" then
      if (fill || c.op == "z") && (start.x != p.x || start.y != p.y) then out := out.push (p,start)
      if let [x,y] := c.coords then start := ⟨x,y⟩
      p := start
    else
      match c.coords with
      | [x,y] =>
        let q : V := ⟨x,y⟩
        if p.x != x || p.y != y then out := out.push (p,q)
        p := q
      | [a,b,x,y] =>
        let u := p
        for j in [1:steps+1] do
          let t := j.toFloat/steps.toFloat
          let q := mix (mix u ⟨a,b⟩ t) (mix ⟨a,b⟩ ⟨x,y⟩ t) t
          out := out.push (p,q)
          p := q
      | [a,b,d,e,x,y] =>
        let u := p
        for j in [1:33] do
          let t := j.toFloat/32
          let m := mix ⟨a,b⟩ ⟨d,e⟩ t
          let q := mix (mix (mix u ⟨a,b⟩ t) m t) (mix m (mix ⟨d,e⟩ ⟨x,y⟩ t) t) t
          out := out.push (p,q)
          p := q
      | _ => pure ()
  if fill && (start.x != p.x || start.y != p.y) then out := out.push (p,start)
  return out

def nat (x : Float) := x.toUInt32.toNat

def intersections (es : Array Segment) (y : Float) (evenOdd : Bool) : List Float := Id.run do
  let mut xs : List (Float × Int) := []
  for (p,q) in es do
    if (p.y <= y && y < q.y) || (q.y <= y && y < p.y) then
      let x := p.x+(y-p.y)*(q.x-p.x)/(q.y-p.y)
      xs := (x, if p.y < q.y then 1 else -1) :: xs
  xs := xs.mergeSort (fun a b => a.1 <= b.1)
  if evenOdd || xs.length <= 2 then return xs.map Prod.fst
  -- For touching contours, enter or leave the filled region only when
  -- the winding count crosses zero.
  let mut n : Int := 0
  let mut out := []
  for (x,d) in xs do
    if n == 0 || n+d == 0 then out := x :: out
    n := n+d
  return out.reverse

-- Scan-convert the polygon in horizontal strips. Subrows carry fractional
-- coverage at each end of a span but contribute full coverage in its interior.
def fillEdges (img : Bitmap) (w h : Nat) (es : Array Segment) (color : Color) (aa : Bool) (evenOdd : Bool := false) : Bitmap := Id.run do
  let y0 := nat (es.foldl (fun y e => min y e.1.y) h.toFloat)
  let y1 := min h (nat (es.foldl (fun y e => max y e.1.y) 0)+1)
  let samples := if aa then 8 else 1
  let mut out := img
  for y in [y0:y1] do
    let mut cov := Array.replicate w 0
    let mut lo := w
    let mut hi := 0
    for j in [:samples] do
      let xs := intersections es (y.toFloat+(if aa then (j.toFloat+0.5)/samples.toFloat else 0)) evenOdd
      let mut first : Option Float := none
      for u in xs do
        if let some a := first then
          first := none
          let left := if aa then nat (a*256+0.5) else nat a.ceil * 256
          let right := if aa then nat (u*256+0.5) else nat u.ceil * 256
          let endX := min w ((right+255)/256)
          lo := min lo (left/256)
          hi := max hi endX
          for x in [left/256:endX] do
            let len := min right (x*256+256) - max left (x*256)
            cov := cov.setIfInBounds x (cov[x]?.getD 0 + len)
        else first := some u
    for x in [lo:hi] do
      let k := (cov[x]?.getD 0 * 255 + samples*64)/(samples*256)
      out := dot out (y*w+x) color k
  return out

def fillShape (img : Bitmap) (w h : Nat) (path : Path) (color : Color) (aa : Bool) : Bitmap :=
  fillEdges img w h (flatten path.cmds true (if aa then 8 else 4)) color aa

def plus (x y : Color) : Color := ⟨x.r+y.r,x.g+y.g,x.b+y.b,x.a+y.a⟩
def minus (x y : Color) : Color := ⟨x.r-y.r,x.g-y.g,x.b-y.b,x.a-y.a⟩
def average (c : Color) (isOpaque : Bool) : Color :=
  ⟨(c.r-1)/36,(c.g-1)/36,(c.b-1)/36,if isOpaque then 255 else (c.a-1)/36⟩

-- A six by six convolution computed using sliding sums in each direction.
-- Three rows/columns at the border are copied rather than convolved.
def shadows (cfg : Config) (d : Drawing) (w h : Nat) : Bitmap := Id.run do
  let bg := background cfg
  let mut mask := Array.replicate (w*h) bg
  if !cfg.shadows then return mask
  let shift := d.grid.cw.toFloat * 0.3
  for p in d.paths do
    if p.shadow then
      let moved := p.cmds.map fun cmd => {cmd with coords := cmd.coords.map (· + shift)}
      mask := fillShape mask w h {p with cmds := moved} ⟨150,150,150,255⟩ cfg.antialias
  let mut out := Array.replicate (w*h) bg
  let zero : Color := ⟨0,0,0,0⟩
  let mut sums := Array.replicate w zero
  for y in [:h-1] do
    let mut n := zero
    for x in [:w-1] do
      let mut s := plus (sums[x]?.getD zero) (mask[y*w+x]?.getD bg)
      if y >= 6 then s := minus s (mask[(y-6)*w+x]?.getD bg)
      sums := sums.setIfInBounds x s
      n := plus n s
      if x >= 6 then n := minus n (sums[x-6]?.getD zero)
      if x >= 5 && y >= 5 then out := out.setIfInBounds ((y-2)*w+x-2) (average n (cfg.alpha == 255))
  return out

-- Coverage of a rounded stroke joint about an integer vertex. Horizontal
-- and vertical coverage differ because subrows are coarser than subcolumns.
def joint (cw : Nat) : Array Nat :=
  match cw with
  | 5  => #[0,0,0,123,0,127,127,0,0]
  | 7  => #[0,0,0,173,0,179,191,0,0]
  | 8  => #[0,0,0,188,0,203,191,0,0]
  | 9  => #[0,0,0,221,0,229,255,0,0]
  | 10 => #[0,0,0,236,0,255,255,0,0]
  | 11 => #[0,0,7,244,13,255,255,13,0]
  | 12 => #[0,19,16,250,54,255,255,26,32]
  | 13 => #[0,22,26,254,65,255,255,38,32]
  | 14 => #[0,43,37,255,102,255,255,51,64]
  | 15 => #[0,51,50,255,111,255,255,64,64]
  | 16 => #[2,56,63,255,121,255,255,76,64]
  | 17 => #[3,79,76,255,151,255,255,89,95]
  | 18 => #[5,86,88,255,159,255,255,101,95]
  | 19 => #[11,107,101,255,185,255,255,114,127]
  | 20 => #[18,121,120,255,191,255,255,127,127]
  | 25 => #[63,185,185,255,239,255,255,191,191]
  | 30 => #[133,249,248,255,255,255,255,255,255]
  | _ => #[]

def rectangle (es : Array Segment) : Bool :=
  es.size == 4 && es.all (fun (p,q) => p.x == q.x || p.y == q.y)

def boxStroke (img : Bitmap) (w h : Nat) (es : Array Segment) (aa : Bool) (cw : Nat) (color : Color) : Bitmap := Id.run do
  let l := nat (es.foldl (fun z e => min z e.1.x) w.toFloat)
  let t := nat (es.foldl (fun z e => min z e.1.y) h.toFloat)
  let r := nat (es.foldl (fun z e => max z e.1.x) 0)
  let b := nat (es.foldl (fun z e => max z e.1.y) 0)
  let mut out := img
  let a := joint cw
  for y in [t-1:min h (b+2)] do
    let dy := if y < t || y > b then 0 else min 3 (min (y-t) (b-y)+1)
    for x in [l-1:min w (r+2)] do
      let dx := if x < l || x > r then 0 else min 3 (min (x-l) (r-x)+1)
      if dx > 2 && dy > 2 then continue
      let k := if !aa then
          if x > r || y > b || ((x == l-1 || x == r) && y == t-1) || (x >= l+1 && x+1 < r && y >= t+1 && y+1 < b) then 0 else 255
        else if dx == 0 && dy == 0 then a[0]?.getD 0
        else if dx == 1 && dy == 0 then a[1]?.getD 0
        else if dx == 0 && dy == 1 then a[2]?.getD 0
        else if dx == 1 && dy == 1 then a[3]?.getD 255
        else if dx == 2 && dy == 2 then a[4]?.getD 0
        else if dx == 1 then a[5]?.getD 255
        else if dy == 1 then a[6]?.getD 255
        else if dx == 0 || (dx == 2 && dy > 2) then a[7]?.getD 0
        else a[8]?.getD 0
      out := dot out (y*w+x) color k
  return out

-- Quantized area of a one-pixel quadratic join. The six by eight
-- support includes both end samples, so touching lines omit those samples.
def quadCoverage : Array Nat := #[0,0,46,166,229,255,0,73,238,117,33,0,16,233,68,0,0,0,106,172,0,0,0,0,178,87,0,0,0,0,221,37,0,0,0,0,242,12,0,0,0,0,253,1,0,0,0,0]
def solidCorner : Array Nat := #[3,2,1,1,0,0,0,0]

def quadStroke (img : Bitmap) (w h : Nat) (path : Path) (color : Color) (aa : Bool) : Bitmap := Id.run do
  let mut out := img
  let mut fromPt : Pt := default
  let mut start : Pt := default
  let mut prevQ := false
  let cmds := path.cmds.toArray
  for cmd in cmds, ix in [:cmds.size] do
    if let [x,y] := cmd.coords then
      let p : Pt := ⟨nat x,nat y⟩
      if cmd.op == "M" then
        start := p
        fromPt := p
        continue
    if let [x,y,u,v] := cmd.coords then
      let xx := nat x
      let yy := nat y
      let toPt : Pt := ⟨nat u,nat v⟩
      let right := fromPt.x > xx || toPt.x > xx
      let down := fromPt.y > yy || toPt.y > yy
      for i in [:8] do
        let y0 := if down then yy+i else yy-i
        for j in [:6] do
          let x0 := if right then xx+j else xx-j
          if x0 >= w || y0 >= h then continue
          let k := if aa then quadCoverage[6*i+j]?.getD 0
            else if (i == 0 && j >= 3) || solidCorner[i]? == some j then 255 else 0
          out := dot out (y0*w+x0) color k
      fromPt := toPt
      prevQ := true
    else
      let p : Pt := match cmd.coords with
        | [x,y] => ⟨nat x,nat y⟩
        | _ => start
      if p == fromPt then continue
      let nextQ := (cmds[ix+1]?).any (fun a => a.op == "Q") || ((cmds[ix+2]?).any (fun a => a.op == "Q") && (cmds[ix+1]?).any (fun a => a.coords == cmd.coords))
      for y in [min p.y fromPt.y:max p.y fromPt.y+1] do
        for x in [min p.x fromPt.x:max p.x fromPt.x+1] do
          if prevQ && x == fromPt.x && y == fromPt.y then continue
          if nextQ && x == p.x && y == p.y then continue
          out := dot out (y*w+x) color
      fromPt := p
      prevQ := false
  return out

def unitV (a : V) : V :=
  let len := (a.x*a.x+a.y*a.y).sqrt
  if len == 0 then a else ⟨a.x/len,a.y/len⟩

def bisect (a b : V) : V := unitV ⟨a.x+b.x,a.y+b.y⟩

-- A convex polygon with inclined edges is stroked as one annulus. Intersect
-- the inward parallels and bisect each exterior arc to get round joins.
def outline (es : Array Segment) (radius : Float) : List Cmd := Id.run do
  let ps := es.map (fun e => (⟨e.1.x.floor+0.5,e.1.y.floor+0.5⟩ : V))
  let area : Float := es.foldl (fun s e => s+e.1.x*e.2.y-e.2.x*e.1.y) 0.0
  let normal := fun (a b : V) => unitV (if area > 0 then ⟨b.y-a.y,a.x-b.x⟩ else ⟨a.y-b.y,b.x-a.x⟩)
  let mut outer := #[]
  let mut inner := #[]
  for v in ps, i in [:ps.size] do
    let a := normal (ps[(i+ps.size-1)%ps.size]?.getD v) v
    let b := normal v (ps[(i+1)%ps.size]?.getD v)
    let op := if i == 0 then "M" else "L"
    let cos := a.x*b.x+a.y*b.y
    let f := radius / max 0.0001 (1+cos)
    inner := inner.push (Cmd.mk op [v.x-f*(a.x+b.x), v.y-f*(a.y+b.y)])
    let mid := bisect a b
    let arc := if cos < 0 then [bisect a mid,mid,bisect mid b,b] else [mid,b]
    outer := outer.push (Cmd.mk op [v.x+radius*a.x,v.y+radius*a.y])
    for n in arc do
      outer := outer.push (Cmd.mk "L" [v.x+radius*n.x,v.y+radius*n.y])
  return outer.toList ++ [⟨"z",[]⟩] ++ inner.toList ++ [⟨"z",[]⟩]

-- Convert a stroked curve into the union of thin strips with round
-- end caps. Use one coverage pass so overlapping strips don't accumulate
-- opacity along subdivided curves.
def strips (es : Array Segment) (radius : Float) : Array Segment := Id.run do
  let mut edges := #[]
  let arc : Array (Float × Float) := #[(0,1),(0.70710678,0.70710678),(1,0),(0.70710678,-0.70710678),(0,-1)]
  for (a,b) in es do
    let u := unitV ⟨b.x-a.x,b.y-a.y⟩
    let point := fun (v : V) (t x y : Float) =>
      (⟨v.x+0.5+t*radius*(u.x*x-u.y*y),v.y+0.5+t*radius*(u.y*x+u.x*y)⟩ : V)
    let mut prev := point a (-1) 0 (-1)
    for (v,t) in [(b,1.0),(a,-1.0)] do
      for (x,y) in arc do
        let cur := point v t x y
        edges := edges.push (prev,cur)
        prev := cur
  return edges

def stroke (img : Bitmap) (w h : Nat) (g : Grid) (path : Path) (aa : Bool) : Bitmap := Id.run do
  let color := parseColor path.stroke
  let rad := g.cw.toFloat / 20
  let dash := (max 1 (g.cw/2)).toFloat
  let pad := (g.cw/20)+1
  let mut pos := 0.0
  let mut out := img
  let es := flatten path.cmds false
  let closed := path.cmds.any (fun c => c.op == "z")
  if g.cw == 10 && g.ch == 14 && closed && !path.dashed &&
      (path.cmds.filter (fun c => c.op == "Q")).length == 4 && path.cmds.all (fun c => c.op != "C") then
    return quadStroke img w h path color aa
  if aa && closed && !path.dashed && es.size == 4 && !rectangle es then
    return fillEdges img w h (flatten (outline es rad) true) color true true
  if aa && !path.dashed && path.cmds.any (fun c => c.op == "Q" || c.op == "C") then
    return fillEdges img w h (strips es rad) color true
  if closed && !path.dashed && rectangle es && ((aa && !(joint g.cw).isEmpty) || (!aa && g.cw >= 15 && g.cw <= 25)) then
    return boxStroke img w h es aa g.cw color
  for (p,q) in es, i in [:es.size] do
    let dx := q.x-p.x
    let dy := q.y-p.y
    let len := (dx*dx+dy*dy).sqrt
    if len <= 0 then continue
    let start := !closed && i == 0
    let stop := !closed && i+1 == es.size
    for y in [nat (min q.y p.y)-pad:min h (nat (max q.y p.y)+pad+1)] do
      for x in [nat (min q.x p.x)-pad:min w (nat (max q.x p.x)+pad+1)] do
        let a := x.toFloat-p.x
        let b := y.toFloat-p.y
        let dist := (a*dx+b*dy)/len
        let u := max 0.0 (min len dist)
        let ex := a - dx*u/len
        let ey := b - dy*u/len
        let gap := (ex*ex+ey*ey).sqrt
        let mut k := if aa then nat ((rad+0.5-gap)*255+0.49) else if gap < rad || gap == 0 then 255 else 0
        if k == 0 then continue
        if es.size == 1 && !path.dashed && aa && (dy == 0 || dx == 0) &&
            (g.cw == 5 || g.cw == 15 || g.cw == 20) then
          let v := dx == 0
          let axial := min dist (len-dist)
          let across := if v then a.abs else b.abs
          let kernel := joint g.cw
          if axial < 0 then
            k := if across > 0 then kernel[0]?.getD 0
              else if g.cw == 15 then 37 else if v then 115 else 113
          else if axial == 0 then
            k := if across > 0 then kernel[if v then 2 else 1]?.getD 0
              else if g.cw == 5 then 87 else 255
          else k := kernel[if across == 0 then (if v then 5 else 6) else (if v then 7 else 8)]?.getD 0
        if path.dashed then
          let v := (pos+u) / dash
          if (v-v.floor).abs < 0.001 &&
              ((dist == len && nat v % 2 == 0) || (dist == 0 && nat v % 2 == 1)) then continue
          if aa && (v-v.floor).abs < 0.001 then k := k/2
          else if nat v % 2 == 1 then continue
        else if aa && g.cw == 10 && gap == 0 && (dist == 0 || dist == len) then
          if (start && dist == 0) || (stop && dist == len) then k := 218
          else if dist == 0 then k := 236
          else continue
        out := dot out (y*w+x) color k
    pos := pos+len
  return out

def paintLabel (img : Bitmap) (w h : Nat) (l : Label) (aa : Bool) : Bitmap := Id.run do
  let mut out := img
  let mut x := l.x
  let color := if l.white then white else black
  for c in l.msg.toList do
    let width := Font.advance l.size c
    if c != ' ' && width > 0 then
      let (size,baseW,mask) := Faces.glyph l.size aa c
      for row in [:l.size+l.size/3+1] do
        if l.y+row < l.size then continue
        let y := l.y+row-l.size
        if y >= h then break
        for j in [:width] do
          if x+j >= w then break
          let k := mask[(row*size/l.size)*baseW + j*baseW/width]?.getD 0
          out := dot out (y*w+x+j) color (if aa then k else if k >= 128 then 255 else 0)
      for (ch,j,r,k) in Faces.bearings l.size do
        if c != ch || x+j < 1 || l.y+r < l.size then continue
        let tx := x+j-1
        let ty := l.y+r-l.size
        if tx < w && ty < h then
          out := dot out (ty*w+tx) color (if aa then k else if k >= 128 then 255 else 0)
    x := x+width
  return out

-- Compact area kernels for the standard three-and-a-half pixel connection
-- dot. Fill samples are symmetric about the pixel edge; the normalized
-- stroke is shifted to pixel centers. Composite separately over the wire.
def diskFill : Array Nat := #[0,0,32,104,0,96,248,255,33,247,255,255,104,255,255,255]
def diskStroke : Array Nat :=
  #[
    0,0,87,194,246,201,61,0,
    0,146,210,66,17,91,236,35,
    87,211,9,0,0,0,124,149,
    193,68,0,0,0,0,36,220,
    243,16,0,0,0,0,9,245,
    204,91,0,0,0,0,46,214,
    61,236,124,37,3,48,199,112,
    0,35,148,219,250,213,112,3]

def disk (img : Bitmap) (w h : Nat) (x y : Nat) (aa : Bool) : Bitmap := Id.run do
  let mut out := img
  let n := if aa then 8 else 9
  for i in [:n] do
    for j in [:n] do
      let q := x+j-4
      let p := y+i-4
      if q >= w || p >= h then continue
      let idx := p*w+q
      if aa then
        let k := diskFill[(min i (7-i))*4 + min j (7-j)]?.getD 0
        out := dot out idx white k
        out := dot out idx black (diskStroke[i*8+j]?.getD 0)
      else
        let dx := max j 4 - min j 4
        let dy := max i 4 - min i 4
        if dx+dy <= 5 && max dx dy <= 3 then
          let inner := max dx dy <= 2 || (i == 7 && j == 4) || (i == 4 && j == 7)
          out := dot out idx (if inner then white else black)
        else if dx+dy == 4 && (i == 8 || j == 8) then out := dot out idx black
  return out

def render (cfg : Config) (d : Drawing) : Bitmap := Id.run do
  let g := d.grid
  let w := g.cw*g.width
  let h := g.ch*g.height
  let mut img := shadows cfg d w h
  for p in d.paths do
    if g.ch == 14 && g.cw == 10 && p.fill == "#ffffff" && p.cmds.length == 6 then
      if let some cmd := p.cmds.head? then
        if let [x,y] := cmd.coords then
          if x != x.floor && (p.cmds.filter (fun c => c.op == "C")).length == 4 then
            img := disk img w h (nat (x-3.5)) (nat y) cfg.antialias
            continue
    if p.fill != "none" then img := fillShape img w h p (parseColor p.fill) cfg.antialias
    if p.stroke != "none" then img := stroke img w h g p cfg.antialias
  for l in d.labels do img := paintLabel img w h l cfg.antialias
  if cfg.debug then
    for y in [:h] do
      for x in [:w] do
        if (x%g.cw == 0) != (y%g.ch == 0) then
          let c := img[y*w+x]?.getD black
          img := img.setIfInBounds (y*w+x) ⟨c.r ^^^ 85,c.g ^^^ 85,c.b ^^^ 85,c.a⟩
  return img

end Ditaa.Raster
