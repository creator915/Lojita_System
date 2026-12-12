import Arena.Types
import Arena.Twist
namespace Arena.Terrain
open Arena.Types Arena.Twist

def realNat (x : Nat) : Float := (UInt64.ofNat x).toFloat

def turns (w h : Nat) : Nat :=
  (realNat (w*h*100)).sqrt.toUInt64.toNat

-- The default size uses a time-seeded additive generator, independent
-- of the explicit terrain seed. Its 16 bins favour the middle sizes.
def defaultSize (seconds : Nat) : Nat := Id.run do
  let mut a := #[max 1 (seconds % 2147483647)]
  for i in [1:31] do a := a.push (a[i-1]! * 16807 % 2147483647)
  for i in [31:34] do a := a.push a[i-31]!
  for i in [34:345] do a := a.push ((a[i-3]! + a[i-31]!) % 4294967296)
  let bin := a[344]! / 2 % 16
  return if bin == 0 then 20 else if bin < 3 then 25 else if bin < 6 then 30
         else if bin < 10 then 35 else if bin < 13 then 40 else if bin < 15 then 45 else 50

abbrev Field := Array Float

-- A toroidal cross filter. Blur the factors in a subdivision locally,
-- then blur the two fully tiled fields globally, across all the seams.
def blur (w h : Nat) (k : Float) (xs : Field) : Field := Id.run do
  let mut ys := Array.emptyWithCapacity (w*h)
  for y in [:h] do
    let up := (y+h-1)%h*w
    let down := (y+1)%h*w
    for x in [:w] do
      let t := k * xs[y*w+x]! + xs[y*w+(x+1)%w]! + xs[y*w+(x+w-1)%w]! +
        xs[up+x]! + xs[down+x]!
      ys := ys.push (t / (k + 4.0))
  return ys

structure Patch where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  values : Field

def part (n i : Nat) := n / 4 + (if i < n%4 then 1 else 0)

-- Draw in pre-order. Child rectangles partition each axis into up to
-- four pieces, giving any extra cells to the first pieces.
def noise : Nat → Nat → Nat → Gen → Float × Field × Gen
  | 0, _, _, g => (1.0, #[1.0], g)
  | fuel+1, w, h, g => Id.run do
    let (u, g) := real g
    let root := u * u.sqrt
    if w == 1 && h == 1 then return (root, #[1.0], g)
    let mut gen := g
    let mut kids : Array Patch := #[]
    let mut scales := #[]
    let mut y := 0
    for j in [:min 4 h] do
      let b := part h j
      let mut x := 0
      for i in [:min 4 w] do
        let a := part w i
        let (v, zs, g') := noise fuel a b gen
        gen := g'
        scales := scales.push v
        kids := kids.push ⟨x,y,a,b,zs⟩
        x := x+a
      y := y+b
    scales := blur (min w 4) (min h 4) 12.0 scales
    let mut out := Array.replicate (w*h) 0.0
    for p in kids, k in scales do
      for dy in [:p.h] do
        for dx in [:p.w] do
          out := out.setIfInBounds ((p.y+dy)*w+p.x+dx) (p.values[dy*p.w+dx]! * k)
    return (root, out, gen)

structure Layout where
  horizontal : Bool
  count : Nat
  cols : Nat
  rows : Nat
  w : Nat
  h : Nat
  bw : Nat
  bh : Nat
  deriving Inhabited

def layout (w h n : Nat) (hor : Bool) : Layout :=
  let small := if n == 4 || n == 6 then 2 else 1
  let large := n / small
  let cols := if hor then large else small
  let rows := if hor then small else large
  let bw := if hor then w / cols else w / cols / n * n
  let bh := if hor then h / rows / n * n else h / rows
  ⟨hor, n, cols, rows, bw*cols, bh*rows, bw, bh⟩

def mirror (x tile pieces : Nat) : Nat :=
  if pieces == 2 && x >= tile then tile*2 - 1 - x else x % tile

-- The shift is a shear perpendicular to the major axis of replication.
def locate (l : Layout) (shift x y : Nat) : Nat × Nat :=
  let u := if l.horizontal then x else (x+shift*(y/l.bh)*(l.w/l.rows))%l.w
  let v := if l.horizontal then (y+shift*(x/l.bw)*(l.h/l.cols))%l.h else y
  let i := mirror u l.bw l.cols
  let j := mirror v l.bh l.rows
  let id := if i == l.bw/2 && j == l.bh/2 then (v/l.bh)*l.cols + u/l.bw + 1 else 0
  (id,j*l.bw+i)

def normalize (l : Layout) (xs : Field) (top : Nat) : Array Nat := Id.run do
  let mut zs := xs
  for _ in [:turns l.w l.h / 50 + 1] do
    zs := blur l.w l.h 8.0 zs
  let m := zs.foldl (fun acc x => if x > acc then x else acc) 0.0
  return zs.map fun x => ((realNat top * x / m) + 0.5).toUInt64.toNat

def board (w h n players seed : Nat) : Option Board := Id.run do
  let (choice, g) := next (init seed)
  let l := layout w h n (choice%2 == 1)
  if l.w == 0 || l.h == 0 || l.w*l.h > 1000000 then return none
  let (_, p, g) := noise (l.bw+l.bh) l.bw l.bh g
  let (_, s, g) := noise (l.bw+l.bh) l.bw l.bh g
  let (shift, g) := if n == 6 then (0,g) else next g
  let (pm, g) := next g
  let (sm, _) := next g
  let mut locs := Array.emptyWithCapacity (l.w*l.h)
  for y in [:l.h] do
    for x in [:l.w] do locs := locs.push (locate l shift x y)
  let ps := normalize l (locs.map fun (_,i) => p[i]!) (pm%10+6)
  let ss := normalize l (locs.map fun (_,i) => s[i]!) (sm%106+150)
  let cells := locs.mapIdx fun i (owner,_) =>
    { owner := if owner <= players then owner else 0
      strength := ss[i]!
      production := if owner == 0 then ps[i]! else max 1 ps[i]! : Cell }
  return some ⟨l.w,l.h,cells⟩

end Arena.Terrain
