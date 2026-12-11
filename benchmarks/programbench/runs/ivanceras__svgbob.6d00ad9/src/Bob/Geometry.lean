import Bob.Types
import Bob.Number
import Std.Data.HashMap.Basic
namespace Bob.Geometry
open Bob.Types

private structure Box where
  x0 : Int
  y0 : Int
  x1 : Int
  y1 : Int

private def box (a b : Pt) : Box :=
  ⟨min a.x b.x, min a.y b.y, max a.x b.x, max a.y b.y⟩

private def Box.join (b c : Box) : Box :=
  ⟨min b.x0 c.x0, min b.y0 c.y0, max b.x1 c.x1, max b.y1 c.y1⟩

private def Box.contains (b c : Box) : Bool :=
  b.x0 <= c.x0 && b.y0 <= c.y0 && c.x1 <= b.x1 && c.y1 <= b.y1

private def bounds : Frag → Box
  | .line a b _ | .arc a b .. => box a b
  | .circ p r _ => ⟨p.x-r, p.y-r, p.x+r, p.y+r⟩
  | .rect p w h .. => ⟨p.x, p.y, p.x+w, p.y+h⟩
  | .text p _ => box p p
  | .poly [] _ => ⟨0,0,0,0⟩
  | .poly (p::ps) _ => ps.foldl (fun b q => b.join (box q q)) (box p p)

private def before (a b : Pt) : Bool := a.y < b.y || (a.y == b.y && a.x <= b.x)

private def cross (a b p : Pt) : Int :=
  (b.x-a.x)*(p.y-a.y) - (b.y-a.y)*(p.x-a.x)

private def onSeg (a b p : Pt) : Bool :=
  cross a b p == 0 && (box a b).contains (box p p)

private def linearClass (cls : String) : Bool := cls == "solid" || cls == "broken"

private def normLine (a b : Pt) (cls : String) : Frag :=
  if before a b then .line a b cls else .line b a cls

private def lineHits (a b c d : Pt) : Bool :=
  onSeg a b c || onSeg a b d || onSeg c d a || onSeg c d b

-- Distances along an oblique line are quantized separately to single
-- precision. At exact cell corners the resulting triangle inequality need
-- not be exact (long diagonals sometimes remain a group of several runs).
private def dist (a b : Pt) : Float :=
  let dx := a.x - b.x
  let dy := a.y - b.y
  ((dx*dx + dy*dy).toNat.toUInt64.toFloat32.sqrt).toFloat

private def mergeLine (a b c d : Pt) (k l : String) : Option Frag := do
  guard (linearClass k && linearClass l)
  guard (cross a b c == 0 && cross a b d == 0 && cross c d a == 0 && cross c d b == 0)
  guard (lineHits a b c d)
  let lo := fun p q => if before p q then p else q
  let hi := fun p q => if before p q then q else p
  let p := lo (lo a b) (lo c d)
  let q := hi (hi a b) (hi c d)
  if p.x != q.x && p.y != q.y then
    let full := dist p q + 0.0000024
    guard ([a,b,c,d].all fun t => dist p t + dist t q <= full)
  return .line p q
    (if k == "broken" || l == "broken" then "broken" else "solid")

private def marker (a b p : Pt) (cls : String) (r : Int) (fill : String) : Option Frag := do
  guard (linearClass cls && r <= 4)
  let lim : Int := if a.y == b.y then 6 else 12
  let near := fun q : Pt => (q.x-p.x)*(q.x-p.x) + (q.y-p.y)*(q.y-p.y) <= lim*lim
  let tailPt ← if near b then some a else if near a then some b else none
  let mark := if fill == "filled" then "circle" else if r >= 4 then "big_open_circle" else "open_circle"
  return .line tailPt p (cls ++ " end_marked_" ++ mark)

private def mergeFrag : Frag → Frag → Option Frag
  | .line a b k, .line c d l => mergeLine a b c d k l
  | .circ p r fill, .line a b k | .line a b k, .circ p r fill => marker a b p k r fill
  | .text a s, .text b t =>
    if a.y == b.y && a.x + Int.ofNat s.utf8ByteSize * 8 == b.x then some (.text a (s ++ t))
    else if a.y == b.y && b.x + Int.ofNat t.utf8ByteSize * 8 == a.x then some (.text b (t ++ s))
    else none
  | _, _ => none

private def touch : Frag → Frag → Bool
  | .line a b k, .line c d l => linearClass k && linearClass l && lineHits a b c d
  | .arc c d .., .line a b k | .line a b k, .arc c d .. =>
    linearClass k && (a == c || a == d || b == c || b == d)
  | .arc a b .., .arc c d .. => a == c || a == d || b == c || b == d
  | .text a s, .text b t =>
    a.y == b.y && b.x < a.x + Int.ofNat s.utf8ByteSize * 8 && a.x < b.x + Int.ofNat t.utf8ByteSize * 8
  | _, _ => false

-- Keep the earliest output slot when two pieces coalesce. Scanning the
-- live slots from the end is observable, e.g. when a circle sees two lines.
private def tryInto {α} (combine : α → α → Option α) (a : α) : List α → Option (List α)
  | [] => none
  | b::bs =>
    match combine b a with
    | some c => some (c::bs)
    | none => (tryInto combine a bs).map (b :: ·)

private def passes {α} (combine : α → α → Option α) : Nat → List α → List α
  | 0, xs => xs
  | n+1, xs =>
    let (rev, changed) := xs.foldl (fun (acc : List α × Bool) a =>
      match tryInto combine a acc.1 with
      | some ys => (ys, true)
      | none => (a::acc.1, acc.2)) ([],false)
    if changed then passes combine n rev.reverse else xs

-- The source indices let box endorsement subtract just its own ink. This
-- matters when a connected set of cells separates after its border is gone.
private structure Piece where
  ink : Frag
  sources : List Nat

private def pieces (xs : List Frag) : List (List Piece) :=
  let vals := xs.zipIdx.map fun (f,i) => (⟨f,[i]⟩ : Piece)
  let ms := passes (fun a b => (mergeFrag a.ink b.ink).map fun f => (⟨f,b.sources ++ a.sources⟩ : Piece))
    vals.length vals
  passes (fun (as bs : List Piece) =>
    if as.any (fun a => bs.any fun b => touch a.ink b.ink) then some (as ++ bs) else none)
    ms.length (ms.map ([·]))

private def hor : Frag → Option (Int × Int)
  | .line a b k => if linearClass k && a.y == b.y then some (min a.x b.x,max a.x b.x) else none
  | _ => none

private def vert : Frag → Option (Int × Int)
  | .line a b k => if linearClass k && a.x == b.x then some (min a.y b.y,max a.y b.y) else none
  | _ => none

private def arcRadius : Frag → Option Int
  | .arc _ _ r .. => some r
  | _ => none

private def endorse (g : Group) : Option Frag := do
  let f::fs := g | none
  guard (g.length == 4 || g.length == 8)
  let [u,v] := g.filterMap hor | none
  let [s,t] := g.filterMap vert | none
  guard (u == v && s == t)
  let radii := g.filterMap arcRadius
  guard (radii.length + 4 == g.length)
  let rx := radii.headD 0
  guard (radii.all (· == rx))
  let b := fs.foldl (fun b x => b.join (bounds x)) (bounds f)
  let broken := g.any fun | .line _ _ k => k == "broken" | _ => false
  return .rect ⟨b.x0,b.y0⟩ (b.x1-b.x0) (b.y1-b.y0) rx (if broken then "broken nofill" else "solid nofill")

private def tag (s : String) : Option String := do
  let '{' :: more := s.toList | none
  let chars := more.takeWhile (· != '}')
  guard (chars.length < more.length)
  let ids := (String.ofList chars).splitOn ","
  guard (ids.all (fun id => match id.toList with
    | [] => false
    | a::cs => (a.isAlpha || a == '_') && cs.all (fun c => c.isAlphanum || c == '_')))
  return String.intercalate " " ids

private structure PaintBox where
  xmin : Float32
  ymin : Float32
  xmax : Float32
  ymax : Float32

private def PaintBox.contains (a b : PaintBox) : Bool :=
  a.xmin <= b.xmin && a.ymin <= b.ymin && b.xmax <= a.xmax && b.ymax <= a.ymax

private def f32 (x : Int) : Float32 :=
  let mag := x.natAbs.toUInt64.toFloat32
  if x < 0 then -mag else mag

private def paintBox (scale : Float32) (f : Frag) : PaintBox :=
  let b := bounds f
  let x0 := f32 b.x0 * scale
  let y0 := f32 b.y0 * scale
  let x1 := f32 b.x1 * scale
  let y1 := f32 b.y1 * scale
  match f with
  | .text _ s => ⟨x0,y0,x0 + s.utf8ByteSize.toUInt64.toFloat32,y0⟩
  | .circ p r _ =>
    let x := f32 p.x * scale
    let y := f32 p.y * scale
    let t := (f32 r * scale).abs
    ⟨x-t,y-t,x+t,y+t⟩
  | .poly ps _ =>
    if scale.isInf then
      let invalid := Float32.ofBits 2143289344
      ⟨invalid,invalid,invalid,invalid⟩
    else
    let lim := Float32.ofBits 2139095039
    ps.foldl (fun b p =>
      let x := f32 p.x * scale
      let y := f32 p.y * scale
      ⟨min b.xmin x, min b.ymin y, max b.xmax x, max b.ymax y⟩) ⟨lim,lim,-lim,-lim⟩
  | _ => ⟨min x0 x1, min y0 y1, max x0 x1, max y0 y1⟩

private structure Node where
  f : Frag
  box : PaintBox
  parent : Option Nat
  extra : String := ""
  childrenRev : List Nat := []

-- Insertion builds a containment forest in paint order. A new primitive
-- can be a child of an existing item but never adopts earlier siblings.
private def paint (scale : Float32) (fs : List Frag) : List (Group × String) := Id.run do
  let mut nodes : Array Node := #[]
  let mut rootsRev : List Nat := []
  for f in fs do
    let b := paintBox scale f
    let mut up := none
    let mut choices := rootsRev
    for _ in [:nodes.size] do
      let some i := choices.find? (fun k => (nodes[k]?).any fun v => v.box.contains b) | break
      let some v := nodes[i]? | break
      up := some i
      choices := v.childrenRev
    if let some i := up then
      if let .text _ s := f then
        if let some name := tag s then
          nodes := nodes.modify i (fun v => {v with extra := if v.extra.isEmpty then name else v.extra ++ " " ++ name})
          continue
    let slot := nodes.size
    nodes := nodes.push ⟨f,b,up,"",[]⟩
    match up with
    | some i => nodes := nodes.modify i (fun v => {v with childrenRev := slot :: v.childrenRev})
    | none => rootsRev := slot::rootsRev
  let mut kids : Array (List (Group × String)) := Array.replicate nodes.size []
  let mut roots := []
  for j in [:nodes.size] do
    let i := nodes.size-1-j
    let some v := nodes[i]? | continue
    let items := ([v.f],v.extra) :: (kids[i]?.getD [])
    match v.parent with
    | some p => kids := kids.modify p (items ++ ·)
    | none => roots := items ++ roots
  return roots

structure Drawing where
  approved : List Frag := []
  singles : List Frag := []
  groups : List Group := []
  links : List (List (Nat × Nat)) := []
  deriving Inhabited

def Drawing.thenDo (a b : Drawing) : Drawing :=
  ⟨a.approved ++ b.approved, a.singles ++ b.singles, a.groups ++ b.groups,[]⟩

abbrev Indices := Std.HashMap (Nat × Nat) Unit

-- Preserve the source incidence relation: the same cell can supply a
-- rectangle side and an independent connector. Only drop it once every
-- unconsumed group has released it.
def analyze (records : List ((Nat × Nat) × Frag)) (recognize : Bool) : Drawing × Indices := Id.run do
  let cells := (records.map Prod.fst).toArray
  let mut ap := []
  let mut singles := []
  let mut groups := []
  let mut live : Indices := {}
  let mut links := []
  for ps in pieces (records.map Prod.snd) do
    let fs := ps.map Piece.ink
    let shape := if recognize then endorse fs else none
    if let some f := shape then ap := f :: ap
    else
      let span := ps.flatMap fun p => p.sources.filterMap fun i => cells[i]?
      for c in span do live := live.insert c ()
      if span.length > 1 then links := span :: links
      match fs with
      | [] => pure ()
      | [f] => singles := f :: singles
      | _ => groups := fs :: groups
  return (⟨ap.reverse,singles.reverse,groups.reverse,links⟩,live)

def renderOrder (scale : Bob.Number.F) (drawings : List Drawing) (quoted : List Frag) : List (Group × String) :=
  let bits := scale.mag + (if scale.neg then 2^31 else 0)
  paint (Float32.ofBits bits.toUInt32) (drawings.flatMap Drawing.approved ++ drawings.flatMap Drawing.singles ++ quoted) ++
    (drawings.flatMap Drawing.groups).map (fun g => (g,""))

end Bob.Geometry