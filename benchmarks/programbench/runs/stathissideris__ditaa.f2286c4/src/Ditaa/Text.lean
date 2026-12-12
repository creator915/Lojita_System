import Ditaa.Types
import Ditaa.Input
import Ditaa.Trace
import Ditaa.Font
namespace Ditaa.Text
open Ditaa.Types Ditaa.Trace

structure Mark where
  pos : Pt
  color : String := ""
  tag : String := ""
  deriving Inhabited

def markup (g : Grid) : List Mark := Id.run do
  let mut out := #[]
  for p in points g do
    let ch := atP g p
    if ch == 'c' then
      let rgb := [g.get (p.x+1) p.y,g.get (p.x+2) p.y,g.get (p.x+3) p.y]
      if rgb.all (fun c => "0123456789ABCDEF".toList.contains c) then
        let color := "#" ++ (String.ofList (rgb.flatMap (fun c => [c,c]))).toLower
        out := out.push {pos := p, color : Mark}
    else if ch == '{' then
      let a := g.get (p.x+1) p.y
      let b := g.get (p.x+2) p.y
      let t := if b == '}' then String.singleton a else if g.get (p.x+3) p.y == '}' then String.ofList [a,b] else ""
      if ["d","s","o","io","tr","mo","c"].contains t then out := out.push {pos := p,tag := t : Mark}
  return out.toList

def contains (poly : List Pt) (p : Pt) : Bool := Id.run do
  let mut inside := false
  let mut a := poly.getLast?.getD default
  for b in poly do
    if a.x == b.x && p.x < a.x && p.y >= min a.y b.y && p.y < max a.y b.y then inside := !inside
    a := b
  return inside

def owner (cs : List Chain) (p : Pt) : Option Chain :=
  (cs.filter fun c => c.closed && contains c.cells p).foldl (fun best c =>
    match best with
    | none => some c
    | some t => if (area2 c.cells).natAbs < (area2 t.cells).natAbs then some c else some t) none

def markFor (cs : List Chain) (ms : List Mark) (c : Chain) : Mark :=
  ms.foldl (fun m a =>
    if (owner cs a.pos).any (fun t => t.cells.head? == c.cells.head? && t.cells == c.cells) then
      {m with color := if a.color == "" then m.color else a.color, tag := if a.tag == "" then m.tag else a.tag}
    else m) default

def textOnly (g : Grid) (ms : List Mark) : Grid := Id.run do
  let mut rows := #[]
  for row in g.rows, y in [:g.height] do
    let mut a := row
    for x in [:g.width] do
      if blankForText g ⟨x,y⟩ then a := a.setIfInBounds x ' '
    for m in ms do
      if m.pos.y != y then continue
      for i in [:(if m.color != "" then 4 else m.tag.length+2)] do
        a := a.setIfInBounds (m.pos.x+i) ' '
    rows := rows.push a
  return {g with rows}

structure Run where
  x : Nat
  y : Nat
  stop : Nat
  deriving Inhabited, BEq

def runs (g : Grid) : List Run := Id.run do
  let mut rs := #[]
  for y in [:g.height] do
    let mut start := 0
    for x in [:g.width] do
      if g.get x y != ' ' then
        if start == 0 then start := x
        if g.get (x+1) y == ' ' && g.get (x+2) y == ' ' then
          rs := rs.push (Run.mk start y (x+1))
          start := 0
  return rs.toList

def connected (a b : Run) : Bool :=
  (a.y+1 == b.y || b.y+1 == a.y) && a.x < b.stop && b.x < a.stop

def orderRuns (rs : List Run) : List (List Run) := Id.run do
  let cap := bucketSize (rs.foldl (fun n r => n + (r.stop-r.x)) 0)
  let key := fun (r : Run) => (List.range (r.stop-r.x)).foldl (fun best i =>
    min best (rank cap ⟨r.x+i,r.y⟩)) cap
  let mut todo := rs.mergeSort (fun a b => key a <= key b)
  let mut out := #[]
  for _ in [:rs.length] do
    let seed :: rest := todo | break
    todo := rest
    let mut work := #[seed]
    for i in [:rs.length] do
      let some cur := work[i]? | break
      let (new,rem) := todo.partition (connected cur)
      todo := rem
      work := work ++ new.toArray
    out := out.push (work.toList.mergeSort (fun a b => if a.y == b.y then a.x <= b.x else a.y <= b.y))
  return out.toList

def typeset (original g : Grid) (cs : List Chain) (ms : List Mark) (group : List Run) (r : Run) : Label :=
  let x := r.x
  let y := r.y
  let stop := max r.stop (x+2)
  let a := (g.rows[y]?.getD #[]).extract x stop
  let span := a.size * g.cw
  let msg := Input.cleanString a
  let (f,w) := Font.fit g.ch span msg.toList
  -- Measure vertical alignment on word boundaries in the connected
  -- text block. The trailing pad of a one-cell run is not ink.
  let right := (group.filter fun a =>
    a.x < stop && stop <= a.stop && g.get (stop-1) a.y != ' ' && g.get stop a.y == ' ').length
  let left := (group.filter fun a =>
    a.x <= x && x < a.stop && g.get (x-1) a.y == ' ' && g.get x a.y != ' ').length
  let offset := if left == right || (left <= 1 && right <= 1) then span/2-w/2 else if left > right then 0 else span-w
  let white := match owner cs ⟨x,y⟩ with
    | none => false
    | some c =>
      let col := (markFor cs ms c).color
      col != "" && col.toList.all (fun ch => ch < 'c')
  let across := (List.range a.size).any fun j => isArrow original ⟨x+j,y⟩
  let white := white || across || original.get x (y+1) == '^' || (isArrow original ⟨x,y-1⟩ && "vV".toList.contains (original.get x (y-1)))
  ⟨x*g.cw + offset, y*g.ch + Font.baseline g.ch f, f, msg, white⟩

def labels (g : Grid) (cs : List Chain) (ms : List Mark) : List Label :=
  let clean := textOnly g ms
  (orderRuns (runs clean)).flatMap fun group => group.map (typeset g clean cs ms group)

end Ditaa.Text
