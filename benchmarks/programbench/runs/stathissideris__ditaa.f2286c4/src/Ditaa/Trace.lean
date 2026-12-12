import Ditaa.Types
namespace Ditaa.Trace
open Ditaa.Types

def dirs : List Nat := [0,1,2,3]
def step (p : Pt) (d : Nat) : Pt :=
  match d % 4 with
  | 0 => ⟨p.x+1,p.y⟩
  | 1 => ⟨p.x,p.y+1⟩
  | 2 => ⟨p.x-1,p.y⟩
  | _ => ⟨p.x,p.y-1⟩

def dir (p q : Pt) : Nat :=
  if p.x < q.x then 0 else if p.y < q.y then 1 else if p.x > q.x then 2 else 3

def slot (g : Grid) (p : Pt) : Nat := p.y * g.width + p.x
def atP (g : Grid) (p : Pt) : Char := g.get p.x p.y
def points (g : Grid) : List Pt :=
  (List.range g.height).flatMap fun y => (List.range g.width).map fun x => ⟨x,y⟩

def bucketSize (n : Nat) : Nat :=
  2 ^ (max 4 (((n*4-1)/3).log2+1))

def rank (cap : Nat) (p : Pt) : Nat := (p.x ^^^ p.y) % cap

def isArrow (g : Grid) (p : Pt) : Bool :=
  let c := atP g p
  "<>^".toList.contains c || (("vV".toList.contains c) && "|:".toList.contains (atP g (step p 3)))

def accepts (c : Char) (d : Nat) : Bool :=
  if d%2 == 0 then "-=+*/\\".toList.contains c else "|:+*/\\".toList.contains c

def ports (g : Grid) (p : Pt) : List Nat :=
  let c := atP g p
  let ds := dirs.filter fun d => accepts c d && accepts (atP g (step p d)) d
  if c == '/' then
    if ds.contains 1 && ds.contains 0 then [0,1] else if ds.contains 2 && ds.contains 3 then [2,3] else []
  else if c == '\\' then
    if ds.contains 1 && ds.contains 2 then [1,2] else if ds.contains 0 && ds.contains 3 then [0,3] else []
  else if c == '+' && ds.length < 2 then []
  else ds

def links (g : Grid) (p : Pt) :=
  (ports g p).filter fun d => (ports g (step p d)).contains ((d+2)%4)

def isLine (g : Grid) (p : Pt) : Bool :=
  let c := atP g p
  "-=|:".toList.contains c || (("+*/\\".toList.contains c) && !(links g p).isEmpty)

def blankForText (g : Grid) (p : Pt) : Bool :=
  let c := atP g p
  c == '*' || isLine g p || isArrow g p || (c == '+' && dirs.any fun d => accepts (atP g (step p d)) d)

structure Chain where
  cells : List Pt
  closed : Bool := false
  dashed : Bool := false
  deriving Inhabited

def code (g : Grid) (p : Pt) (d : Nat) := slot g p * 4 + d

def area2 (ps : List Pt) : Int := Id.run do
  let mut a : Int := 0
  let mut prev := ps.getLast?.getD default
  for p in ps do
    a := a + Int.ofNat (prev.x*p.y) - Int.ofNat (p.x*prev.y)
    prev := p
  return a

def cycleOrder (ps : List Pt) : List Pt := Id.run do
  let cap := bucketSize ps.length
  let mut k := 0
  let mut best := cap
  let mut first : Pt := default
  for p in ps, i in [:ps.length] do
    let v := rank cap p
    if v < best || (v == best && (p.y < first.y || (p.y == first.y && p.x < first.x))) then
      first := p
      best := v
      k := i
  let rotated := ps.drop k ++ ps.take k
  match rotated with
  | a::b::rest =>
    let z := rest.getLast?.getD b
    if rank cap b < rank cap z || (rank cap b == rank cap z && a.x == b.x) then return rotated
    return a::rest.reverse ++ [b]
  | _ => return rotated

def dashedCell (g : Grid) (p : Pt) : Bool := "=:".toList.contains (atP g p)

-- Walk both sides of each wire, keeping clockwise faces. Bridges appear
-- twice in a face walk and are reserved for the open-chain pass.
def faces (g : Grid) (adj : Array (List Nat)) (active : List Pt) : List Chain × Array Bool := Id.run do
  let mut seen := Array.replicate (4*adj.size) false
  let mut used := Array.replicate (4*adj.size) false
  let mut out := #[]
  for seed in active do
    for initial in adj[slot g seed]?.getD [] do
      if seen[code g seed initial]?.getD true then continue
      let mut d := initial
      let mut p := seed
      let mut walk := #[]
      for _ in [:active.length*4+1] do
        let idx := code g p d
        if seen[idx]?.getD true then break
        seen := seen.setIfInBounds idx true
        walk := walk.push p
        p := step p d
        let ns := adj[slot g p]?.getD []
        let ds := [(d+1)%4,d,(d+3)%4,(d+2)%4]
        d := (ds.find? ns.contains).getD ((d+2)%4)
      if walk.size < 4 || area2 walk.toList <= 0 then continue
      let mut simp : Array Pt := #[]
      for a in walk do
        if simp.size >= 2 && simp[simp.size-2]? == some a then
          simp := simp.pop
        else simp := simp.push a
      for _ in [:simp.size/2] do
        if simp.size < 3 || simp[0]? != simp.back? then break
        simp := simp.extract 1 (simp.size-1)
      let cells := simp.toList
      let mut last := cells.getLast?.getD seed
      for a in cells do
        used := used.setIfInBounds (code g last (dir last a)) true
        used := used.setIfInBounds (code g a (dir a last)) true
        last := a
      out := out.push { cells := cycleOrder cells, closed := true, dashed := cells.any (dashedCell g) : Chain }
  return (out.toList,used)

-- Connectivity is discovered on a three-by-three stencil at each
-- original cell. Its minimum subcell bucket determines discovery order.
def stamp (g : Grid) (p : Pt) : List Pt :=
  let a : Pt := ⟨3*p.x+1,3*p.y+1⟩
  let c := atP g p
  let ns := if "-=".toList.contains c then [0,2] else if "|:".toList.contains c then [1,3] else links g p
  a :: ns.map (step a)

def wireRank (g : Grid) (cap : Nat) (c : Chain) : Nat :=
  c.cells.foldl (fun best p => (stamp g p).foldl (fun n a => min n (rank cap a)) best) cap

def bridge (g : Grid) : Grid :=
  let rows := g.rows.map fun row => Id.run do
    let mut a := row
    for i in [1:row.size-1] do
      let ch := row[i]?.getD ' '
      if ch.isAlphanum && row[i-1]? == some '-' && row[i+1]? == some '-' then a := a.setIfInBounds i '-'
    return a
  {g with rows}

def turn (c : Chain) : Chain := {c with cells := c.cells.reverse}

-- At a junction the walk from the first endpoint is suspended until
-- the outgoing branches have been visited. Orient each outgoing ray
-- from the junction and the incoming ray towards the junction.
def atJunction (adj : Array (List Nat)) (g : Grid) (pt : Pt) : Bool :=
  (adj[slot g pt]?.getD []).length >= 3

def orderWires (g : Grid) (adj : Array (List Nat)) (cs : List Chain) : List Chain := Id.run do
  let mut todo := cs
  let mut out := #[]
  for _ in [:cs.length] do
    let c :: rest := todo | break
    todo := rest
    let some joint := c.cells.find? (atJunction adj g) | out := out.push c; continue
    let (group,other) := rest.partition fun b => b.cells.contains joint
    if group.isEmpty then
      out := out.push c
      continue
    todo := other
    let rays := (c::group).map fun a => if a.cells.head? == some joint then a else turn a
    let cap := bucketSize (rays.foldl (fun n e => n+e.cells.length-1) 1)
    let endRank := fun (a : Chain) =>
      let p := a.cells.getLast?.getD joint
      (rank cap p)*g.width*g.height + slot g p
    let inc :: others := rays.mergeSort (fun a b => endRank a <= endRank b) | continue
    let nxt := fun (a : Chain) =>
      let p := a.cells[1]?.getD joint
      rank 16 p * 4 + (match dir joint p with | 1 => 0 | 3 => 1 | 0 => 2 | _ => 3)
    out := out ++ (others.mergeSort (fun a b => nxt a <= nxt b)).toArray
    out := out.push (turn inc)
  return out.toList

def chains (g : Grid) : List Chain := Id.run do
  let g := bridge g
  let ps := points g
  let adj := (ps.map (links g)).toArray
  let active := ps.filter (isLine g)
  let (closed, flags) := faces g adj active
  let remains := fun (p : Pt) => (adj[slot g p]?.getD []).filter fun d => !(flags[code g p d]?.getD true)
  let mut seen := flags
  let mut result := #[]
  let cap := bucketSize active.length
  for start in active.mergeSort (fun a b => rank cap a <= rank cap b) do
    let ds := remains start
    if ds.isEmpty && (adj[slot g start]?.getD []).isEmpty && "-|".toList.contains (atP g start) then
      result := result.push {cells := [start] : Chain}
    if ds.length == 2 && (adj[slot g start]?.getD []).length == 2 then continue
    for d in ds do
      if seen[code g start d]?.getD true then continue
      let mut path := #[start]
      let mut p := start
      let mut h := d
      for _ in [:active.length+1] do
        seen := seen.setIfInBounds (code g p h) true
        p := step p h
        seen := seen.setIfInBounds (code g p ((h+2)%4)) true
        path := path.push p
        let ns := adj[slot g p]?.getD []
        if ns.length != 2 then break
        let some k := ns.find? (fun k => !(seen[code g p k]?.getD true)) | break
        h := k
      let cells := path.toList
      let f := fun (pt : Pt) => (adj[slot g pt]?.getD []).length > 2 && (remains pt).length == 1
      let a := if f start then path[1]?.getD start else start
      let b := if f p then path[path.size-2]?.getD p else p
      let reverseOrder := if a == b then start.y > p.y || start.x > p.x
        else rank (bucketSize cells.length) b < rank (bucketSize cells.length) a
      let cells := if reverseOrder then cells.reverse else cells
      let dash := cells.any (dashedCell g) || cells.any fun a =>
        (adj[slot g a]?.getD []).length >= 3 && (remains a).any (fun j => dashedCell g (step a j))
      result := result.push { cells, dashed := dash : Chain }
  let expanded := bucketSize (active.foldl (fun n p => n + (stamp g p).length) 0)
  let sorted := result.toList.mergeSort (fun a b => wireRank g expanded a <= wireRank g expanded b)
  let closed := closed.mergeSort fun a b =>
    if a.cells.any (fun p => atJunction adj g p) && b.cells.any (fun p => atJunction adj g p) then
      a.cells.foldl (fun v p => min v (slot g p)) adj.size <= b.cells.foldl (fun v p => min v (slot g p)) adj.size
    else wireRank g expanded a <= wireRank g expanded b
  return closed ++ orderWires g adj sorted

def corners (c : Chain) : List Pt := Id.run do
  let a := c.cells.toArray
  let mut out := #[]
  for p in a, i in [:a.size] do
    let prev := a[(i+a.size-1)%a.size]?.getD p
    let next := a[(i+1)%a.size]?.getD p
    if (prev.x != next.x && prev.y != next.y) || (!c.closed && (i == 0 || i+1 == a.size)) then out := out.push p
  return out.toList

end Ditaa.Trace
