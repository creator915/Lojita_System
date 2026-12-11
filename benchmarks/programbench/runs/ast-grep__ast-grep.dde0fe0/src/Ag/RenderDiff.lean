import Std
import Ag.Types
import Ag.RenderBase
namespace Ag.RenderDiff
open Ag.Types Ag.RenderBase

-- A snake is a consecutive sequence of equal tokens; its coordinates are zero based.
structure Snake where
  x : Nat
  y : Nat
  len : Nat
  deriving Inhabited

structure Reach where
  x : Nat
  y : Nat
  deriving Inhabited

def sameLength (a b : Array String) (x y : Nat) (back : Bool) (limit : Nat) : Nat :=
  let rec walk : Nat → Nat → Nat
    | 0, n => n
    | k+1, n =>
      let i := if back then a.size-1-x-n else x+n
      let j := if back then b.size-1-y-n else y+n
      if a[i]! == b[j]! then walk k (n+1) else n
  walk (min limit (min (a.size-x) (b.size-y))) 0

abbrev Edge := Array (Option Reach)

def advance (a b : Array String) (prev : Edge) (i : Nat) (back : Bool) : Option Reach := do
  let ins := (prev[i]?.join).bind (fun p => if p.y < b.size then some {p with y := p.y+1} else none)
  let del := if i == 0 then none else (prev[i-1]?.join).bind (fun p =>
    if p.x < a.size then some {p with x := p.x+1} else none)
  let p ← match ins, del with
    | some p, some q => some (if p.x ≥ q.x then p else q)
    | none, q => q
    | p, none => p
  let n := sameLength a b p.x p.y back a.size
  return ⟨p.x+n,p.y+n⟩

def opposite (a b : Array String) (r : Reach) (d : Nat) (prev : Edge) : Option Reach :=
  let k := (a.size : Int) - b.size - r.x + r.y + d
  if k < 0 || k.toNat % 2 != 0 then none else prev[k.toNat/2]?.join

-- Bidirectional Myers split, with a bounded search budget for entirely new files.
def midpoint (a b : Array String) : Option Reach := Id.run do
  let mut front : Edge := #[some ⟨0,0⟩]
  let mut back := front
  let odd := (a.size+b.size) % 2 == 1
  for d in [1:min 160 ((a.size+b.size+1)/2)+1] do
    let mut f2 := #[]
    for i in [:d+1] do
      let q := advance a b front i false
      f2 := f2.push q
      if odd then
        if let some p := q then
          if let some bwd := opposite a b p (d-1) back then
            if p.x+bwd.x ≥ a.size then return some p
    front := f2
    let mut b2 := #[]
    for i in [:d+1] do
      let q := advance a b back i true
      b2 := b2.push q
      if !odd then
        if let some p := q then
          if let some fwd := opposite a b p d front then
            if p.x+fwd.x ≥ a.size then return some fwd
    back := b2
  return none

-- For a wholesale rewrite (large edit distance), recover common lines via an
-- ordered occurrence index, avoiding a quadratic line-by-line DP matrix.
def alignLarge (a b : Array String) : List Snake := Id.run do
  let mut idx : Std.HashMap String (List Nat) := {}
  for j in [:b.size] do
    let k := b.size-1-j
    idx := idx.insert b[k]! (k :: idx.getD b[k]! [])
  let mut pos := 0
  let mut rev : List Snake := []
  for i in [:a.size] do
    if pos ≥ b.size then break
    let k := a[i]!
    let cand := (idx.getD k []).dropWhile (· < pos)
    idx := idx.insert k cand
    if let j :: js := cand then
      if j ≤ pos + 32 || (idx.getD (a[i+1]?.getD "") []).isEmpty then
        idx := idx.insert k js
        rev := match rev with
        | v :: vs =>
          if v.x+v.len == i && v.y+v.len == j then { v with len := v.len+1 } :: vs
          else ⟨i,j,1⟩ :: rev
        | [] => [⟨i,j,1⟩]
        pos := j+1
  return rev.reverse

def shiftRuns (x y : Nat) (rs : List Snake) : List Snake :=
  rs.map fun r => ⟨r.x+x,r.y+y,r.len⟩

def alignAt : Nat → Array String → Array String → List Snake
  | 0, a, b => alignLarge a b
  | fuel+1, a, b =>
    if a.isEmpty || b.isEmpty then [] else
      let l := sameLength a b 0 0 false a.size
      let u := sameLength a b 0 0 true (min a.size b.size - l)
      let aa := a.extract l (a.size-u)
      let bb := b.extract l (b.size-u)
      let head := if l == 0 then [] else [⟨0,0,l⟩]
      let tail := if u == 0 then [] else [⟨a.size-u,b.size-u,u⟩]
      let middle := if aa.isEmpty || bb.isEmpty then [] else
        match midpoint aa bb with
        | none => alignLarge aa bb
        | some p =>
          if (p.x == 0 && p.y == 0) || (p.x == aa.size && p.y == bb.size) then alignLarge aa bb
          else alignAt fuel (aa.extract 0 p.x) (bb.extract 0 p.y) ++
            shiftRuns p.x p.y (alignAt fuel (aa.extract p.x aa.size) (bb.extract p.y bb.size))
      head ++ shiftRuns l l middle ++ tail

def equalRuns (a b : Array String) : List Snake := Id.run do
  let mut rev : List Snake := []
  for r in alignAt (2*(a.size+b.size+1).log2+4) a b do
    rev := match rev with
    | v :: vs => if v.x+v.len == r.x && v.y+v.len == r.y then
        {v with len := v.len+r.len} :: vs else r :: rev
    | [] => [r]
  return rev.reverse

def withEol (s : String) (splitCR := false) : List String := Id.run do
  let b := s.toUTF8
  let mut off := 0
  let mut rev := []
  for i in [:b.size] do
    if b[i]! == 10 || (splitCR && b[i]! == 13 && b[i+1]? != some 10) then
      rev := byteslice b off (i+1) :: rev
      off := i+1
  if off < b.size then rev := byteslice b off b.size :: rev
  return rev.reverse

def words (s : String) : Array String := Id.run do
  let mut xs := #[]
  let mut buf := ""
  let mut white := false
  for c in s.toList do
    if !buf.isEmpty && c.isWhitespace != white then
      xs := xs.push buf
      buf := ""
    white := c.isWhitespace
    buf := buf.push c
  if !buf.isEmpty then xs := xs.push buf
  return xs

def ink (add emph : Bool) : String := match add, emph with
  | true, true => "1;48;5;158;38;5;35"
  | false, true => "1;48;5;225;38;5;161"
  | true, false => "38;5;35"
  | false, false => "38;5;161"

def changedSegment (add em : Bool) (s : String) : String :=
  if s.isEmpty then "" else
  if em && (s.endsWith "\n" || s.endsWith "\r") then
    let eol := if s.endsWith "\r\n" then "\r\n" else if s.endsWith "\r" then "\r" else "\n"
    let v := (s.dropEnd eol.length).toString
    (if v.isEmpty then "" else paint true (ink add true) v) ++ paint true (ink add false) eol
  else paint true (ink add em) s

def paintLines (add : Bool) (toks : Array (Array String)) (eqs : Array Nat) : Array String := Id.run do
  let mut idx := 0
  let mut ret := #[]
  for ts in toks do
    let mut accum := ""
    let mut buf := ""
    let mut prev := 0
    for t in ts do
      let runId := eqs[idx]?.getD 0
      if runId != prev then
        accum := accum ++ changedSegment add (prev == 0) buf
        buf := ""
      prev := runId
      idx := idx+1
      buf := buf ++ t
    ret := ret.push (accum ++ changedSegment add (prev == 0) buf)
  return ret

-- Unique shared words anchor a changed passage. Diffing the gaps independently
-- keeps repeated spaces or punctuation from displacing an unchanged expression.
def counts (w : Array String) : Std.HashMap String (Nat × Nat) := Id.run do
  let mut map : Std.HashMap String (Nat × Nat) := {}
  for i in [:w.size] do
    let k := w[i]!
    map := map.insert k ((map.getD k (0,0)).1+1, i)
  return map

def wordRuns (a b : Array String) : List Snake := Id.run do
  let ca := counts a
  let cb := counts b
  let mut x := 0
  let mut y := 0
  let mut rs : Array Snake := #[]
  for i in [:a.size] do
    let k := a[i]!
    if (ca.getD k (0,0)).1 == 1 then
      if let some (1,j) := cb[k]? then
        if j ≥ y then
          for v in equalRuns (a.extract x i) (b.extract y j) do
            rs := rs.push ⟨x+v.x,y+v.y,v.len⟩
          rs := rs.push ⟨i,j,1⟩
          x := i+1
          y := j+1
  for v in equalRuns (a.extract x a.size) (b.extract y b.size) do
    rs := rs.push ⟨x+v.x,y+v.y,v.len⟩
  let mut rev : List Snake := []
  for r in rs do
    rev := match rev with
    | v :: vs => if v.x+v.len == r.x && v.y+v.len == r.y then
        {v with len := v.len+r.len} :: vs else r :: rev
    | [] => [r]
  return rev.reverse

def paintChanges (a b : Array String) : Array String × Array String := Id.run do
  if !a.isEmpty && !b.isEmpty && 4 * min a.size b.size ≥ a.size+b.size then
    let ta := a.map words
    let tb := b.map words
    let wa := ta.flatten
    let wb := tb.flatten
    let runs := wordRuns wa wb
    let equalCount := runs.foldl (fun acc r => acc+r.len) 0
    if 4 * equalCount ≥ wa.size+wb.size then
      let mut ea := Array.replicate wa.size 0
      let mut eb := Array.replicate wb.size 0
      let mut idn := 1
      for r in runs do
        for j in [:r.len] do
          ea := ea.set! (r.x+j) idn
          eb := eb.set! (r.y+j) idn
        idn := idn+1
      return (paintLines false ta ea, paintLines true tb eb)
  return (a.map (paint true (ink false false)), b.map (paint true (ink true false)))

inductive Tag where | same | remove | insert
  deriving BEq, Inhabited

structure Row where
  tag : Tag
  x : Nat
  y : Nat
  body : String
  deriving Inhabited

def lineDiff (color : Bool) (a b : Array String) : Array Row := Id.run do
  let mut rows := #[]
  let mut x := 0
  let mut y := 0
  for r in equalRuns a b ++ [⟨a.size,b.size,0⟩] do
    -- If the following unchanged run is repeated in an inserted block, keep
    -- the earlier copy as context rather than interleaving removals and adds.
    let r := if r.len > 0 && x < r.x && y < r.y && sameLength a b r.x y false r.len == r.len
      then {r with y := y} else r
    let da := a.extract x r.x
    let db := b.extract y r.y
    let (ca,cb) := if color then paintChanges da db else (da,db)
    for i in [:da.size] do
      let l := ca[i]! ++ (if da[i]!.endsWith "\n" || da[i]!.endsWith "\r" then "" else "\n")
      rows := rows.push ⟨.remove,x,y,l⟩
      x := x+1
    for i in [:db.size] do
      let l := cb[i]! ++ (if db[i]!.endsWith "\n" || db[i]!.endsWith "\r" then "" else "\n")
      rows := rows.push ⟨.insert,x,y,l⟩
      y := y+1
    for _ in [:r.len] do
      let l := a[x]!
      rows := rows.push ⟨.same,x,y,if l.endsWith "\n" || l.endsWith "\r" then l else l ++ "\n"⟩
      x := x+1
      y := y+1
  return rows

def hunks (rows : Array Row) (ctx : Nat) : List (Nat × Nat) := Id.run do
  let mut rev : List (Nat × Nat) := []
  for i in [:rows.size] do
    if rows[i]!.tag != .same then
      let l := i-ctx
      let h := min rows.size (i+ctx+1)
      rev := match rev with
      | (p,q) :: rs => if l ≤ q then (p,h) :: rs else (l,h) :: rev
      | [] => [(l,h)]
  return rev.reverse

def diff (o : Opts) (src newSrc : String) : String := Id.run do
  if src == newSrc then return ""
  let color := showColor o
  let rows := lineDiff color (withEol src true).toArray (withEol newSrc true).toArray
  let ctx := before o
  let mut out := ""
  for (l,h) in hunks rows (if ctx == 0 then 3 else ctx) do
    let start := rows[l]!
    let last := rows[h-1]!
    let ex := last.x + (if last.tag == .insert then 0 else 1)
    let ey := last.y + (if last.tag == .remove then 0 else 1)
    let hdr := "@@ -" ++ toString start.x ++ "," ++ toString (ex-start.x) ++ " +" ++ toString start.y ++ "," ++ toString (ey-start.y) ++ " @@"
    out := out ++ paint color "34" hdr ++ "\n"
    for i in [l:h] do
      let r := rows[i]!
      let idX := if r.tag == .insert then "" else toString (r.x+1)
      let idY := if r.tag == .remove then "" else toString (r.y+1)
      let code := if r.tag == .same then "2" else ink (r.tag == .insert) false
      let tag := match r.tag with
        | .same => " "
        | .remove => paint color code "-"
        | .insert => paint color code "+"
      out := out ++ paint color code (padRight idX (toString ex).length) ++ " " ++
        paint color code (padRight idY (toString ey).length) ++ "│" ++ tag ++ r.body
  return out

end Ag.RenderDiff
