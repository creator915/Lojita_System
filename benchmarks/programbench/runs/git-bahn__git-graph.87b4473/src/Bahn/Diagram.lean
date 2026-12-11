import Bahn.Types
import Bahn.Graph
import Bahn.Format
namespace Bahn.Diagram
open Bahn.Types Bahn.Graph

-- Four direction bits in clockwise order (up, right, down, left) make
-- superposition a union. The other cells are commit and arrow markers.
structure Cell where
  mask : Nat := 0
  color : Nat := 0
  priority : Nat := 0
  deriving Inhabited

def symbols (s : String) : Array Char :=
  let a := if s == "ascii" || s == "a" then " |-'||.|-'-+.|++*o<>"
    else if s == "double" || s == "d" then " ║═╚║║╔╠═╝═╩╗╣╦╬●○<>"
    else if s == "bold" || s == "b" then " ┃━┗┃┃┏┣━┛━┻┓┫┳╋●○<>"
    else if s == "round" || s == "r" then " │─╰││╭├─╯─┴╮┤┬┼●○<>"
    else " │─└││┌├─┘─┴┐┤┬┼●○<>"
  a.toList.toArray

def rotate (n : Nat) : Nat :=
  if n < 16 then (n%4)*4 + n/4 else if n == 18 then 19 else if n == 19 then 18 else n

structure Route where
  start : Nat
  stop : Nat
  x : Nat
  x' : Nat
  bend : Nat
  shift : Bool
  color : Nat
  group : Nat
  merge : Bool
  deriving Inhabited

-- Primary edges switch columns just before the parent, secondary
-- edges immediately after the merge. A connector gets its own line
-- only when the intervening commit would obscure it.
def routes (g : Layout) (sparse : Bool) : Array Route := Id.run do
  let cs := g.history.commits
  let mut rs := #[]
  for i in [:cs.size] do
    let c := cs[i]!
    let a := lane g i
    for k in [:min 2 c.parents.length] do
      let parent := g.index.getD c.parents[k]! cs.size
      let l := if parent < cs.size then lane g parent else a
      let x := 2*a.col
      let x' := 2*l.col
      let bend := if k == 0 then parent-1 else i
      let obstacle := 2*(lane g bend).col
      let shift := x != x' && (if k == 0 then
        min x x' <= obstacle && obstacle <= max x x' else sparse)
      let color := if k == 0 then a.color else l.color
      let group := if k == 0 then a.group else l.group
      rs := rs.push ⟨i,parent,x,x',bend,shift,color,group,k != 0⟩
  return rs

abbrev Canvas := Array Cell

def mark (a : Canvas) (i mask color prio : Nat) : Canvas :=
  match a[i]? with
  | none => a
  | some c =>
    let m := if mask >= 16 then mask else if c.mask >= 16 then c.mask else c.mask ||| mask
    a.setIfInBounds i { mask := m, color := if prio > c.priority then color else c.color, priority := max prio c.priority }

def vertical (a : Canvas) (w x y upto color prio : Nat) : Canvas := Id.run do
  let mut b := a
  for j in [y:upto] do b := mark b (w*j+x) 5 color prio
  return b

def draw (g : Layout) (rs : Array Route) (ys : Array Nat) (height : Nat) : Canvas := Id.run do
  let w := g.width*2-1
  let mut a := Array.replicate (w*height) ({} : Cell)
  let level := rs.foldl (fun n r => max n (r.group+1)) 1
  for r in rs do
    let prio := level - r.group
    let top := ys[r.start]!
    let bot := ys[r.stop]!
    let x := r.x
    let u := r.x'
    let col := r.color
    if x == u then
      a := vertical a w x (top+1) bot col prio
    else
      let y := ys[r.bend]! + (if r.shift then 1 else 0)
      a := vertical a w x (top+1) y col prio
      a := vertical a w u (y+1) bot col prio
      let row := y*w
      let right := x < u
      a := mark a (row+x) (if right then 3 else 9) col prio
      a := mark a (row+u) (if right then 12 else 6) col prio
      for j in [min x u + 1:max x u] do
        let arrow := r.merge && (if right then j == x+1 else j+1 == x)
        let mask := if arrow then (if right then 18 else 19) else 10
        a := mark a (row+j) mask col (if arrow then level+1 else prio)
  for i in [:g.history.commits.size] do
    let l := lane g i
    let code := if g.history.commits[i]!.parents.length > 1 then 17 else 16
    a := mark a (ys[i]!*w + l.col*2) code l.color (level+2)
  return a

def render (g : Layout) (o : Opts) (wrap : Wrap) (colors : Bool) (now : Int) (pid : Nat) : Output := Id.run do
  let n := g.history.commits.size
  let rs := routes g o.sparse
  let mut extra := Array.replicate n false
  for r in rs do
    if r.shift then extra := extra.set! r.bend true
  let mut ys := #[]
  let mut lines := #[]
  let mut rowStart := 0
  for i in [:n] do
    ys := ys.push rowStart
    let chunk := Bahn.Format.formatLines g o wrap colors now i
    for line in chunk do lines := lines.push line
    if extra[i]! && chunk.length < 2 then lines := lines.push ""
    rowStart := rowStart + max (if extra[i]! then 2 else 1) chunk.length
  let height := lines.size
  ys := ys.push height
  if n > 0 && ys[n-1]! >= height then
    let atLine := if ys[n-1]! > height && (ys.toList.take n).all (· != height) then "947:26" else "952:18"
    return failure ("\nthread 'main' (" ++ toString pid ++ ") panicked at src/print/unicode.rs:" ++ atLine ++ ":\nindex out of bounds: the len is " ++
      toString height ++ " but the index is " ++ toString height ++
      "\nnote: run with `RUST_BACKTRACE=1` environment variable to display a backtrace") 101
  let a := draw g rs ys height
  let glyphs := symbols o.style
  let w := g.width*2-1
  let mut result := ""
  for j in [:height] do
    let row := if o.reverse then height-1-j else j
    result := result.push ' '
    for k in [:w] do
      let i := row*w + (if o.reverse then w-1-k else k)
      let cell := a[i]!
      let mask := if o.reverse then rotate cell.mask else cell.mask
      result := result ++ ink (colors && mask != 0) cell.color (String.singleton glyphs[mask]!)
    result := result ++ "  " ++ lines[row]! ++ "\n"
  return {out := result}

end Bahn.Diagram
