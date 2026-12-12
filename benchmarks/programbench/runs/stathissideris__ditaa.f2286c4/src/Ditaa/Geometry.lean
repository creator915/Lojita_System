import Ditaa.Types
import Ditaa.Trace
import Ditaa.Text
namespace Ditaa.Geometry
open Ditaa.Types Ditaa.Trace

def cmd (op : String) (p : Pt) : Cmd := ⟨op,[p.x.toFloat,p.y.toFloat]⟩
def close : Cmd := ⟨"z",[]⟩
def move (x y : Float) : Cmd := ⟨"M",[x,y]⟩
def line (x y : Float) : Cmd := ⟨"L",[x,y]⟩
def curve (a b c d e f : Float) : Cmd := ⟨"C",[a,b,c,d,e,f]⟩

def center (g : Grid) (p : Pt) : Pt := ⟨g.cx p.x, g.cy p.y⟩
def port (g : Grid) (p ctr : Pt) (d : Nat) : Pt :=
  match d with
  | 0 => ⟨(p.x+1)*g.cw,ctr.y⟩
  | 1 => ⟨ctr.x,(p.y+1)*g.ch⟩
  | 2 => ⟨p.x*g.cw,ctr.y⟩
  | _ => ⟨ctr.x,p.y*g.ch⟩

def arrow (g : Grid) (p : Pt) : Path :=
  let l := p.x * g.cw
  let t := p.y * g.ch
  let b := t + g.ch
  let r := l + g.cw
  let x := g.cx p.x
  let y := g.cy p.y
  let ps : List Pt := match atP g p with
    | '<' => [⟨r,t⟩,⟨l,y⟩,⟨r,b⟩]
    | '>' => [⟨l,t⟩,⟨r,y⟩,⟨l,b⟩]
    | '^' => [⟨x,t⟩,⟨l,b⟩,⟨r,b⟩]
    | _ => [⟨l,t⟩,⟨x,b⟩,⟨r,t⟩]
  {cmds := cmd "M" (ps.headD default) :: ps.tail.map (cmd "L") ++ [close], stroke := "none", fill := "#000000"}

def ellipse (x y w h : Float) (side : Bool) : List Cmd :=
  let k := if side then 0.5522847498307936 else 0.5522847175598145
  let kx := if side then w*k else (w*k).toFloat32.toFloat
  let ky := if side then h*k else (h*k).toFloat32.toFloat
  let a := curve (x+kx) (y-h) (x+w) (y-ky) (x+w) y
  let b := curve (x+w) (y+ky) (x+kx) (y+h) x (y+h)
  let c := curve (x-kx) (y+h) (x-w) (y+ky) (x-w) y
  let d := curve (x-w) (y-ky) (x-kx) (y-h) x (y-h)
  if side then [move (x+w) y,b,c,d,a,close] else [move x (y-h),a,b,c,d,close]

def marker (g : Grid) (p : Pt) : Path :=
  let c := center g p
  let r := g.ch.toFloat / 4
  {cmds := ellipse c.x.toFloat c.y.toFloat r r true, fill := "#ffffff"}

def special (cfg : Config) (g : Grid) (ps : List Pt) (tag : String) : List Cmd :=
  let x := ps.foldl (fun n p => min n p.x) (g.width*g.cw)
  let y := ps.foldl (fun n p => min n p.y) (g.height*g.ch)
  let w := ps.foldl (fun n p => max n p.x) 0 - x
  let h := ps.foldl (fun n p => max n p.y) 0 - y
  let l := x.toFloat
  let t := y.toFloat
  let r := (x+w).toFloat
  let b := (y+h).toFloat
  let cx := l + w.toFloat/2
  let cy := t + h.toFloat/2
  let dx := (w/6).toFloat
  let dy := (h/8).toFloat
  let slope := if cfg.fixed then h.toFloat / 8 else g.cw.toFloat / 2
  match tag with
  | "d" => [move l t,line r t,line r b,⟨"Q",[cx+dx,b-dy,cx,b]⟩,⟨"Q",[cx-dx,b+dy,l,b]⟩,close]
  | "s" =>
    let a := (g.ch/2).toFloat
    let e := g.cw.toFloat
    [move l t,curve (l+dx) (t+a) (r-dx) (t+a) r t,curve (r-dx) (t-a) (l+dx) (t-a) l t,
     move l t,line l b,curve (l+dx) (b+e) (r-dx) (b+e) r b,line r t]
  | "c" => [move l cy,line cx t,line r cy,line cx b,close]
  | "o" => ellipse cx cy (w.toFloat/2) (h.toFloat/2) false
  | "tr" => [move (l+slope) t,line (r-slope) t,line (r+slope) b,line (l-slope) b,close]
  | "mo" => [move (l-slope) t,line (r+slope) t,line (r-slope) b,line (l+slope) b,close]
  | "io" => [move (l+slope) t,line (r+slope) t,line (r-slope) b,line (l-slope) b,close]
  | _ => []

def attached (g : Grid) (p : Pt) (d : Nat) : Option Pt :=
  let adj := step p d
  if isArrow g adj || (atP g adj == '*' && isLine g adj) then some (center g adj) else none

def single (g : Grid) (p : Pt) : List Cmd :=
  let d := if atP g p == '|' then 1 else 0
  let c := center g p
  let a := (attached g p (d+2)).getD (port g p c (d+2))
  let z := port g p c d
  let b := (attached g p d).getD (if d == 0 then ⟨z.x-1,z.y⟩ else ⟨z.x,z.y-1⟩)
  [cmd "M" a, cmd "L" b]

def adjust (g : Grid) (others : List Chain) (cw : Bool) (p prev next : Pt) : Pt := Id.run do
  let mut r := center g p
  let sep := g.cw/5
  for (a,b) in [(prev,next),(next,prev)] do
    if others.any (fun t => t.cells.contains p && t.cells.contains (step p (dir p a))) then
      let towards := if (a == next) == cw then 1 else 3
      r := match (dir p a + towards)%4 with
        | 0 => {r with x := r.x+sep}
        | 1 => {r with y := r.y+sep}
        | 2 => {r with x := r.x-sep}
        | _ => {r with y := r.y-sep}
  return r

structure Vertex where
  pos : Pt
  entry : Pt
  exitPt : Pt
  rounded : Bool

def polygon (cfg : Config) (g : Grid) (cs : List Chain) (c : Chain) (tag : String) : List Cmd := Id.run do
  let ps := (corners c).toArray
  if ps.size == 1 then return single g (ps[0]?.getD default)
  let others := if cfg.separate && c.closed then cs.filter fun t => t.closed && t.cells != c.cells else []
  let mut vs : Array Vertex := #[]
  for p in ps, i in [:ps.size] do
    let prev := ps[(i+ps.size-1)%ps.size]?.getD p
    let next := ps[(i+1)%ps.size]?.getD p
    let mut ctr := center g p
    let endpoint := !c.closed && (i == 0 || i+1 == ps.size)
    if endpoint then
      let d := dir p (if i == 0 then next else prev)
      ctr := (attached g p ((d+2)%4)).getD ctr
    else if !others.isEmpty then ctr := adjust g others (area2 c.cells > 0) p prev next
    let rounded := !endpoint && (cfg.rounded || "/\\".toList.contains (atP g p))
    let a := if rounded then port g p ctr (dir p prev) else ctr
    let b := if rounded then port g p ctr (dir p next) else ctr
    vs := vs.push ⟨ctr,a,b,rounded⟩
  if tag != "" && c.closed && ps.size == 4 then return special cfg g (vs.toList.map (·.pos)) tag
  let mut out := #[]
  for v in vs, i in [:vs.size] do
    out := out.push (cmd (if i == 0 then "M" else "L") v.entry)
    if v.rounded then
      out := out.push ⟨"Q",[v.pos.x.toFloat,v.pos.y.toFloat,v.exitPt.x.toFloat,v.exitPt.y.toFloat]⟩
      if i != 0 then
        if let some n := vs[(i+1)%vs.size]? then out := out.push (cmd "L" n.entry)
  if c.closed then out := out.push close
  return out.toList

def pathFor (cfg : Config) (g : Grid) (cs : List Chain) (ms : List Text.Mark) (c : Chain) : List Path :=
  let m := if c.closed then Text.markFor cs ms c else default
  let cmds := polygon cfg g cs c m.tag
  let storage := m.tag == "s"
  let fill := if c.dashed || !c.closed then "none" else if m.color != "" then m.color else if storage then "#ffffff" else "white"
  let shadow := cfg.shadows && c.closed && !c.dashed
  let first : Path := {cmds,fill,shadow,dashed := c.dashed}
  if storage then [{first with stroke := "white"},{cmds,dashed := c.dashed}] else [first]

def drawing (cfg : Config) (g : Grid) : Drawing :=
  let ps := points g
  let cs := chains g
  let ms := Text.markup g
  let paths := pathFor cfg g cs ms
  let isStore := fun c => c.closed && (Text.markFor cs ms c).tag == "s"
  let (direct,edges) := cs.partition (fun c => c.closed || (corners c).length > 2)
  let (storage,regular) := direct.partition isStore
  let ordered := storage ++ regular.mergeSort (fun a b => (area2 a.cells).natAbs >= (area2 b.cells).natAbs)
  let markers := (ps.filter (fun p => atP g p == '*' && isLine g p))
  let cap := bucketSize markers.length
  let arrows := (ps.filter (isArrow g)).map (arrow g)
  let dots := (markers.mergeSort (fun a b => rank cap a <= rank cap b)).map (marker g)
  let (singles,wires) := edges.partition (fun c => c.cells.length == 1)
  ⟨g, ordered.flatMap paths ++ arrows ++ (singles ++ wires).flatMap paths ++ dots, Text.labels g cs ms⟩

end Ditaa.Geometry
