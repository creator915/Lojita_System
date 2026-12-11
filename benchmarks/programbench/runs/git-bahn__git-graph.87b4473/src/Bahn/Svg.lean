import Bahn.Types
import Bahn.Graph
namespace Bahn.Svg
open Bahn.Types Bahn.Graph

def quot (s : String) :=
  (((s.replace "&" "&amp;").replace "\"" "&quot;").replace "<" "&lt;").replace ">" "&gt;"

def coord (i : Nat) : Nat := (i+1)*15

def line (x y y' : Nat) (color : String) (width : Nat := 1) : String :=
  s!"<line stroke=\"{quot color}\" stroke-width=\"{width}\" x1=\"{x}\" x2=\"{x}\" y1=\"{y}\" y2=\"{y'}\"/>\n"

def half (n : Nat) := toString (n/2) ++ (if n%2 == 0 then "" else ".5")

def path (x y u v : Nat) (merge : Bool) (color : String) : String :=
  let top := if merge then y else v-15
  let bot := top+15
  let xm := half (x+u)
  let ym := half (top+bot)
  let d := s!"M{x},{y} L{x},{top} Q{x},{ym},{xm},{ym} Q{u},{ym},{u},{bot} L{u},{v}"
  s!"<path d=\"{d}\" fill=\"none\" stroke=\"{quot color}\" stroke-width=\"1\"/>\n"

def circle (x y : Nat) (merge : Bool) (color : String) : String :=
  let fill := if merge then "white" else quot color
  s!"<circle cx=\"{x}\" cy=\"{y}\" fill=\"{fill}\" r=\"4\" stroke=\"{quot color}\" stroke-width=\"1\"/>\n"

def render (g : Layout) (debug : Bool) : String := Id.run do
  let cs := g.history.commits
  let h := coord (cs.size+1)
  let w := coord g.width
  let header := s!"<svg height=\"{h}\" viewBox=\"0 0 {w} {h}\" width=\"{w}\" xmlns=\"http://www.w3.org/2000/svg\""
  if cs.isEmpty then return header ++ "/>\n"
  let mut out := header ++ ">\n"
  if debug then
    for l in g.lanes do
      if let (some a,some b) := (l.start,l.finish) then
        out := out ++ line (coord l.col) (coord a) (coord b) "cyan" 5
  for i in [:cs.size] do
    let c := cs[i]!
    let l := lane g i
    let x := coord l.col
    let y := coord i
    for j in [:min 2 c.parents.length] do
      let p := g.index.getD c.parents[j]! cs.size
      let parent := if p < cs.size then lane g p else l
      let u := coord parent.col
      let v := coord p
      if x == u then out := out ++ line x y v l.svgColor
      else out := out ++ path x y u v (j > 0) (if j > 0 then parent.svgColor else l.svgColor)
    out := out ++ circle x y (c.parents.length > 1) l.svgColor
  return out ++ "</svg>\n"

end Bahn.Svg
