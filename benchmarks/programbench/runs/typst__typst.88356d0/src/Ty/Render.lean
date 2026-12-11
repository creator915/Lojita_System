import Ty.Types
import Ty.Lex
import Ty.Collections
import Ty.Numeric
import Ty.Markup
import Ty.Raster
import Ty.Paper
namespace Ty.Render
open Ty.Types
open Ty.Lex
open Ty.Collections

abbrev Reader := String → Result
structure Shape where
  kind : String
  x : Float
  y : Float
  width : Float
  height : Float
  fill : String
  stroke : String := ""
  weight : Float := 1

structure Page where
  width : Float
  height : Float
  margin : Float
  size : Float
  bg : String
  ink : String
  items : List Shape
  lines : List String
  deriving Inhabited

def namedArgs (ev : Reader) (s : String) : Fields := Id.run do
  let .ok (group,_) := readGroup s.toList '(' | return []
  let .ok ts := lex (inner group) false | return []
  let mut fs := []
  for part in parts ts do
    if let key :: ":" :: rhs := part then
      let val := match ev (String.intercalate "" rhs) with
        | .ok v => v
        | .error _ => .str (String.intercalate " " rhs)
      fs := (key,val) :: fs
  return fs

def lengthPt (v : Val) (fallback : Float) (available : Float := 0) : Float :=
  if v.kind == "length" || v.kind == "relative" || v.kind == "ratio" then
    let q := Ty.Numeric.qty v
    q.x + q.y*11 + available*q.z
  else fallback

def inkOf (fs : Fields) (k d : String) :=
  match fs.lookup k with
  | some .nil => "none"
  | some v => if v.kind == "color" then (Ty.Numeric.rgbOf v).hex else d
  | _ => d

def plain : Nat → Val → String
  | 0,_ => ""
  | n+1,v =>
    match v.string with
    | "text" => (v.get "text").string
    | "space" => " "
    | "raw" => (v.get "text").string
    | "sequence" => String.join ((v.get "children").list.map (plain n))
    | "styled" => plain n (v.get "child")
    | "linebreak" | "parbreak" => "\n"
    | "heading" => plain n (v.get "body")
    | _ => if v.kind == "content" then plain n (v.get "body") else v.string

def floatText (v : Float) : String :=
  if v.abs < 0.0000000005 then "0" else
  let n := (v.abs*1000000000).round.toUInt64.toNat
  let fraction := (((toString (1000000000+n%1000000000)).drop 1).dropEndWhile (· == '0')).toString
  (if v < 0 then "-" else "") ++ toString (n/1000000000) ++ (if fraction.isEmpty then "" else "." ++ fraction)

def layout (ev : Reader) (source body : String) : Page := Id.run do
  let settings := fun name => namedArgs ev ((source.splitOn ("#set " ++ name ++ "("))[1]?.getD "")
  let page := settings "page"
  let text := settings "text"
  let size := lengthPt (opt text "size") 11
  let w0 := opt page "width"
  let h0 := opt page "height"
  let paper := (opt page "paper").string
  let mut w := lengthPt w0 (if paper == "us-letter" then 612 else 210*72/25.4)
  let mut h := lengthPt h0 (if paper == "us-letter" then 792 else 297*72/25.4)
  if truth (opt page "flipped") then
    let tmp := w
    w := h
    h := tmp
  let m := lengthPt (opt page "margin") (min w h / 8.4)
  let mut rects := []
  let mut y := m
  let mut lines := []
  for line in body.splitOn "\n" do
    let trim := line.trimAscii.toString
    if trim.isEmpty || trim.startsWith "#set " || trim.startsWith "#let " ||
       trim.startsWith "#show " || trim.startsWith "//" || trim.startsWith "#import " then continue
    let mut drawn := false
    for shape in ["rect","square","circle","ellipse","line"] do
      if let some args := (trim.splitOn ("#" ++ shape ++ "("))[1]? then
        let fs := namedArgs ev args
        let side := lengthPt (opt fs "size") (lengthPt (opt fs "radius") 15 * 2)
        let rw := lengthPt (opt fs "width" (opt fs "length")) (if shape == "rect" then 45 else side) (w-2*m)
        let rh := lengthPt (opt fs "height") (if shape == "line" then 0 else side) (h-2*m)
        let fill := inkOf fs "fill" "none"
        let stroke := inkOf fs "stroke" (if fill == "none" then "#000000" else "")
        rects := {kind := shape, x := m, y, width := rw, height := rh, fill, stroke,
                  weight := lengthPt (opt fs "stroke") 1 : Shape} :: rects
        y := y + rh
        drawn := true
    if !drawn then
      let s := plain 40 (Ty.Markup.parse trim ev)
      if !s.isEmpty then lines := s :: lines
  if h0.string == "auto" then h := y + m + (Float.ofNat lines.length * size * 0.86)
  if w0.string == "auto" then
    let widths := rects.map Shape.width ++ (lines.map fun l => Float.ofNat l.length*size*0.48)
    w := widths.foldl max 0 + 2*m
  return ⟨w,h,m,size,inkOf page "fill" "#ffffff",inkOf text "fill" "#000000",rects.reverse,lines.reverse⟩

def path (r : Shape) : String := Id.run do
  let f := floatText
  let w := f r.width
  let h := f r.height
  let stroke := if r.stroke.isEmpty || r.stroke == "none" then "" else
    " stroke=\"" ++ r.stroke ++ "\" stroke-width=\"" ++ f r.weight ++ "\" stroke-linecap=\"butt\" stroke-linejoin=\"miter\" stroke-miterlimit=\"4\""
  let fill := if r.fill == "none" then "fill=\"none\"" else "fill=\"" ++ r.fill ++ "\" fill-rule=\"nonzero\""
  let trans := if r.x == 0 && r.y == 0 then "" else " transform=\"translate(" ++ f r.x ++ " " ++ f r.y ++ ")\""
  let mut d := "v " ++ h ++ "h " ++ w ++ "v -" ++ h ++ "Z "
  if r.kind == "line" then d := "h " ++ w
  if r.kind == "circle" || r.kind == "ellipse" then
    let x := r.width/2
    let y := r.height/2
    let a := x*0.551784
    let b := y*0.551784
    let curve := fun (ns : List Float) => "c " ++ String.intercalate " " (ns.map f)
    d := "m 0 " ++ f y ++ curve [0,-b,x-a,-y,x,-y] ++ curve [a,0,x,y-b,x,y] ++
         curve [0,b,a-x,y,-x,y] ++ curve [-a,0,-x,b-y,-x,-y]
  return "  <path " ++ fill ++ stroke ++ trans ++ " d=\"M 0 0" ++ d ++ "\"/>\n"

def escapeXML (s : String) := ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"

def svg (p : Page) : String := Id.run do
  let w := floatText p.width
  let h := floatText p.height
  let mut s := "<svg viewBox=\"0 0 " ++ w ++ " " ++ h ++ "\" width=\"" ++ w ++ "pt\" height=\"" ++ h ++ "pt\" xmlns=\"http://www.w3.org/2000/svg\" xmlns:xlink=\"http://www.w3.org/1999/xlink\" xmlns:h5=\"http://www.w3.org/1999/xhtml\">\n"
  if p.bg != "none" then
    s := s ++ path {kind := "rect", x := 0, y := 0, width := p.width, height := p.height, fill := p.bg}
  for r in p.items do s := s ++ path r
  let mut y := p.margin+p.size*0.658
  for line in p.lines do
    s := s ++ "  <text x=\"" ++ floatText p.margin ++ "\" y=\"" ++ floatText y ++ "\" fill=\"" ++ p.ink ++ "\" font-family=\"Libertinus Serif,serif\" font-size=\"" ++ floatText p.size ++ "\">" ++ escapeXML line ++ "</text>\n"
    y := y+p.size*1.86
  return s ++ "</svg>\n"

def raster (p : Page) (ppi : String) : String :=
  let scale := (Ty.Numeric.parseFloat ppi).getD 144 / 72
  let round := fun (v : Float) => (v*scale).round.toUInt64.toNat
  let rects := p.items.map fun r => (round r.x,round r.y,round r.width,round r.height,r.fill)
  Ty.Raster.png (round p.width) (round p.height) p.bg rects p.lines (round p.margin) (round p.size)

def paper (pages : List Page) (standard : String) : String :=
  let p := pages.headD default
  Ty.Paper.pdf p.width p.height p.margin p.size p.bg
    (pages.map fun page => (page.lines,page.items.map fun r => (r.x,r.y,r.width,r.height,r.fill))) standard


end Ty.Render
