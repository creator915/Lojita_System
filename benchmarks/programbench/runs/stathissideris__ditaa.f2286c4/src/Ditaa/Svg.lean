import Ditaa.Types
namespace Ditaa.Svg
open Ditaa.Types

def decimal (x : Float) : String := Id.run do
  let f := x.toFloat32
  let neg := if f < 0 then "-" else ""
  let a := f.abs.toFloat
  let mut unit := 1
  for i in [:10] do
    let val := (a * unit.toFloat + 0.5).toUInt64.toNat
    if (val.toFloat / unit.toFloat).toFloat32 == f.abs then
      let s := toString (val % unit)
      return neg ++ toString (val / unit) ++ "." ++ String.ofList (List.replicate (i-s.length) '0') ++ s
    unit := unit * 10
  return toString x

def dataAttr (cs : List Cmd) :=
  join (cs.map fun c => c.op ++ join (c.coords.map fun x => decimal x ++ " "))

def header (cfg : Config) (g : Grid) : String :=
  let w := toString (g.width*g.cw)
  let h := toString (g.height*g.ch)
  let quality := if cfg.antialias then "geometricPrecision" else "optimizeSpeed"
  let style := match cfg.font with
  | none => ""
  | some url => "    <style type='text/css'>\n      @font-face {\n        font-family: Custom;\n        src: url('" ++ url ++ "');\n      }\n    </style>\n"
  let bg := if cfg.alpha == 0 then "" else "    <rect x='0' y='0' width='" ++ w ++ "' height='" ++ h ++ "' style='fill: #" ++ cfg.bg ++ "'/>\n"
  "<?xml version='1.0' encoding='UTF-8' standalone='no'?>\n<svg \n    xmlns='http://www.w3.org/2000/svg'\n    width='" ++ w ++ "'\n    height='" ++ h ++ "'\n    shape-rendering='" ++ quality ++ "'\n    version='1.0'>\n  <defs>\n" ++ style ++
  "    <filter id='f2' x='0' y='0' width='200%' height='200%'>\n      <feOffset result='offOut' in='SourceGraphic' dx='5' dy='5' />\n      <feGaussianBlur result='blurOut' in='offOut' stdDeviation='3' />\n      <feBlend in='SourceGraphic' in2='blurOut' mode='normal' />\n    </filter>\n  </defs>\n  <g stroke-width='1' stroke-linecap='square' stroke-linejoin='round'>\n" ++ bg

def label (cfg : Config) (l : Label) : String :=
  let font := if cfg.font.isSome then "Custom" else "Courier"
  let col := if l.white then "#ffffff" else "#000000"
  "    <text x='" ++ toString l.x ++ "' y='" ++ toString l.y ++ "' font-family='" ++ font ++ "' font-size='" ++ toString l.size ++ "' stroke='none' fill='" ++ col ++ "' ><![CDATA[" ++ l.msg ++ "]]></text>\n"

def path (g : Grid) (p : Path) : String :=
  let dash := decimal (g.cw/2).toFloat
  let style := if p.dashed then "stroke-dasharray='" ++ dash ++ "," ++ dash ++ "' stroke-miterlimit='0' stroke-linecap='butt'" else "stroke-linecap='round'"
  "    <path stroke='" ++ p.stroke ++ "' stroke-width='" ++ decimal (g.cw.toFloat/10) ++ "' " ++ style ++ " stroke-linejoin='round' fill='" ++ p.fill ++ "' d='" ++ dataAttr p.cmds ++ "' />\n"

def render (cfg : Config) (d : Drawing) : String :=
  let shadows := join ((d.paths.filter (·.shadow)).map fun p =>
    "    <path stroke='gray' fill='gray' filter='url(#f2)' d='" ++ dataAttr p.cmds ++ "' />\n")
  header cfg d.grid ++ shadows ++ join (d.paths.map (path d.grid)) ++ join (d.labels.map (label cfg)) ++ "  </g>\n</svg>"

end Ditaa.Svg
