import Bob.Types
import Bob.Number
namespace Bob.Svg
open Bob.Types Bob.Number

def style (o : Options) : String :=
  "  <style>.svgbob line, .svgbob path, .svgbob circle, .svgbob rect, .svgbob polygon {\n  stroke: " ++
  o.strokeColor ++
  ";\n  stroke-width: " ++
  (showF (parse o.strokeWidth)) ++
  ";\n  stroke-opacity: 1;\n  fill-opacity: 1;\n  stroke-linecap: round;\n  stroke-linejoin: miter;\n}\n\n.svgbob text {\n  white-space: pre;\n  fill: " ++
  o.strokeColor ++
  ";\n  font-family: " ++
  o.fontFamily ++
  ";\n  font-size: " ++
  o.fontSize ++
  "px;\n}\n\n.svgbob rect.backdrop {\n  stroke: none;\n  fill: " ++
  o.background ++
  ";\n}\n\n.svgbob .broken {\n  stroke-dasharray: 8;\n}\n\n.svgbob .filled {\n  fill: " ++
  o.fillColor ++
  ";\n}\n\n.svgbob .bg_filled {\n  fill: " ++
  o.background ++
  ";\n  stroke-width: 1;\n}\n\n.svgbob .nofill {\n  fill: " ++
  o.background ++
  ";\n}\n\n.svgbob .end_marked_arrow {\n  marker-end: url(#arrow);\n}\n\n.svgbob .start_marked_arrow {\n  marker-start: url(#arrow);\n}\n\n.svgbob .end_marked_diamond {\n  marker-end: url(#diamond);\n}\n\n.svgbob .start_marked_diamond {\n  marker-start: url(#diamond);\n}\n\n.svgbob .end_marked_circle {\n  marker-end: url(#circle);\n}\n\n.svgbob .start_marked_circle {\n  marker-start: url(#circle);\n}\n\n.svgbob .end_marked_open_circle {\n  marker-end: url(#open_circle);\n}\n\n.svgbob .start_marked_open_circle {\n  marker-start: url(#open_circle);\n}\n\n.svgbob .end_marked_big_open_circle {\n  marker-end: url(#big_open_circle);\n}\n\n.svgbob .start_marked_big_open_circle {\n  marker-start: url(#big_open_circle);\n}\n\n"

def defsBlock : String := "</style>\n  <defs>\n    <marker id=\"arrow\" viewBox=\"-2 -2 8 8\" refX=\"4\" refY=\"2\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto-start-reverse\">\n      <polygon points=\"0,0 0,4 4,2 0,0\"></polygon>\n    </marker>\n    <marker id=\"diamond\" viewBox=\"-2 -2 8 8\" refX=\"4\" refY=\"2\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto-start-reverse\">\n      <polygon points=\"0,2 2,0 4,2 2,4 0,2\"></polygon>\n    </marker>\n    <marker id=\"circle\" viewBox=\"0 0 8 8\" refX=\"4\" refY=\"4\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto-start-reverse\">\n      <circle cx=\"4\" cy=\"4\" r=\"2\" class=\"filled\"></circle>\n    </marker>\n    <marker id=\"open_circle\" viewBox=\"0 0 8 8\" refX=\"4\" refY=\"4\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto-start-reverse\">\n      <circle cx=\"4\" cy=\"4\" r=\"2\" class=\"bg_filled\"></circle>\n    </marker>\n    <marker id=\"big_open_circle\" viewBox=\"0 0 8 8\" refX=\"4\" refY=\"4\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto-start-reverse\">\n      <circle cx=\"4\" cy=\"4\" r=\"3\" class=\"bg_filled\"></circle>\n    </marker>\n  </defs>\n"

def escapeText (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    out := match c with
      | '&' => out ++ "&amp;"
      | '<' => out ++ "&lt;"
      | '>' => out ++ "&gt;"
      | '"' => out ++ "&quot;"
      | '\'' => out ++ "&#39;"
      | ch => out.push ch
  return out

private def attr (k v : String) : String := " " ++ k ++ "=\"" ++ v ++ "\""

def element (scale : F) (grouped : Bool) (f : Frag) (extra : String := "") : String :=
  let num := showScaled scale
  let atN := fun (k : String) (i : Int) => attr k (num i)
  let pair := fun (p : Pt) => num p.x ++ "," ++ num p.y
  let add := fun (k : String) => if extra.isEmpty then k else k ++ " " ++ extra
  match f with
  | .line a b cls =>
    "<line" ++ atN "x1" a.x ++ atN "y1" a.y ++ atN "x2" b.x ++ atN "y2" b.y ++ attr "class" (add cls) ++ "></line>"
  | .arc a b r l s =>
    "<path" ++ attr "d" ("M " ++ pair a ++ " A " ++ num r ++ "," ++ num r ++ " 0," ++
      (if l then "1" else "0") ++ "," ++ (if s then "1" else "0") ++ " " ++ pair b) ++ attr "class" (add "nofill") ++ "></path>"
  | .poly pts cls =>
    -- The small block on a diagonal uses a 70%-cell face. Its cell
    -- topology uses integer control points; restore the face inset here.
    let compact := match pts with
      | [a,b,c,d] => a.x == b.x && c.x == d.x && a.x == c.x + 6 && a.x % 8 == 7 &&
          a.y == d.y && b.y == c.y && a.y == b.y + 8
      | _ => false
    let coords := if compact then pts.map fun p =>
        let k := if p.x % 8 == 7 then 5*p.x-1 else 5*p.x+1
        showF (timesFraction scale k 5) ++ "," ++ num p.y
      else pts.map pair
    "<polygon" ++ attr "points" (String.intercalate " " coords) ++ attr "class" (add cls) ++ "></polygon>"
  | .circ p r cls =>
    "<circle" ++ atN "cx" p.x ++ atN "cy" p.y ++ atN "r" r ++ attr "class" (add cls) ++ "></circle>"
  | .rect p w h rx cls =>
    "<rect" ++ atN "x" p.x ++ atN "y" p.y ++ attr "width" (showSpan scale p.x w) ++ attr "height" (showSpan scale p.y h) ++ attr "class" (add cls) ++ attr "rx" (if rx == 0 then "0" else num rx) ++ "></rect>"
  | .text p s =>
    "<text" ++ atN "x" p.x ++ atN "y" p.y ++ (if !extra.isEmpty then attr "class" extra ++ ">" else if grouped then ">" else " >") ++ escapeText s ++ "</text>"

def renderGroup (scale : F) (extra : String) : Group → String
  | [] => ""
  | [f] => "  " ++ element scale false f extra ++ "\n"
  | fs => "  <g>\n" ++ String.join (fs.map fun f => "    " ++ element scale true f ++ "\n") ++ "  </g>\n"

def render (o : Options) (w h : Nat) (legend : String) (gs : List (Group × String)) : String :=
  let scale := parse o.scale
  let dims := attr "width" (showScaled scale w) ++ attr "height" (showScaled scale h)
  "<svg xmlns=\"http://www.w3.org/2000/svg\"" ++ dims ++ " class=\"svgbob\">\n" ++
  style o ++ legend ++ defsBlock ++ "  <rect class=\"backdrop\" x=\"0\" y=\"0\"" ++ dims ++ "></rect>\n" ++
  String.join (gs.map (fun (g,cls) => renderGroup scale cls g)) ++ "</svg>"

end Bob.Svg
