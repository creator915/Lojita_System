import Md.Types
import Md.HtmlLex
import Md.HtmlStack
import Md.HtmlBody
namespace Md.HtmlModes
open Md.Types Md.HtmlLex Md.HtmlStack Md.HtmlBody

private def tableWall (t : String) := t == "table" || t == "template" || t == "html"
private def inTableScope (s : Tree) (t : String) := (depthWhere s (· == t) tableWall).isSome
private def clearTo (s : Tree) (p : String → Bool) :=
  trimWhere s (fun t => p t || t == "template") (fun _ => false) false

private def tableDefault (s : Tree) (tok : Tok) : Tree :=
  match tok with
  | .chars v =>
    if isTableParent (current s).tag && v.toList.all space then put s (.txt v)
    else inBody s tok true
  | .start "input" as _ =>
    if (attr as "type").toLower == "hidden" then voidElem s "input" as else inBody s tok true
  | .start "form" as _ =>
    if (current s).tmpl || s.formKey.isSome then s
    else voidElem {s with formKey := some s.serial, serial := s.serial + 1} "form" as
  | .start name _ _ =>
    inBody s tok (!(["style","script","template"].contains name))
  | .close name =>
    if tablePart name || name == "body" || name == "html" || name == "table" then s else inBody s tok true
  | _ => s

private def tableRoute (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  let clear := fun _ : Unit => clearTo s (· == "table")
  match tok with
  | .start "caption" as _ => push (clear ()) "caption" as
  | .start "colgroup" as _ => push (clear ()) "colgroup" as
  | .start "col" _ _ => redo (push (clear ()) "colgroup" []) tok
  | .start t as _ =>
    if sectionTag t then push (clear ()) t as
    else if t == "tr" || cellTag t then redo (push (clear ()) "tbody" []) tok
    else if t == "table" then
      if inTableScope s t then redo (closeNamed s t tableWall) tok else s
    else tableDefault s tok
  | .close "table" => closeNamed s "table" tableWall
  | _ => tableDefault s tok

private def sectionRoute (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  let clear := fun _ : Unit => clearTo s sectionTag
  let leave := fun _ : Unit =>
    if (depthWhere s sectionTag tableWall).isSome then redo (trimWhere s sectionTag tableWall) tok else s
  match tok with
  | .start "tr" as _ => push (clear ()) "tr" as
  | .start t _ _ =>
    if cellTag t then redo (push (clear ()) "tr" []) tok
    else if tablePart t then leave ()
    else tableRoute redo s tok
  | .close t =>
    if sectionTag t then closeNamed s t tableWall
    else if t == "table" then leave () else tableRoute redo s tok
  | _ => tableRoute redo s tok

private def rowRoute (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  let leave := fun _ : Unit => if inTableScope s "tr" then redo (closeNamed s "tr" tableWall) tok else s
  match tok with
  | .start t as _ =>
    if cellTag t then push (clearTo s (· == "tr")) t as
    else if tablePart t then leave () else tableRoute redo s tok
  | .close "tr" => closeNamed s "tr" tableWall
  | .close t =>
    if sectionTag t && inTableScope s t then leave ()
    else if t == "table" then leave () else tableRoute redo s tok
  | _ => tableRoute redo s tok

private def cellRoute (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  let leave := fun _ : Unit =>
    if (depthWhere s cellTag tableWall).isSome then redo (trimWhere s cellTag tableWall) tok else s
  match tok with
  | .start t _ _ => if tablePart t then leave () else inBody s tok
  | .close t =>
    if cellTag t then closeNamed s t tableWall
    else if ["table","tr"].contains t || sectionTag t then
      if inTableScope s t then leave () else s
    else if ["body","caption","col","colgroup","html"].contains t then s else inBody s tok
  | _ => inBody s tok

private def captionRoute (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  let leave := fun _ : Unit =>
    if inTableScope s "caption" then redo (closeNamed s "caption" tableWall) tok else s
  match tok with
  | .start t _ _ => if tablePart t then leave () else inBody s tok
  | .close "caption" => closeNamed s "caption" tableWall
  | .close "table" => leave ()
  | .close t => if t == "body" || t == "html" || tablePart t then s else inBody s tok
  | _ => inBody s tok

private def colsRoute (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  let leave := fun (st : Tree) (t : Tok) => if (current st).tag == "colgroup" then redo (pop st) t else st
  match tok with
  | .start "col" as _ => voidElem s "col" as
  | .start "html" _ _ | .start "template" _ _ | .close "template" => inBody s tok
  | .close "colgroup" => if (current s).tag == "colgroup" then pop s else s
  | .close "col" | .doc _ | .skip => s
  | .chars v =>
    let cs := v.toList
    let st := put s (.txt (String.ofList (cs.takeWhile space)))
    let rest := cs.dropWhile space
    if rest.isEmpty then st else leave st (.chars (String.ofList rest))
  | _ => leave s tok

private def tableSelect (s : Tree) :=
  let fs := (s.stack.dropWhile (fun f => f.tag != "select")).drop 1
  (fs.takeWhile (fun f => f.tag != "template")).any (fun f => f.tag == "table")

private def selectRoute (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  let t := (current s).tag
  let leave := fun _ : Unit => redo (closeNamed s "select" tableWall) tok
  match tok with
  | .chars v => put s (.txt (String.ofList (v.toList.filter fun c => c.toNat != 0)))
  | .start "option" as _ => push (if t == "option" then pop s else s) "option" as
  | .start "optgroup" as _ =>
    let s := if t == "option" then pop s else s
    push (if (current s).tag == "optgroup" then pop s else s) "optgroup" as
  | .close "optgroup" =>
    let q := if t == "option" && s.stack[1]?.any (fun f => f.tag == "optgroup") then pop s else s
    if (current q).tag == "optgroup" then pop q else q
  | .close "option" => if t == "option" then pop s else s
  | .start "select" _ _ | .close "select" => closeNamed s "select" tableWall
  | .start "input" _ _ | .start "textarea" _ _ | .start "keygen" _ _ => leave ()
  | .start "html" _ _ | .start "script" _ _ | .start "template" _ _ | .close "template" => inBody s tok
  | .start tag _ _ =>
    if (tablePart tag || tag == "table") && tableSelect s then leave () else s
  | .close tag =>
    if (tablePart tag || tag == "table") && tableSelect s && inTableScope s tag then leave () else s
  | _ => s

def framesRoute (s : Tree) (tok : Tok) : Tree :=
  match tok with
  | .start "html" _ _ | .start "noframes" _ _ => inBody s tok
  | .chars v => put s (.txt (String.ofList (v.toList.filter space)))
  | .start "frame" as _ => voidElem s "frame" as
  | .start "frameset" as _ => push s "frameset" as
  | .close "frameset" => if (s.stack.drop 1).isEmpty then {s with phase := .afterFrames} else pop s
  | _ => s

private def setZone (s : Tree) (z : Zone) : Tree :=
  match s.stack with | [] => s | f :: fs => {s with stack := {f with zone := z} :: fs}

private def templateRoute (redo : Tree → Tok → Tree) (s : Tree) (tok : Tok) : Tree :=
  match tok with
  | .start t _ _ =>
    if headText t || headVoid t || t == "template" then inBody s tok else
      let z := if sectionTag t || t == "caption" || t == "colgroup" then Zone.table
        else if t == "col" then .cols else if t == "tr" then .section
        else if cellTag t then .row else .body
      redo (setZone s z) tok
  | .close "template" | .chars _ => inBody s tok
  | _ => s

def route : Nat → Tree → Tok → Tree
  | 0, s, _ => s
  | n+1, s, tok =>
    let redo := route n
    match zone s with
    | .body => inBody s tok
    | .table => tableRoute redo s tok
    | .section => sectionRoute redo s tok
    | .row => rowRoute redo s tok
    | .cell => cellRoute redo s tok
    | .caption => captionRoute redo s tok
    | .cols => colsRoute redo s tok
    | .selectBox => selectRoute redo s tok
    | .frames => framesRoute s tok
    | .templateBox => templateRoute redo s tok

private def svgNames : List String := "altGlyph altGlyphDef altGlyphItem animateColor animateMotion animateTransform clipPath feBlend feColorMatrix feComponentTransfer feComposite feConvolveMatrix feDiffuseLighting feDisplacementMap feDistantLight feDropShadow feFlood feFuncA feFuncB feFuncG feFuncR feGaussianBlur feImage feMerge feMergeNode feMorphology feOffset fePointLight feSpecularLighting feSpotLight feTile feTurbulence foreignObject glyphRef linearGradient radialGradient textPath".splitOn " "

private def svgKeys : List String := "attributeName attributeType baseFrequency baseProfile calcMode clipPathUnits diffuseConstant edgeMode filterUnits glyphRef gradientTransform gradientUnits kernelMatrix kernelUnitLength keyPoints keySplines keyTimes lengthAdjust limitingConeAngle markerHeight markerUnits markerWidth maskContentUnits maskUnits numOctaves pathLength patternContentUnits patternTransform patternUnits pointsAtX pointsAtY pointsAtZ preserveAlpha preserveAspectRatio primitiveUnits refX refY repeatCount repeatDur requiredExtensions requiredFeatures specularConstant specularExponent spreadMethod startOffset stdDeviation stitchTiles surfaceScale systemLanguage tableValues targetX targetY textLength viewBox viewTarget xChannelSelector yChannelSelector zoomAndPan".splitOn " "

private def camel (ls : List String) (t : String) := (ls.find? fun e => e.toLower == t).getD t

private def nsAttrs (k : Kind) (as : Attrs) := as.map fun (n,v) =>
  (if k == Kind.svg then camel svgKeys n else if n == "definitionurl" then "definitionURL" else n, v)

private def integrate (f : Frame) (t : String) :=
  if f.kind == Kind.svg then ["foreignObject","desc","title"].contains f.tag
  else if f.kind == .math then
    if f.tag == "annotation-xml" then t == "svg" || ["text/html","application/xhtml+xml"].contains ((attr f.attrs "encoding").toLower)
    else ["mi","mo","mn","ms","mtext"].contains f.tag && t != "mglyph" && t != "malignmark"
  else false

private def breakout (t : String) (as : Attrs) : Bool :=
  (t == "font" && as.any (fun p => ["color","face","size"].contains p.1)) ||
    heading t || ["b","big","blockquote","body","br","center","code","dd","div","dl","dt","em","embed",
      "head","hr","i","img","li","listing","menu","meta","nobr","ol","p","pre","ruby","s","small","span",
      "strong","strike","sub","sup","table","tt","u","ul","var"].contains t

private def breakToHtml (s : Tree) := popN (s.stack.takeWhile fun f => f.kind != .html && !integrate f "").length s

private def nsRoute (s : Tree) (tok : Tok) : Tree := Id.run do
  let p := current s
  let k := p.kind
  match tok with
  | .chars v =>
    if integrate p "" then return route 16 s tok
    return put {s with framesOK := s.framesOK && v.toList.all space} (.txt (String.ofList (v.toList.map nulToRune)))
  | .start t as sc =>
    if integrate p t then return route 16 s tok
    if breakout t as then return route 16 (breakToHtml s) tok
    let n := if k == Kind.svg then camel svgNames t else t
    return if sc then voidElem s n (nsAttrs k as) else push s n (nsAttrs k as) false k
  | .close t =>
    if t == "p" || t == "br" then return route 16 (breakToHtml s) tok
    let loc := distance (fun f => f.kind != .html && f.tag.toLower == t) (fun f => f.kind == .html) s.stack 0
    match loc with | some n => return popN (n+1) s | none => return route 16 s tok
  | _ => return s

def dispatch (s : Tree) (tok : Tok) : Tree :=
  if (current s).kind != .html then nsRoute s tok else
  match tok with
  | .start "svg" as sc => route 16 s (.start "svg" (nsAttrs .svg as) sc)
  | .start "math" as sc => route 16 s (.start "math" (nsAttrs .math as) sc)
  | _ => route 16 s tok

end Md.HtmlModes
