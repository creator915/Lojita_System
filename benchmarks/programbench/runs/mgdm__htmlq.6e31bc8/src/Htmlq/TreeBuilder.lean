import Htmlq.Types
import Htmlq.Tokenizer
namespace Htmlq.TreeBuilder

open Htmlq.Types Htmlq.Tokenizer

inductive Phase where
  | initial | beforeHtml | beforeHead | inHead | afterHead | body | afterBody | afterHtml
  | frameset | afterFrameset | afterFramesetHtml
  deriving Inhabited, BEq

structure State where
  doc : Doc := emptyDoc
  stack : List Nat := []
  phase : Phase := .initial
  htmlId : Nat := 0
  headId : Nat := 0
  bodyId : Nat := 0
  formId : Option Nat := none
  formatting : List (Option Nat) := []
  templateModes : List String := []
  contextual : Bool := false
  maybeP : Bool := false
  discarded : Bool := false
  foster : Bool := false
  skipLF : Bool := false
  quirks : Bool := true
  framesetOk : Bool := true
  deriving Inhabited

def tableParent (n : Node) :=
  n.ns == "html" && ["table","tbody","thead","tfoot","tr"].contains n.tag

def mathPoint (n : Node) := n.ns == "mathml" && ["mi","mo","mn","ms","mtext"].contains n.tag

def integration (n : Node) :=
  n.ns == "svg" && ["foreignObject","title","desc"].contains n.tag

def scopeBarrier (n : Node) : Bool :=
  (n.ns == "html" && ["applet","caption","html","table","td","th","marquee","object","template"].contains n.tag) ||
  (n.ns == "svg" && ["foreignObject","desc","title"].contains n.tag) ||
  mathPoint n || (n.ns == "mathml" && n.tag == "annotation-xml")

def special (n : Node) :=
  scopeBarrier n || (n.ns == "html" && ("address area article aside base basefont bgsound blockquote body br button center col colgroup dd details dir div dl dt embed fieldset figcaption figure footer form frame frameset h1 h2 h3 h4 h5 h6 head header hgroup hr iframe img input keygen li link listing main menu meta nav noembed noframes noscript ol p param plaintext pre script section select source style summary tbody textarea tfoot thead title tr track ul wbr xmp".splitOn " ").contains n.tag)

def isTag (n : Node) (tag : String) := n.ns == "html" && n.tag == tag

private def svgTags := ("altGlyph altGlyphDef altGlyphItem animateColor animateMotion animateTransform clipPath feBlend feColorMatrix feComponentTransfer feComposite feConvolveMatrix feDiffuseLighting feDisplacementMap feDistantLight feDropShadow feFlood feFuncA feFuncB feFuncG feFuncR feGaussianBlur feImage feMerge feMergeNode feMorphology feOffset fePointLight feSpecularLighting feSpotLight feTile feTurbulence foreignObject glyphRef linearGradient radialGradient textPath".splitOn " ").map (fun (x : String) => (lower x,x))
private def svgAttrs := ("attributeName attributeType baseFrequency baseProfile calcMode clipPathUnits diffuseConstant edgeMode filterUnits glyphRef gradientTransform gradientUnits kernelMatrix kernelUnitLength keyPoints keySplines keyTimes lengthAdjust limitingConeAngle markerHeight markerUnits markerWidth maskContentUnits maskUnits numOctaves pathLength patternContentUnits patternTransform patternUnits pointsAtX pointsAtY pointsAtZ preserveAlpha preserveAspectRatio primitiveUnits refX refY repeatCount repeatDur requiredExtensions requiredFeatures specularConstant specularExponent spreadMethod startOffset stdDeviation stitchTiles surfaceScale systemLanguage tableValues targetX targetY textLength viewBox viewTarget xChannelSelector yChannelSelector zoomAndPan".splitOn " ").map (fun (x : String) => (lower x,x))

def adjustForeign (ns tag : String) (as : Attrs) : String × Attrs :=
  if ns == "svg" then
    let lookup := fun (ps : Attrs) (x : String) => ((ps.find? (fun kv => kv.1 == x)).map Prod.snd).getD x
    (lookup svgTags tag, as.map fun (k,v) => (lookup svgAttrs k,v))
  else (tag, as.map fun (k,v) => ((if k == "definitionurl" then "definitionURL" else k),v))


def State.top (s : State) := s.stack.headD 0
def State.atId (s : State) (id : Nat) := node s.doc id
def State.current (s : State) := s.atId s.top
def State.here (s : State) (tag : String) := isTag s.current tag
def State.rawTag (s : State) : String :=
  let n := s.current
  if n.ns == "html" && ["title","textarea","style","xmp","iframe","noembed","noframes","noscript","script","plaintext"].contains n.tag then n.tag else ""

def State.pop (s : State) : State := { s with stack := s.stack.drop 1 }
def State.popThrough (s : State) (id : Nat) : State :=
  match s.stack.dropWhile (· != id) with
  | [] => s
  | _::rest => {s with stack := rest}

def State.findScoped (s : State) (tags : List String) (barrier : Node → Bool := scopeBarrier) : Option Nat :=
  let rec find : List Nat → Option Nat
    | [] => none
    | i::is =>
      let n := s.atId i
      if n.ns == "html" && tags.contains n.tag then some i
      else if barrier n then none else find is
  find s.stack

def State.closeScoped (s : State) (tags : List String) (barrier : Node → Bool := scopeBarrier) : State :=
  match s.findScoped tags barrier with
  | none => s
  | some i => s.popThrough i

def State.closeP (s : State) : State :=
  if !s.maybeP then s else
    match s.findScoped ["p"] (fun n => scopeBarrier n || isTag n "button") with
    | some i => s.popThrough i
    | none => {s with maybeP := s.stack.any fun i => isTag (s.atId i) "p"}

def State.atPhase (s : State) (p : Phase) : State := {s with phase := p}

def State.placeAt (s : State) (target : Nat) : Nat × Option Nat :=
  if !s.foster || !tableParent (s.atId target) then (target,none) else
    match s.stack.find? (fun i => let n := s.atId i; isTag n "table" || isTag n "template") with
    | some i => if isTag (s.atId i) "template" then (i,none) else ((s.atId i).parent,some i)
    | none => (s.htmlId,none)

def State.place (s : State) := s.placeAt s.top

def State.addAt (s : State) (p : Nat) (before : Option Nat) (n : Node) : State :=
  let id := s.doc.size
  let d := s.doc.modify p fun parent =>
    let kids := match before with
      | none => parent.children.push id
      | some b => if parent.children.back? == some b then (parent.children.pop.push id).push b
        else (parent.children.toList.flatMap fun i => if i == b then [id,i] else [i]).toArray
    {parent with children := kids}
  {s with doc := d.push {n with parent := p}}

def State.element (s : State) (tag : String) (as : Attrs := []) (push : Bool := true) (ns : String := "html") : State :=
  let (p,b) := s.place
  let id := s.doc.size
  let s := s.addAt p b {kind := .element, tag := tag, attrs := as, ns := ns}
  if push then {s with stack := id::s.stack, maybeP := s.maybeP || (ns == "html" && tag == "p"), contextual := s.contextual ||
    (ns == "html" && ["select","table","template"].contains tag)} else s

def State.foreignElement (s : State) (ns tag : String) (as : Attrs) (sc : Bool) : State :=
  let (t,a) := adjustForeign ns tag as
  s.element t a (!sc) ns

def State.text (s : State) (v : String) : State :=
  if v.isEmpty then s else
    let (p,b) := s.place
    let kids := (s.atId p).children
    let prev := match b with
      | none => kids.back?
      | some id => if kids.back? == some id then kids.pop.back?
        else (kids.toList.takeWhile (· != id)).getLast?
    match prev with
    | some i =>
      if (s.atId i).kind == .text then
        {s with doc := s.doc.modify i (fun n => {n with data := n.data ++ v})}
      else s.addAt p b {kind := .text, data := v}
    | none => s.addAt p b {kind := .text, data := v}

def State.commentAt (s : State) (p : Nat) (v : String) : State :=
  s.addAt p none {kind := .comment, data := v}

def State.mergeAttrs (s : State) (id : Nat) (as : Attrs) : State :=
  {s with doc := s.doc.modify id fun n =>
    {n with attrs := n.attrs ++ as.filter (fun kv => (attr? n kv.1).isNone)}}

def State.htmlOpen (s : State) (as : Attrs := []) : State :=
  let id := s.doc.size
  {s.element "html" as with htmlId := id, phase := .beforeHead}

def State.headOpen (s : State) (as : Attrs := []) : State :=
  let id := s.doc.size
  {s.element "head" as with headId := id, phase := .inHead}

def State.bodyOpen (s : State) (as : Attrs := []) : State :=
  let id := s.doc.size
  {s.element "body" as with bodyId := id, phase := .body}

def State.marker (s : State) : State := {s with formatting := none::s.formatting}
def State.clearMarker (s : State) : State :=
  {s with formatting := (s.formatting.dropWhile Option.isSome).drop 1}

def State.active (s : State) (tag : String) : Option Nat :=
  ((s.formatting.takeWhile Option.isSome).filterMap id).find? fun i => isTag (s.atId i) tag

def State.reconstruct (s : State) : State :=
  let gap := s.formatting.takeWhile fun
    | none => false
    | some i => !s.stack.contains i
  let s := {s with formatting := s.formatting.drop gap.length}
  gap.reverse.foldl (fun (st : State) x =>
    match x with
    | none => st
    | some i =>
      let n := st.atId i
      let id := st.doc.size
      {st.element n.tag n.attrs with formatting := (some id)::st.formatting}) s

end Htmlq.TreeBuilder



