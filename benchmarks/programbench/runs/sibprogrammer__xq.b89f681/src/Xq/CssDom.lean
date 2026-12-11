import Xq.Types
namespace Xq.CssDom

open Xq.Types

def spaces (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\x0c' || c == '\r'

def normData (s : String) : String :=
  ((s.replace "\r\n" "\n").replace "\r" "\n").replace (String.singleton (Char.ofNat 0)) "�"

def emptyTag (s : String) : Tok := { kind := .start, name := s }
def leaf (t : Tok) := Node.mk t []

def voidName (s : String) : Bool :=
  ["area","base","basefont","bgsound","br","col","embed","frame","hr","img","input",
   "keygen","link","meta","param","source","track","wbr"].contains s

def rcdata (s : String) := ["title","textarea"].contains s
def rawTag (s : String) :=
  rcdata s || ["script","style","iframe","noembed","noframes","noscript","plaintext","xmp"].contains s

def normAttrs (as : Attrs) : Attrs := as.map fun (k,v) => (k.toLower, normData v)

def mergeAttrs (base extra : Attrs) : Attrs :=
  base ++ extra.filter fun (k,_) => !(base.any fun (k',_) => k == k')

structure Frame where
  t : Tok
  rev : List Node := []
  foster : Bool := false
  styleId : Nat := 0
  deriving Inhabited

abbrev Stack := List Frame

def frameNode (f : Frame) := Node.mk f.t f.rev.reverse

def addRev (n : Node) : List Node → List Node
  | (.mk u cs) :: rest =>
    if n.kind == .txt && u.kind == .txt then
      .mk {u with value := u.value ++ n.value, raw := ""} cs :: rest
    else n :: .mk u cs :: rest
  | [] => [n]

def add (s : Stack) (n : Node) : Stack :=
  match s with
  | [] => []
  | f :: fs => {f with rev := addRev n f.rev} :: fs

def txt (v : String) : Node := leaf {kind := .txt, value := v}
def top (s : Stack) := (s.headD default).t.name

def fosterAdd (n : Node) : Stack → Stack
  | [] => []
  | f :: fs =>
    if f.t.name == "table" && !fs.isEmpty then f :: add fs n
    else f :: fosterAdd n fs

def pop (s : Stack) : Stack :=
  match s with
  | f :: p :: fs =>
    if f.foster then fosterAdd (frameNode f) (p :: fs) else add (p :: fs) (frameNode f)
  | _ => s

def popN : Nat → Stack → Stack
  | 0, s => s
  | k+1, s => popN k (pop s)

def finish (s : Stack) : Node := frameNode ((popN s.length s).headD default)

def closeIn (s : Stack) (names : List String) (barriers : List String := []) : Stack :=
  match s.findIdx? (fun f => names.contains f.t.name || barriers.contains f.t.name) with
  | none => s
  | some i => if s[i]?.any (fun (f : Frame) => names.contains f.t.name) then popN (i+1) s else s

def upto (s : Stack) (names : List String) : Stack :=
  match s.findIdx? (fun f => names.contains f.t.name) with
  | some i => popN i s
  | none => s

def has (s : Stack) (name : String) := s.any fun f => f.t.name == name

def insertTag (s : Stack) (t : Tok) (isVoid : Bool := false) (foster : Bool := false) : Stack :=
  let t := {t with kind := .start, raw := "", single := isVoid}
  if isVoid then
    if foster then fosterAdd (leaf t) s else add s (leaf t)
  else {t := t, foster := foster} :: s

def foreignHere (s : Stack) :=
  match s.find? (fun f => ["svg","math","foreignobject","annotation-xml","desc","title","html","body","head"].contains f.t.name) with
  | some f => f.t.name == "svg" || f.t.name == "math"
  | none => false

def rawHere (s : Stack) := rawTag (top s) && !foreignHere s && !foreignHere (s.drop 1)

def scopeWalls := ["table","td","th","html","template","object","applet","marquee","caption"]
def closeP (s : Stack) := closeIn s ["p"] ("button" :: scopeWalls)
def headings := ["h1","h2","h3","h4","h5","h6"]
def closesP (n : String) :=
  ["address","article","aside","blockquote","center","details","dialog","dir","div","dl","dd","dt",
   "fieldset","figcaption","figure","footer","form","header","hgroup","hr","li","listing","main",
   "menu","nav","ol","p","plaintext","pre","search","section","summary","table","ul","xmp"].contains n ||
   headings.contains n

def sections := ["tbody","thead","tfoot"]
def cellTags := ["td","th"]
def tableTags := ["caption","col","colgroup","tbody","thead","tfoot","tr","td","th"]
def fosterTop (s : Stack) := (["table","tr"] ++ sections).contains (top s)
def tableOutsideCell (s : Stack) :=
  match s.find? (fun f => ["table","td","th","caption","template"].contains f.t.name) with
  | some f => f.t.name == "table"
  | none => false

def tableTag (s : Stack) (t : Tok) : Stack := Id.run do
  if !has s "table" then return s
  let n := t.name
  if sections.contains n || n == "caption" || n == "colgroup" then
    return insertTag (upto s ["table"]) t
  if n == "col" then
    let u := upto s ["colgroup","table"]
    let u := if top u == "table" then insertTag u (emptyTag "colgroup") else u
    return insertTag u t true
  let parents := if n == "tr" then "table" :: sections else "tr" :: "table" :: sections
  let u := upto s parents
  let u := if top u == "table" then insertTag u (emptyTag "tbody") else u
  let u := if cellTags.contains n && top u != "tr" then insertTag u (emptyTag "tr") else u
  return insertTag u t

def ordinaryStart (s : Stack) (t : Tok) : Stack := Id.run do
  let n := if t.name == "image" then "img" else t.name
  let t := {t with name := n}
  if ["head","html","body","frame","frameset"].contains n then return s
  if n == "form" && has s "form" then return s
  if tableTags.contains n then return tableTag s t
  let s := if top s == "colgroup" then pop s else s
  let s := if n == "table" && tableOutsideCell s then closeIn s ["table"] else s
  let foster := fosterTop s
  let s := if n == "li" then closeIn s ["li"] (["ul","ol"] ++ scopeWalls)
    else if n == "dt" || n == "dd" then closeIn s ["dt","dd"] scopeWalls else s
  let s := if closesP n then closeP s else s
  let s := if headings.contains n && headings.contains (top s) then pop s else s
  let s := if n == "a" || n == "button" || n == "nobr" then closeIn s [n] scopeWalls else s
  let s := if (n == "option" || n == "optgroup") && top s == "option" then pop s else s
  let s := if n == "optgroup" && top s == "optgroup" then pop s else s
  let s := if n == "rt" || n == "rp" then closeIn s ["rt","rp"] ["ruby"] else s
  return insertTag s t (voidName n) (foster && has s "table")

def ordinaryEnd (s : Stack) (t : Tok) : Stack := Id.run do
  let n := t.name
  if n == "br" then return ordinaryStart s (emptyTag "br")
  if n == "p" then
    let hit := s.find? fun f => ("p" :: "button" :: scopeWalls).contains f.t.name
    if hit.any (fun f => f.t.name == "p") then return closeP s
    return add s (leaf (emptyTag "p"))
  if headings.contains n then return closeIn s headings scopeWalls
  if n == "li" then return closeIn s ["li"] (["ul","ol"] ++ scopeWalls)
  if n == "table" then return closeIn s ["table"]
  if tableTags.contains n then return closeIn s [n] ["table"]
  if voidName n || ["html","body","head"].contains n then return s
  return closeIn s [n] (scopeWalls.filter (· != n))

def rawSpelling (t : Tok) :=
  if !t.raw.isEmpty then t.raw else
  match t.kind with
  | .start => "<" ++ t.name ++ (if t.single then "/>" else ">")
  | .stop => "</" ++ t.name ++ ">"
  | .comment => "<!--" ++ t.value ++ "-->"
  | .pi => "<?" ++ t.value ++ "?>"
  | .directive => "<!" ++ t.value ++ ">"
  | .cdata => "<![CDATA[" ++ t.value ++ "]]>"
  | _ => t.value

def putText (s : Stack) (value : String) (foster : Bool := false) : Stack := Id.run do
  let v := normData value
  let v := if ["pre","listing","textarea"].contains (top s) && (s.headD default).rev.isEmpty &&
      v.startsWith "\n" then (v.drop 1).toString else v
  if v.isEmpty then return s
  if foster then return fosterAdd (txt v) s else return add s (txt v)

def rawStep (s : Stack) (t : Tok) : Stack :=
  if t.kind == .stop && t.name == top s && t.name != "plaintext" then pop s
  else putText s (if t.kind == .txt && rcdata (top s) then t.value else rawSpelling t)

def isDoctype (t : Tok) :=
  t.kind == .directive && (t.value.trimAsciiStart.toString.toLower.startsWith "doctype")

def asComment (t : Tok) : Node :=
  let v := if t.kind == .pi then
      if t.raw.startsWith "<?" && t.raw.endsWith ">" then ((t.raw.drop 1).dropEnd 1).toString
      else "?" ++ t.name ++ (if t.value.isEmpty then "" else " " ++ t.value) ++ "?"
    else if t.kind == .cdata then "[CDATA[" ++ t.value ++ "]]" else t.value
  leaf {kind := .comment, value := normData v, line := t.line}

def isComment (t : Tok) := t.kind == .comment || t.kind == .pi || (t.kind == .directive && !isDoctype t)

-- CDATA syntax is a bogus comment in HTML insertion modes, not the
-- start of body content. Foreign elements and raw text handle it separately.
def htmlComment (t : Tok) := t.kind == .cdata || isComment t

def foreignBreak (t : Tok) :=
  ["b","big","blockquote","body","br","center","code","dd","div","dl","dt","em","embed","h1","h2",
   "h3","h4","h5","h6","head","hr","i","img","li","listing","menu","meta","nobr","ol","p",
   "pre","ruby","s","small","span","strong","strike","sub","sup","table","tt","u","ul"].contains t.name

def contentStep (s : Stack) (t : Tok) : Stack := Id.run do
  if rawHere s then return rawStep s t
  if isComment t then return add s (asComment t)
  if t.kind == .cdata then
    return if foreignHere s then putText s t.value else add s (asComment t)
  if t.kind == .txt then
    return putText s t.value (fosterTop s && !(t.value.toList.all spaces))
  if t.kind != .start && t.kind != .stop then return s
  if t.kind == .stop && foreignHere s then return closeIn s [t.name]
  if t.kind == .start && ((foreignHere s && !foreignBreak t) || t.name == "svg" || t.name == "math") then
    let s' := insertTag s t
    return if t.single then pop s' else s'
  let s := if foreignHere s && foreignBreak t then
      popN (s.takeWhile fun f => !["math","svg"].contains f.t.name).length.succ s else s
  if has s "select" then
    if t.name == "select" then return closeIn s ["select"]
    if t.kind == .start && ["input","textarea","keygen"].contains t.name then
      return ordinaryStart (closeIn s ["select"]) t
    if !(["option","optgroup","hr","script","template"].contains t.name) then return s
  return if t.kind == .start then ordinaryStart s t else ordinaryEnd s t

inductive Mode where
  | preHtml | preHead | head | postHead | body | postBody | postHtml
  deriving BEq

structure Style where
  t : Tok
  id : Nat
  marker : Bool

structure Build where
  mode : Mode := .preHtml
  html : Tok := emptyTag "html"
  head : Stack := [{t := emptyTag "head"}]
  body : Stack := [{t := emptyTag "body"}]
  pre : List Node := []
  between : List Node := []
  post : List Node := []
  styles : List Style := []
  nextId : Nat := 1

def addHtmlAttrs (b : Build) (t : Tok) : Build :=
  {b with html := {b.html with attrs := mergeAttrs b.html.attrs t.attrs}}

def bodyAttrs (s : Stack) (as : Attrs) :=
  s.map fun f => if f.t.name == "body" then {f with t := {f.t with attrs := mergeAttrs f.t.attrs as}} else f

def styleName (n : String) :=
  ["a","b","big","code","em","font","i","nobr","s","small","strike","strong","tt","u"].contains n

def marksStyle (n : String) :=
  ["applet","caption","marquee","object","td","template","th"].contains n

def eraseStyle (name : String) : List Style → List Style
  | [] => []
  | a :: as =>
    if a.marker then a :: as else if a.t.name == name then as else a :: eraseStyle name as

def available (s : Stack) (a : Style) := s.any (fun f => f.styleId == a.id)

def clearMarkers (s : Stack) (styles : List Style) :=
  let dead := styles.reverse.find? (fun a => a.marker && !available s a)
  match dead with
  | none => styles
  | some a => (styles.dropWhile fun (b : Style) => b.id != a.id).drop 1

def reconstruct (s : Stack) (styles : List Style) :=
  let missing := styles.takeWhile fun a => !a.marker && !available s a
  missing.foldr (fun a st =>
    { t := a.t, styleId := a.id, foster := fosterTop st : Frame } :: st) s

def reopens (s : Stack) (t : Tok) :=
  if t.kind == .txt then !fosterTop s || !(t.value.toList.all spaces)
  else t.kind == .start && !(closesP t.name || tableTags.contains t.name ||
    ["head","html","body","base","basefont","bgsound","link","meta","noframes","script","style",
     "template","title","frameset","frame","textarea","param","source","track","optgroup","option"].contains t.name)

def blockName (n : String) :=
  closesP n || ["button","caption","marquee","object","select","td","th","tr"].contains n

def adopt (s : Stack) (name : String) : Stack :=
  let (above,here) := s.span (fun f => f.t.name != name)
  match here with
  | target :: _ :: _ =>
    match above.reverse with
    | block :: upper =>
      if blockName block.t.name && !(scopeWalls.contains block.t.name) then
        match popN upper.length (upper.reverse ++ block :: here) with
        | closed :: _ =>
          let inside := frameNode {target with rev := closed.rev}
          {closed with rev := [inside]} :: pop here
        | _ => s
      else closeIn s [name] scopeWalls
    | [] => pop here
  | _ => s

def styledStep (b : Build) (t : Tok) : Build := Id.run do
  if has b.body "select" || foreignHere b.body || rawHere b.body then
    return {b with body := contentStep b.body t}
  if t.kind == .stop && styleName t.name then
    return {b with body := adopt b.body t.name, styles := eraseStyle t.name b.styles}
  let dedup := t.kind == .start && (t.name == "a" || t.name == "nobr")
  let styles := if dedup then eraseStyle t.name b.styles else b.styles
  let body := if dedup then adopt b.body t.name else b.body
  let body := if reopens body t then reconstruct body styles else body
  let body := contentStep body t
  let styles := clearMarkers body styles
  if t.kind == .start && (styleName t.name || marksStyle t.name) && top body == t.name then
    if let f :: fs := body then
      let styles := {t := f.t, id := b.nextId, marker := marksStyle t.name : Style} :: styles
      return {b with body := {f with styleId := b.nextId} :: fs, nextId := b.nextId+1, styles := styles}
  return {b with body := body, styles := styles}

def bodyStep (b : Build) (t : Tok) : Build := Id.run do
  if !rawHere b.body && !foreignHere b.body then
    if t.kind == .start && t.name == "html" then return addHtmlAttrs b t
    if t.kind == .start && t.name == "body" then return {b with body := bodyAttrs b.body t.attrs}
    if t.kind == .stop && t.name == "body" then return {b with mode := .postBody}
    if t.kind == .stop && t.name == "html" then return {b with mode := .postHtml}
  if (b.body.getLast?.map (·.t.name)) == some "frameset" && t.kind == .start then
    if t.name == "frame" then return {b with body := insertTag b.body t true}
    if t.name == "frameset" then return {b with body := insertTag b.body t}
  return styledStep b t

def headTag (s : String) :=
  ["base","basefont","bgsound","link","meta","noframes","noscript","script","style","template","title"].contains s

def leading (s : String) : String × String :=
  let (a,b) := s.toList.span spaces
  (String.ofList a, String.ofList b)

def postHeadStep (b : Build) (t : Tok) : Build := Id.run do
  if b.head.length > 1 then return {b with head := contentStep b.head t}
  if htmlComment t then return {b with between := asComment t :: b.between}
  if isDoctype t then return b
  if t.kind == .start then
    if t.name == "html" then return addHtmlAttrs b t
    if t.name == "head" then return b
    if headTag t.name then return {b with head := contentStep b.head t}
    if t.name == "frameset" then return {b with mode := .body, body := [{t := {t with single := false}}]}
  if t.kind == .stop && !(["body","html","br"].contains t.name) then return b
  if t.kind == .txt then
    let (ws,v) := leading t.value
    let b := if ws.isEmpty then b else {b with between := txt (normData ws) :: b.between}
    if v.isEmpty then return b
    return bodyStep {b with mode := .body} {t with value := v}
  return bodyStep {b with mode := .body} t

def headStep (b : Build) (t : Tok) : Build := Id.run do
  if b.head.length > 1 then return {b with head := contentStep b.head t}
  if htmlComment t then return {b with head := add b.head (asComment t)}
  if isDoctype t then return b
  if t.kind == .txt then
    let (ws,v) := leading t.value
    let b := {b with head := putText b.head ws}
    if v.isEmpty then return b
    return postHeadStep {b with mode := .postHead} {t with value := v}
  if t.kind == .start then
    if t.name == "html" then return addHtmlAttrs b t
    if t.name == "head" then return b
    if headTag t.name then return {b with head := contentStep b.head t}
  if t.kind == .stop then
    if t.name == "head" then return {b with mode := .postHead}
    if !(["body","html","br"].contains t.name) then return b
  return postHeadStep {b with mode := .postHead} t

def preHeadStep (b : Build) (t : Tok) : Build := Id.run do
  if htmlComment t then return {b with pre := asComment t :: b.pre}
  if isDoctype t then return b
  if t.kind == .start && t.name == "html" then return addHtmlAttrs b t
  if t.kind == .start && t.name == "head" then
    return {b with mode := .head, head := [{t := {t with single := false}}]}
  if t.kind == .stop && !(["head","body","html","br"].contains t.name) then return b
  let t := if t.kind == .txt then {t with value := (leading t.value).2} else t
  if t.kind == .txt && t.value.isEmpty then return b
  return headStep {b with mode := .head} t

def step (b : Build) (t : Tok) : Build := Id.run do
  let t := if t.kind == .start || t.kind == .stop then
      {t with name := t.name.toLower, attrs := normAttrs t.attrs} else t
  match b.mode with
  | .preHtml =>
    if htmlComment t || isDoctype t then return b
    let t := if t.kind == .txt then {t with value := (leading t.value).2} else t
    if t.kind == .txt && t.value.isEmpty then return b
    if t.kind == .stop && !(["head","body","html","br"].contains t.name) then return b
    if t.kind == .start && t.name == "html" then
      return {b with mode := .preHead, html := {t with single := false}}
    return preHeadStep {b with mode := .preHead} t
  | .preHead => return preHeadStep b t
  | .head => return headStep b t
  | .postHead => return postHeadStep b t
  | .body => return bodyStep b t
  | .postBody | .postHtml =>
    if htmlComment t then
      return if b.mode == .postBody then {b with post := asComment t :: b.post} else b
    if isDoctype t then return b
    if t.kind == .stop && t.name == "html" then return {b with mode := .postHtml}
    if t.kind == .txt && t.value.toList.all spaces then return bodyStep b t
    return bodyStep {b with mode := .body} t

-- Keep the implied root/head/body even for an empty token stream. Only the
-- element subtree is observable through the CSS selector entry point.
def document (ts : List Tok) : Node :=
  let b := ts.foldl step {}
  let cs := b.pre.reverse ++ [finish b.head] ++ b.between.reverse ++ [finish b.body] ++ b.post.reverse
  .mk { kind := .doc } [.mk {b.html with raw := ""} cs]

end Xq.CssDom
