import Md.Types
import Md.InlineUrl
namespace Md.Inline

open Md.Types

def isStrongTag (t : String) := ["strong","b"].contains t
def isEmTag (t : String) := ["em","i"].contains t
def isStrikeTag (t : String) := ["del","s","strike"].contains t
def isCodeTag (t : String) := ["code","tt","kbd","samp","var"].contains t
private def isHeading (t : String) := ["h1","h2","h3","h4","h5","h6"].contains t
private def hiddenTag (t : String) := ["style","script","textarea","noscript","iframe","head"].contains t

private def groupNum (opt : Options) (t : String) : Nat :=
  if isStrongTag t || isEmTag t then 1 else if opt.strike && isStrikeTag t then 2
  else if isCodeTag t then 3 else 0

private def asciiWS (c : Char) := c == ' ' || c == '\t' || c == '\n' || c == '\r'

private structure Run where
  tag : String
  attrs : Attrs
  family : Nat
  chunks : List (List Node)

private structure MergeState where
  rev : List Node := []
  run : Option Run := none

private def flush (s : MergeState) : List Node :=
  match s.run with
  | some r => .el r.tag r.attrs (List.flatten r.chunks.reverse) :: s.rev
  | none => s.rev

private def pushNode (opt : Options) (n : Node) : MergeState → MergeState :=
  match n with
  | .txt x => fun s =>
    match flush s with
    | .txt y :: xs => ⟨.txt (y ++ x) :: xs, none⟩
    | xs => ⟨.txt x :: xs, none⟩
  | .el t a xs => fun s =>
    if hiddenTag t then s else if t == "span" && s.run.isSome then
      (xs.map (pushNode opt)).foldl (fun z f => f z) s
    else
    let family := groupNum opt t
    if family == 0 then ⟨n :: flush s,none⟩
    else match s.run with
    | some r =>
      if r.family == family then {s with run := some {r with chunks := xs :: r.chunks}}
      else ⟨flush s, some ⟨t,a,family,[xs]⟩⟩
    | none => ⟨s.rev, some ⟨t,a,family,[xs]⟩⟩
  termination_by sizeOf n

-- Preserve which style levels really nested in the source tree. In
-- particular, coalescing i + b must not remove an i nested inside the b.
-- The marker is internal: an HTML attribute name cannot contain U+0000.
private def depthKey := "\u0000md-format"
private def prepare (opt : Options) (active : List Nat) (n : Node) : List Node :=
  match n with
  | .txt _ => [n]
  | .el t a xs =>
    let k := if isStrongTag t then 1 else if isEmTag t then 2
             else if opt.strike && isStrikeTag t then 3 else 0
    if k == 0 then
      if active.isEmpty || isCodeTag t || t == "pre" || hiddenTag t then [n]
      else [.el t a (List.flatten (xs.map (prepare opt active)))]
    else if (attr? a depthKey).isSome then [n] else
      let kids := List.flatten (xs.map (prepare opt (k :: active)))
      if active.contains k then kids
      else [.el t ((depthKey,if active.isEmpty then "root" else "nested") :: a) kids]
  termination_by sizeOf n

/-- Neighboring formatting siblings form one run. Across b/i the first
    element determines its delimiter. Runs can continue into a following span. -/
def mergeAdjacent (opt : Options) (ns : List Node) : List Node :=
  let ns := List.flatten (ns.map (prepare opt []))
  let merged := (flush (ns.foldl (fun s n => pushNode opt n s) {})).reverse
  merged.foldr (fun n xs =>
    match xs with
    | .txt gap :: b :: rest =>
      if n.tag == "br" && b.tag == "br" && gap.toList.all asciiWS then n :: b :: rest
      else n :: xs
    | _ => n :: xs) []

private def collapseWS (s : String) : String :=
  (s.toList.foldl (fun (st : Bool × String) c =>
    if asciiWS c then (true, if st.1 then st.2 else st.2.push ' ')
    else (false, st.2.push c)) (false,"")).2

private def literal (n : Node) : String :=
  match n with
  | .txt s => s
  | .el t _ ns =>
    if hiddenTag t then "" else if t == "br" then "\n" else
    let body := String.join (ns.map literal)
    if t == "div" then "\n" ++ body else if isHeading t then body ++ "\n"
    else if t == "blockquote" then " \"" ++ body ++ "\" " else body
  termination_by sizeOf n

private def hasText (n : Node) : Bool :=
  match n with
  | .txt s => !s.isEmpty
  | .el t _ ns => !hiddenTag t && ns.any hasText
  termination_by sizeOf n

private def asFence (n : Nat) : String := String.ofList (List.replicate n '\u0060')
private def longestTicks (s : String) : Nat :=
  (s.toList.foldl (fun (a : Nat × Nat) c =>
    if c == '\u0060' then (a.1+1,max a.2 (a.1+1)) else (0,a.2)) (0,0)).2

def codeSpan (ns : List Node) (allowEmpty : Bool := false) : String := Id.run do
  if !allowEmpty && !ns.any hasText then return ""
  let body := String.join (ns.map literal)
  let trimmed := Md.InlineUrl.trimWide body
  let content := if trimmed == "" then body else collapseWS trimmed
  let fence := asFence (longestTicks content + 1)
  return fence ++ (if content.startsWith "\u0060" then " " else "") ++ content ++
    (if content.endsWith "\u0060" then " " else "") ++ fence

private def removeOnce (s pat : String) :=
  match s.splitOn pat with
  | x :: y :: rest => x ++ String.intercalate pat (y :: rest)
  | _ => s

private def classLang (a : Attrs) : Option String :=
  ((attr a "class").splitOn " ").findSome? (fun tok =>
    if tok.contains "language-" || tok.contains "lang-" then
      some (removeOnce (removeOnce tok "language-") "lang-") else none)

private def firstCode (n : Node) : Option Attrs :=
  match n with
  | .txt _ => none
  | .el t a ns => if t == "code" then some a else (ns.map firstCode).findSome? id
  termination_by sizeOf n

def preBlock (a : Attrs) (ns : List Node) : String :=
  let body := String.join (ns.map literal)
  let fence := asFence (max 3 (longestTicks body + 1))
  let lang := (classLang a).filter (· != "") |>.orElse (fun _ => (ns.findSome? firstCode).bind classLang)
  "\n\n" ++ fence ++ lang.getD "" ++ "\n" ++ body ++
    (if body.endsWith "\n" then "" else "\n") ++ fence ++ "\n\n"

private def titleTail (a : Attrs) : String :=
  let t := (attr a "title").replace "\n" " "
  if t == "" then "" else if t.contains '"' && !t.contains '\'' then " '" ++ t ++ "'"
  else " \"" ++ (t.replace "\"" "\\\"") ++ "\""

private def altText (a : Attrs) :=
  ((attr a "alt").toList.foldl (fun (s : Bool × String) c =>
    let c := if c == '\n' then ' ' else c
    (c == '\\', if (c == '[' || c == ']') && !s.1 then (s.2.push '\\').push c else s.2.push c)) (false,"")).2

def imageTag (ctx : Ctx) (a : Attrs) : String :=
  let src := Md.InlineUrl.trimWide (attr a "src")
  if src == "" then "" else "![" ++ altText a ++ "](" ++ Md.InlineUrl.apply ctx.opt.domain src ++ titleTail a ++ ")"

-- White space is left outside the link label or emphasis delimiters.
private def edges (s : String) : String × String × String :=
  let cs := s.toList
  let le := cs.takeWhile Md.InlineUrl.wideWS
  let rest := cs.drop le.length
  if rest.isEmpty then ("","",s) else
  let rev := rest.reverse
  let ri := rev.takeWhile Md.InlineUrl.wideWS
  (String.ofList le, String.ofList (rev.drop ri.length).reverse, String.ofList ri.reverse)

private def labelLines (s : String) : String :=
  let s := (s.replace "  \n  \n" "\n\n").replace "  \n\n" "\n\n"
  let terms := (s.splitOn "\n\n").filter (· != "")
  String.intercalate "  \n\\\n" terms

private def linkBody (ctx : Ctx) (a : Attrs) (label : String) : String :=
  let (l,b,r) := edges label
  let dest := Md.InlineUrl.apply ctx.opt.domain (attr a "href")
  l ++ "[" ++ labelLines b ++ "](" ++ dest ++ (if dest.isEmpty then "" else titleTail a) ++ ")" ++ r

private def wrapOne (d s : String) :=
  let (l,b,r) := edges s
  if b == "" then s else l ++ d ++ b ++ d ++ r

private def wrapStyle (d body : String) :=
  String.intercalate "\n" ((body.splitOn "\n").map (wrapOne d))

private def nonwhiteEnd (neighbor : Option Node) (left : Bool) :=
  match neighbor with
  | some (.txt s) =>
    let ch := if left then s.toList.getLast? else s.toList.head?
    (ch.map (fun c => !Md.InlineUrl.wideWS c)).getD false
  | _ => false

private def whitespaceText : Node → Bool
  | .txt x => x.toList.all Md.InlineUrl.wideWS
  | _ => false

private def withoutBlankEdges (ns : List Node) :=
  ((ns.dropWhile whitespaceText).reverse.dropWhile whitespaceText).reverse

private def spaceJoin (l r : String) :=
  l ++ (if l.endsWith " " && r.startsWith " " && !r.startsWith "  \n" then String.ofList (r.toList.drop 1) else r)

private def endsSpace (n : Node) : Bool :=
  match n with
  | .txt x => x.toList.getLast?.any asciiWS
  | .el t _ ns =>
    if isCodeTag t || t == "pre" then false else (ns.map endsSpace).getLast?.getD false
  termination_by sizeOf n

private def outerSpaces (ctx : Ctx) (s : String) :=
  let before := ctx.prev.any endsSpace
  let after := match ctx.next with
    | some (.txt x) => x.toList.head?.any asciiWS
    | _ => false
  let s := if before && s.startsWith " " && !s.startsWith "  \n" then String.ofList (s.toList.drop 1) else s
  if after && s.endsWith " " then String.ofList (s.toList.dropLast) else s

private def nestingInline (t : String) := isStrongTag t || isEmTag t || t == "a" || isHeading t
private def foldHere (ctx : Ctx) :=
  ctx.parents.any isHeading &&
    !(ctx.parents.takeWhile (fun t => !isHeading t)).any
      (fun t => nestingInline t || (ctx.opt.strike && isStrikeTag t))

private def folded (ctx : Ctx) (s : String) :=
  if foldHere ctx then (((s.replace "  \n" " ").replace "\n\n" " ").replace "\n" " ") else s

private def style (ctx : Ctx) (t : String) (a : Attrs) (ns : List Node) (render : RenderKids) (d : String)
    (isAlready : String → Bool) : String := Id.run do
  let sub := {ctx with parents := t :: ctx.parents}
  if attr a depthKey != "nested" && ctx.parents.any isAlready then return render sub ns
  -- A formatting tag immediately around a link is moved into the label.
  if (isStrongTag t || isEmTag t) then
    if let [.el "a" a ls] := withoutBlankEdges ns then
      let body := render {sub with parents := "a" :: sub.parents} ls
      let l := collapseWS (String.join ((ns.takeWhile whitespaceText).map plainText))
      let r := collapseWS (String.join ((ns.reverse.takeWhile whitespaceText).reverse.map plainText))
      return spaceJoin (spaceJoin l (linkBody ctx a (wrapStyle d body))) r
  let body := render sub ns
  let pre := if body.startsWith "\u0060" && (isStrongTag t || isEmTag t) && nonwhiteEnd ctx.prev true then " " else ""
  let post := if body.endsWith "\u0060" && (isStrongTag t || isEmTag t) && nonwhiteEnd ctx.next false then " " else ""
  return pre ++ wrapStyle d body ++ post

private def edgeBreak (last : Bool) (n : Node) : Option Bool :=
  match n with
  | .txt x => if x.toList.all asciiWS then none else some false
  | .el t _ ns =>
    if t == "br" then some true else if t == "wbr" || hiddenTag t then none
    else if t == "img" || isCodeTag t || t == "pre" then some false
    else
      let xs := ns.map (edgeBreak last)
      (if last then xs.reverse else xs).findSome? id
  termination_by sizeOf n

def special (ctx : Ctx) (t : String) (a : Attrs) (ns : List Node) (render : RenderKids) : Option String :=
  if isStrongTag t then some (outerSpaces ctx (folded ctx (style ctx t a ns render ctx.opt.strong isStrongTag)))
  else if isEmTag t then some (outerSpaces ctx (folded ctx (style ctx t a ns render "*" isEmTag)))
  else if ctx.opt.strike && isStrikeTag t then some (outerSpaces ctx (folded ctx (style ctx t a ns render "~~" isStrikeTag)))
  else if isCodeTag t then some (match withoutBlankEdges ns with
    | [.el "pre" pa _] => if ctx.parents.any nestingInline then codeSpan ns else preBlock pa [.el t a ns]
    | _ => codeSpan ns (t != "code"))
  else if t == "pre" then some (if ctx.parents.any nestingInline then codeSpan ns else preBlock a ns)
  else if t == "a" then some (outerSpaces ctx (folded ctx (linkBody ctx a (render {ctx with parents := t :: ctx.parents} ns))))
  else if t == "img" then some (imageTag ctx a)
  else if t == "br" then some (
    if foldHere ctx then " "
    else if ctx.prev.any (fun n => (edgeBreak true n).getD false) then ""
    else if ctx.next.any (fun n => (edgeBreak false n).getD false) then "\n\n"
    else "  \n")
  else if t == "wbr" || hiddenTag t then some ""
  else none

end Md.Inline
