import Md.Types
import Md.Layout
namespace Md.Block
open Md.Types

structure Hooks where
  normalize : Options → List Node → List Node
  special : Ctx → String → Attrs → List Node → RenderKids → Option String
  table : Ctx → Attrs → List Node → RenderKids → String
  escape : Ctx → String → String

def level : String → Nat
  | "h1" => 1 | "h2" => 2 | "h3" => 3 | "h4" => 4 | "h5" => 5 | "h6" => 6 | _ => 0

def inHead (ctx : Ctx) := ctx.parents.any (fun t => level t > 0)

def inlineContext (ctx : Ctx) := inHead ctx || ctx.parents.any (fun t => ["a","b","strong","em","i"].contains t)

def ordinaryBlock (s : String) : Bool :=
  ["address", "article", "aside", "details", "dialog", "div", "dl", "dt", "dd", "fieldset",
   "figcaption", "figure", "footer", "form", "header", "hgroup", "li", "main", "nav", "p", "section"].contains s

def separated (s : String) : Bool :=
  ordinaryBlock s || level s > 0 || ["table", "pre", "hr", "ol", "ul", "blockquote", "body", "html"].contains s

def ignored (s : String) : Bool := ["head", "style", "script", "noscript", "textarea", "iframe"].contains s

def fmtFamily (o : Options) (s : String) : Nat :=
  if ["strong","b","em","i"].contains s then 1
  else if ["code","kbd","tt","samp","var"].contains s then 2
  else if o.strike && ["s","strike","del"].contains s then 3 else 0

def emptyMedia (ctx : Ctx) := ctx.marker ++ "󰀃"

def pieces (renderOne : Ctx → Node → String) (ctx : Ctx) (last : Option Node) :
    List Node → Option Node → List String → List String
  | [], _, acc => acc.reverse
  | n :: ns, prev, acc =>
    let after := ns.head?.orElse (fun _ => last)
    let look := match n with
      | .txt s => if s.contains '[' && !ns.isEmpty && !separated (ns.headD (.txt "")).tag && (ns.headD (.txt "")).tag != "br" then
          let nextInline := ns.takeWhile (fun p => !separated p.tag && p.tag != "br")
          let tail := ns.drop nextInline.length
          let lastEdge := (tail.head?.orElse (fun _ => last)).toList
          some (Node.el "span" [] (nextInline ++ lastEdge))
        else after
      | _ => after
    let val := renderOne {ctx with prev := prev, next := look} n
    let val := if val.isEmpty && ["img","area","base","embed","param","track","wbr"].contains n.tag then emptyMedia ctx else val
    let val := if !separated n.tag && prev.any (fun p => separated p.tag) then (val.dropWhile (· == ' ')).toString else val
    let val := if !separated n.tag && after.any (fun p => separated p.tag) then (val.dropEndWhile (· == ' ')).toString else val
    pieces renderOne ctx last ns (some n) (val :: acc)

def cellMode (c : Ctx) := c.rawCell && c.opt.newlines == "preserve"

def renderSeq (norm : Options → List Node → List Node) (renderOne : Ctx → Node → String) (ctx : Ctx) (ns : List Node) : String :=
  let ns := (norm ctx.opt ns).filter fun n =>
    match n with | .txt x => !x.isEmpty | .el _ _ _ => true
  let parent := ctx.parents.head?.getD "body"
  let reset := separated parent || fmtFamily ctx.opt parent != 0 || parent == "a"
  let ps := pieces renderOne ctx (if reset then none else ctx.next) ns (if reset then none else ctx.prev) []
  let s := (if cellMode ctx then Md.Layout.joinCell ps else Md.Layout.join ps).replace (emptyMedia ctx) ""
  if parent == "a" then
    let core := Md.Layout.trim s
    if core.isEmpty then s else
      (s.takeWhile Md.Layout.isSpace).toString ++
        (if inHead ctx then Md.Layout.collapse core else core.replace "\n\n" "  \n\\\n") ++
        (s.takeEndWhile Md.Layout.isSpace).toString
  else s

def listGroups (ns : List Node) : List (List Node) := Id.run do
  let mut groups : List (List Node) := []
  let mut current : List Node := []
  for n in ns do
    match n with
    | .el "li" _ kids =>
      unless current.isEmpty do groups := current.reverse :: groups
      current := kids.reverse
    | _ => current := n :: current
  unless current.isEmpty do groups := current.reverse :: groups
  return groups.reverse

def replicateChar (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

def startNum (s : String) : Int :=
  let n := if s.startsWith "+" then ((s.drop 1).toString.toNat?).map Int.ofNat else s.toInt?
  match n with
  | some i => if -9223372036854775808 ≤ i && i ≤ 9223372036854775807 then i else 1
  | none => 1

def literalLF (ctx : Ctx) := ctx.marker ++ "󰀂"

def quotedPre (ctx : Ctx) (s : String) : String :=
  let lines := (Md.Layout.trim s).splitOn "\n"
  match lines with
  | head :: a :: rest =>
    match rest.reverse with
    | last :: mid =>
      if head.startsWith "```" || head.startsWith "~~~" then
        Md.Layout.block (head ++ "\n" ++ String.intercalate (literalLF ctx) (a :: mid.reverse) ++ "\n" ++ last)
      else s
    | [] => s
  | _ => s

def listOut (t : String) (a : Attrs) (ns : List Node) (ctx : Ctx) (r : RenderKids) : String := Id.run do
  let c := {ctx with parents := "li" :: t :: ctx.parents, prev := none, next := none}
  let gs := (listGroups ns).filterMap fun nodes =>
    let s := Md.Layout.globalTrim (r c nodes)
    if s.isEmpty then none else some s
  if gs.isEmpty then return ""
  let ordered := t == "ol"
  let i := startNum (attr a "start")
  let last := i + (gs.length : Int) - 1
  let widest := max (toString i).length (toString last).length
  let indent := replicateChar (if ordered then widest + 2 else 2) ' '
  let mut ix := i
  let mut terms := []
  for g in gs do
    let number := toString ix
    let zeroes := if ix < 0 then "" else replicateChar ((toString last).length - number.length) '0'
    let bullet := if ordered then zeroes ++ number ++ ". " else "- "
    let term := String.intercalate ("\n" ++ indent) (g.splitOn "\n")
    terms := (bullet ++ term.replace (literalLF ctx) (literalLF ctx ++ indent)) :: terms
    ix := ix + 1
  return Md.Layout.block (String.intercalate "\n" terms.reverse)

def renderOne (hooks : Hooks) (r : RenderKids) (ctx : Ctx) (n : Node) : String :=
  match n with
  | .txt txt => hooks.escape ctx (Md.Layout.collapse txt)
  | .el t a cs =>
    let childCtx := {ctx with parents := t :: ctx.parents}
    let headLike := inlineContext ctx
    if ignored t then ""
    else if t == "a" && !headLike then
      match cs.filter (fun k => match k with | .txt s => !(Md.Layout.trim s).isEmpty | .el _ _ _ => true) with
      | [.el h ha hs] =>
        if level h > 0 then r ctx [.el h ha [.el "a" a hs]]
        else (hooks.special ctx t a cs r).getD ""
      | _ => (hooks.special ctx t a cs r).getD ""
    else if level t != 0 && headLike then
      let s := Md.Layout.globalTrim (Md.Layout.collapse (r {ctx with parents := "strong" :: ctx.parents} cs))
      (if s.isEmpty then "" else ctx.opt.strong ++ s ++ ctx.opt.strong) ++ "  \n"
    else if level t != 0 then
      let s := Md.Layout.globalTrim (Md.Layout.collapse (r childCtx cs))
      let s := if s.endsWith "#" && !s.endsWith "\\#" then (s.dropEnd 1).toString ++ "\\#" else s
      if s.isEmpty then "" else Md.Layout.block (replicateChar (level t) '#' ++ " " ++ s)
    else if t == "ul" || t == "ol" then
      if headLike then r childCtx cs else
        let body := listOut t a cs ctx r
        if (attr? a " md:list-break").isSome then Md.Layout.join [body,Md.Layout.block "<!--THE END-->"] else body
    else if t == "blockquote" then
      let s := r childCtx cs
      if headLike then " \"" ++ s ++ "\" " else
      let s := Md.Layout.globalTrim s
      if s.isEmpty then "" else Md.Layout.block ("> " ++ String.intercalate "\n> " (s.splitOn "\n"))
    else if t == "hr" then if headLike then "" else Md.Layout.block "* * *"
    else if headLike && t == "li" then r childCtx cs
    else if headLike && t == "pre" then
      (hooks.special ctx "code" [] [.txt (Md.Layout.trim (Md.Layout.collapse (plainText n)))] r).getD (plainText n)
    else if t == "br" && (cellMode ctx || inHead ctx) then "  \n"
    else if t == "table" then hooks.table ctx a cs r
    else if let some s := hooks.special ctx t a cs r then
      if t == "pre" && ctx.parents.contains "blockquote" then quotedPre ctx s else s
    else if ordinaryBlock t then
      if cellMode ctx then "\n\n" ++ r childCtx cs ++ "\n\n" else Md.Layout.block (r childCtx cs)
    else r childCtx cs

def render (hooks : Hooks) (depth : Nat) (ctx : Ctx) (ns : List Node) : String :=
  match depth with
  | 0 => ""
  | d+1 => renderSeq hooks.normalize (renderOne hooks (fun c ks => render hooks d c ks)) ctx ns

def height (n : Node) : Nat :=
  match n with
  | .txt _ => 1
  | .el _ _ cs => 1 + (cs.map height).foldl max 0
  termination_by sizeOf n

-- Normalize whitespace across inline DOM boundaries before emitting markup;
-- text inside pre and code is opaque. The reverse sweep trims spaces before
-- blocks and hard line breaks even when they sit inside an inline container.
def sweep (back : Bool) (fuel : Nat) (gap : Bool) (ns : List Node) : Bool × List Node :=
  match fuel with
  | 0 => (gap, ns)
  | d+1 => Id.run do
    let mut rev : List Node := []
    let mut g := gap
    for n in (if back then ns.reverse else ns) do
      match n with
      | .txt s =>
        let s := if back then (if g then (s.dropEndWhile (· == ' ')).toString else s) else
          let s := Md.Layout.collapse s
          if g then (s.dropWhile (· == ' ')).toString else s
        if !s.isEmpty then g := !back && s.endsWith " "
        rev := Node.txt s :: rev
      | .el t a cs =>
        if ignored t then pure ()
        else if t == "pre" || t == "code" then
          if t == "pre" then g := true else if !cs.isEmpty then g := false
          rev := n :: rev
        else if t == "br" then
          g := true
          rev := n :: rev
        else if ["img","area","base","embed","param","track","wbr"].contains t then
          g := false
          rev := n :: rev
        else
          let isBlock := separated t
          let cs := if !back && (t == "ul" || t == "ol") then (listGroups cs).map (Node.el "li" []) else cs
          let (out, kids) := sweep back d (isBlock || g) cs
          g := isBlock || out
          rev := Node.el t a kids :: rev
    return (g, if back then rev else rev.reverse)

-- Two consecutive list blocks need an HTML comment to keep Markdown from
-- merging them. Place it at the end of the *first* list even if that list is
-- inside a quote or is empty. Text and rules separate lists; empty inline
-- elements (including images, which have no text child) do not.
def listBreaks (fuel : Nat) (following : Bool) (ns : List Node) : Bool × List Node :=
  match fuel with
  | 0 => (following,ns)
  | d+1 => Id.run do
    let mut nextList := following
    let mut out := []
    for n in ns.reverse do
      match n with
      | .txt s =>
        if !(Md.Layout.trim s).isEmpty then nextList := false
        out := n :: out
      | .el t a cs =>
        if t == "ul" || t == "ol" then
          let kids := cs.map fun k =>
            match k with
            | .el "li" la ls => Node.el "li" la (listBreaks d false ls).2
            | _ => k
          let a := if nextList then (" md:list-break","") :: a else a
          out := Node.el t a kids :: out
          nextList := true
        else if t == "hr" then
          out := n :: out
          nextList := false
        else
          let (flag, kids) := listBreaks d nextList cs
          out := Node.el t a kids :: out
          nextList := flag
    return (nextList,out)

-- Layout markers start with a run of private-use scalars longer than any
-- such run in the source, so literal PUA text is not interpreted as layout.
def guardChar := Char.ofNat 983044
def guardCount (s : String) : Nat := if s.contains guardChar then s.toList.count guardChar else 0
def guards (n : Node) : Nat :=
  match n with
  | .txt s => guardCount s
  | .el _ a cs => a.foldl (fun k p => k + guardCount p.2) 0 + (cs.map guards).foldl (·+·) 0
  termination_by sizeOf n

def markdown (hooks : Hooks) (o : Options) (ns : List Node) : String :=
  let depth := (ns.map height).foldl max 0 + 8
  let ns := (sweep false depth true ns).2
  let ns := (sweep true depth true ns).2
  let ns := (listBreaks depth false ns).2
  let ctx : Ctx := {opt := o, marker := replicateChar (1 + guardCount o.domain + (ns.map guards).foldl (·+·) 0) guardChar}
  Md.Layout.globalTrim ((render hooks depth ctx ns).replace (literalLF ctx) "\n")

end Md.Block
