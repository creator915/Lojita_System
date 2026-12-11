import Md.Types
namespace Md.EscapeCtx

open Md.Types

/-- A projection of neighboring HTML onto the characters that affect escaping.
    A generated opening link bracket is distinguished from literal text. -/
structure Edge where
  chars : List Char := []
  linkFirst : Bool := false
  deriving Inhabited

def chars (s : String) : Edge := ⟨s.toList, false⟩

def append (l r : Edge) : Edge :=
  ⟨l.chars ++ r.chars, if l.chars.isEmpty then r.linkFirst else l.linkFirst⟩

def asciiWS (c : Char) : Bool :=
  c == ' ' || (c.toNat >= 9 && c.toNat <= 13)

def space (c : Char) : Bool :=
  let n := c.toNat
  asciiWS c || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 <= n && n <= 0x200a) || n == 0x2028 || n == 0x2029 ||
    n == 0x202f || n == 0x205f || n == 0x3000

def heading (tag : String) : Bool :=
  ["h1", "h2", "h3", "h4", "h5", "h6"].contains tag

def block (tag : String) : Bool :=
  heading tag ||
    ["address", "article", "aside", "blockquote", "dd", "details", "dialog", "div",
     "dl", "dt", "fieldset", "figcaption", "figure", "footer", "form", "header",
     "hgroup", "hr", "li", "main", "nav", "ol", "p", "pre", "section", "table",
     "ul"].contains tag

def dropped (tag : String) : Bool :=
  ["script", "style", "iframe", "textarea", "noscript", "input", "wbr", "meta",
   "link", "base", "head"].contains tag

def inlineCode (tag : String) : Bool :=
  ["code", "kbd", "samp", "tt", "var"].contains tag

def delimiter (o : Options) (tag : String) : String :=
  if tag == "b" || tag == "strong" then o.strong
  else if tag == "em" || tag == "i" then "*"
  else if o.strike && ["s", "del", "strike"].contains tag then "~~"
  else ""

def textPreview (s : String) : Edge :=
  ⟨s.toList.map (fun c => if c == '\t' || c == '\n' || c == '\r' then ' ' else c), false⟩

def rtrim (cs : List Char) : List Char :=
  (cs.reverse.dropWhile space).reverse

private def surround (t : String) (inner : Edge) (isLink : Bool) : Edge :=
  let cs := inner.chars
  let body := rtrim (cs.dropWhile space)
  let lead := cs.takeWhile space
  let trail := (cs.reverse.takeWhile space).reverse
  if body.isEmpty then
    if isLink then ⟨"[]()".toList ++ cs, true⟩ else ⟨cs, false⟩
  else if isLink then
    ⟨lead ++ ['['] ++ body ++ "]()".toList ++ trail, lead.isEmpty⟩
  else
    ⟨lead ++ t.toList ++ body ++ t.toList ++ trail, false⟩

/-- Only the nearest line touching a text boundary needs its neighbors. Whole
    block nodes can be represented by their line boundary, without reading
    their possibly large subtrees. -/
def project (o : Options) (inHeading : Bool) (n : Node) : Edge :=
  match n with
  | .txt s => textPreview s
  | .el tag a ns =>
    if dropped tag then {}
    else if tag == "br" then chars (if inHeading then " " else "\n")
    else if block tag || (o.table && tag == "tr") then
      chars (if inHeading then " " else "\n\n")
    else if tag == "img" then
      if (attr a "src").isEmpty then {} else chars "![]()"
    else if inlineCode tag then
      let s := String.join (ns.map plainText)
      if s.isEmpty then {} else chars ("`" ++ s ++ "`")
    else
      let parts := ns.map (project o inHeading)
      let body := parts.foldr append {}
      let d := delimiter o tag
      if tag == "a" then surround "" body true
      else if !d.isEmpty then surround d body false
      else body
  termination_by sizeOf n

/-- A list subtree resets the escape context of an outer quote; an inner
    blockquote still contributes a quote prefix to every line. -/
def quoted : List String → Bool
  | [] => false
  | t :: ts => if t == "blockquote" then true
    else if t == "ol" || t == "ul" then false
    else quoted ts

structure View where
  left : List Char
  right : List Char
  hardBreak : Bool
  linkNext : Bool
  headingMode : Bool
  linkMode : Bool
  trimTextEnd : Bool

def view (ctx : Ctx) : View := Id.run do
  let ps := ctx.parents
  let hd := ps.any heading
  let emMark := ps.any (fun t => !(delimiter ctx.opt t).isEmpty)
  let linked := ps.contains "a"
  let side := fun (n : Option Node) => (n.map (project ctx.opt hd)).getD {}
  let l := (side ctx.prev).chars.reverse
  let r := side ctx.next
  let prior := l.takeWhile (· != '\n')
  let lineSeen := prior.length < l.length
  let prevHard := lineSeen && l[prior.length + 1]? != some '\n'
  let noStart := hd || quoted ps || emMark || (linked && !lineSeen)
  let left := (if noStart then ['x'] else []) ++ prior.reverse
  let nextLine := r.chars.takeWhile (· != '\n')
  let hasLineBreak := nextLine.length < r.chars.length
  let close := (if emMark then ['*'] else []) ++ (if linked && !hasLineBreak then [']'] else [])
  let right := (if close.isEmpty then nextLine else rtrim nextLine) ++ close
  return {
    left, right, hardBreak := prevHard && !noStart
    linkNext := r.linkFirst, headingMode := hd, linkMode := linked
    trimTextEnd := !close.isEmpty && nextLine.all space
  }

end Md.EscapeCtx
