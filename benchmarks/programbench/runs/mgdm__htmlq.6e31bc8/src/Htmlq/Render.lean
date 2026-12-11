import Htmlq.Types
namespace Htmlq.Render

open Htmlq.Types

private def htmlNS (n : Node) : Bool :=
  n.ns == "html" || n.ns == "http://www.w3.org/1999/xhtml"

private def voidTag (n : Node) : Bool :=
  htmlNS n && ["area", "base", "basefont", "bgsound", "br", "col", "embed", "frame", "hr",
    "img", "input", "keygen", "link", "meta", "param", "source", "track", "wbr"].contains n.tag

private def rawTag (n : Node) : Bool :=
  htmlNS n && ["style", "script", "xmp", "iframe", "noembed", "noframes", "plaintext",
    "noscript"].contains n.tag

private def escape (inAttr : Bool) (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '&' then acc ++ "&amp;"
    else if c.toNat == 0xa0 then acc ++ "&nbsp;"
    else if inAttr && c == '"' then acc ++ "&quot;"
    else if !inAttr && c == '<' then acc ++ "&lt;"
    else if !inAttr && c == '>' then acc ++ "&gt;"
    else acc.push c) ""

/-- Sort by namespace, then by local name. A colon in an HTML attribute is literal. -/
private def attrKey (foreignEl : Bool) (s : String) : Nat × String :=
  if !foreignEl then (0, s)
  else if ["xlink:actuate", "xlink:arcrole", "xlink:href", "xlink:role", "xlink:show",
      "xlink:title", "xlink:type"].contains s then (1, (s.drop 6).toString)
  else if s == "xmlns" then (2, "xmlns")
  else if s == "xmlns:xlink" then (2, "xlink")
  else if ["xml:base", "xml:lang", "xml:space"].contains s then (3, (s.drop 4).toString)
  else (0, s)

private def startTag (n : Node) : String :=
  let kvs := n.attrs.mergeSort (fun a b =>
    let x := attrKey (!htmlNS n) a.1
    let y := attrKey (!htmlNS n) b.1
    x.1 < y.1 || (x.1 == y.1 && decide (x.2 ≤ y.2)))
  (kvs.foldl (fun acc (k, v) => acc ++ " " ++ k ++ "=\"" ++ escape true v ++ "\"") ("<" ++ n.tag)) ++ ">"

/-- Unicode White_Space (used for trimming, not the HTML syntax's ASCII whitespace). -/
private def white (c : Char) : Bool :=
  let u := c.toNat
  (9 ≤ u && u ≤ 13) || u == 32 || u == 133 || u == 160 || u == 5760 ||
    (0x2000 ≤ u && u ≤ 0x200a) || u == 0x2028 || u == 0x2029 || u == 0x202f ||
    u == 0x205f || u == 0x3000

/-- Pretty printing treats unknown names as blocks. The layout class is
    separate from voidness: a br has block layout, but an img does not. -/
private def inlineTag (n : Node) : Bool :=
  ["a", "abbr", "acronym", "audio", "b", "bdi", "bdo", "big", "button",
   "canvas", "cite", "code", "data", "datalist", "del", "dfn", "em", "embed",
   "i", "iframe", "img", "input", "ins", "kbd", "label", "map", "mark",
   "meter", "noscript", "object", "output", "picture", "progress", "q",
   "ruby", "s", "samp", "script", "select", "slot",
   "small", "span", "strong", "sub", "sup", "svg", "template",
   "textarea", "time", "tt", "u", "var", "video", "wbr"].contains n.tag

private def lineAt (out : String) (depth : Nat) : String :=
  out ++ "\n" ++ String.ofList (List.replicate (2 * depth) ' ')

private inductive Event where
  | enter (id depth : Nat) (raw : Bool)
  | leave (n : Node) (depth : Nat)

private def withChildren (n : Node) (depth : Nat) (raw : Bool) (rest : List Event) : List Event :=
  n.children.foldr (fun i tail => Event.enter i depth raw :: tail) rest

/-- Starts do not consume the pending indentation after a block exit.
    A nonempty text emission or an inline exit clears it. Comments are literal. -/
private def emit (d : Doc) (pretty : Bool) :
    Nat → List Event → Bool → String → String
  | 0, _, _, out => out
  | _+1, [], _, out => out
  | f+1, .leave n depth :: rest, _, out =>
    let blockExit := pretty && !inlineTag n
    let out := if blockExit then lineAt out depth else out
    let out := if voidTag n then out else out ++ "</" ++ n.tag ++ ">"
    emit d pretty f rest blockExit out
  | f+1, .enter i depth raw :: rest, afterBlock, out =>
    let n := node d i
    match n.kind with
    | .document => emit d pretty f (withChildren n depth false rest) afterBlock out
    | .element =>
      let out := if afterBlock || (pretty && !inlineTag n) then lineAt out depth else out
      let tail := Event.leave n depth :: rest
      let next := if voidTag n then tail else withChildren n (depth + 1) (rawTag n) tail
      emit d pretty f next afterBlock (out ++ startTag n)
    | .text =>
      if pretty && n.data.toList.all white then emit d pretty f rest afterBlock out
      else
        let out := if afterBlock then lineAt out depth else out
        emit d pretty f rest false (out ++ (if raw then n.data else escape false n.data))
    | .comment => emit d pretty f rest afterBlock (out ++ "<!--" ++ n.data ++ "-->")
    | .doctype =>
      let name := if !n.tag.isEmpty then n.tag else n.data
      emit d pretty f rest afterBlock (out ++ "<!DOCTYPE " ++ name ++ ">")
    | .processing => emit d pretty f rest afterBlock (out ++ "<?" ++ n.tag ++ " " ++ n.data ++ ">")

/-- Serialize a subtree including its root. Each parsed node generates at most two events. -/
def html (d : Doc) (id : Nat) (pretty : Bool) : String :=
  emit d pretty (2 * d.size) [.enter id 0 false] false ""

/-- In whitespace-filtered mode each retained text node gets its own line.
    Neither mode appends the caller's per-match record newline. -/
def text (d : Doc) (id : Nat) (ignoreWhitespace : Bool) : String :=
  (subtree d id).foldl (fun acc i =>
    let n := node d i
    if n.kind != .text then acc
    else if !ignoreWhitespace then acc ++ n.data
    else if n.data.toList.all white then acc
    else acc ++ n.data ++ "\n") ""

end Htmlq.Render


