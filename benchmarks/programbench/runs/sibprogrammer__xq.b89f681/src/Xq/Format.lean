import Std
import Xq.Types
namespace Xq.Format

open Xq.Types

private def ansi (o : Opts) (n s : String) : String :=
  if o.color then "\x1b[" ++ n ++ "m" ++ s ++ "\x1b[0m" else s

private def tag (o : Opts) := ansi o "33"
private def special (o : Opts) := ansi o "94"

private def escapeAttr (s : String) : String :=
  (((((((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;").replace "\"" "&quot;").replace "'" "&apos;").replace "\n" "&#xA;").replace "\r" "&#xD;").replace "\t" "&#x9;"

private def tagHead (html : Bool) (o : Opts) (t : Tok) : String :=
  let name := if html then t.name.toLower else t.name
  t.attrs.foldl (fun p (k, v) =>
    let k := if html then k.toLower else k
    p ++ " " ++ k ++ ansi o "32" ("=\"" ++ escapeAttr v ++ "\"")) (tag o ("<" ++ name))

private def isVoid (s : String) : Bool :=
  ["area", "base", "br", "col", "embed", "hr", "img", "input", "link",
   "meta", "param", "source", "track", "wbr"].contains s.toLower

private def space (c : Char) : Bool :=
  let n := c.toNat
  c.isWhitespace || n == 11 || n == 12 || n == 0x85 || n == 0xa0 ||
    n == 0x1680 || (n >= 0x2000 && n <= 0x200a) || n == 0x2028 ||
    n == 0x2029 || n == 0x202f || n == 0x205f || n == 0x3000

private def indent (o : Opts) (depth : Nat) : String :=
  if o.tab then String.ofList (List.replicate depth '\t')
  else String.ofList (List.replicate (depth * o.indent.toNat) ' ')

private def newLine (o : Opts) (depth : Nat) : String :=
  if o.compact then "" else "\n" ++ indent o depth

-- A linefeed found in character data survives even when pretty-print linefeeds
-- are disabled. Only the indentation after the data linefeed disappears.
private def dataLine (o : Opts) (depth : Nat) : String :=
  if o.compact then "\n" else "\n" ++ indent o depth

private def textAt (o : Opts) (depth : Nat) (value : String) : String :=
  let cs := value.toList
  if cs.all space then "" else
    let body := match cs.dropWhile (· == ' ') with
      | '\n' :: ' ' :: more => (dataLine o depth).toList ++ more.dropWhile (· == ' ')
      | _ => cs
    match body.reverse with
    | ' ' :: tail =>
      match tail.dropWhile (· == ' ') with
      | '\n' :: more => String.ofList ((more.dropWhile (fun c => c == ' ' || c == '\n')).reverse) ++ dataLine o (depth-1)
      | rev => String.ofList rev.reverse
    | _ => String.ofList body

-- The XML formatter consumes PI data as whitespace-separated key=value
-- fields. Keep the bytes produced before a malformed field, but model the
-- failure as a Result rather than an exception or a runtime-dependent trace.
private def xmlPIFields (o : Opts) : List String → String → String × Bool
  | [], acc => (acc ++ tag o "?>" ++ newLine o 0, true)
  | w :: ws, acc =>
    match w.splitOn "=" with
    | k :: v :: vs =>
      let a := " " ++ k ++ ansi o "32" ("=" ++ String.intercalate "=" (v :: vs))
      xmlPIFields o ws (acc ++ a)
    | _ => (acc, false)

private def xmlPI (o : Opts) (t : Tok) : String × Bool :=
  let fields := t.value.trimAscii.toString.splitOn " "
  xmlPIFields o fields (tag o "<?" ++ t.name)

private def piBody (t : Tok) : String :=
  match t.value.toList with
  | [] => t.name
  | c :: _ => t.name ++ (if space c then "" else " ") ++ t.value

private def rawOr (t : Tok) (s : String) : String :=
  if t.raw.startsWith "<" then t.raw else s

private def htmlDirective (o : Opts) (t : Tok) : String :=
  let decl := rawOr t ("<!" ++ t.value ++ ">")
  let body := ((decl.toList.drop 2).reverse.drop 1).reverse
  if (String.ofList (body.take 7)).toLower == "doctype" then
    tag o "<!doctype " ++ String.ofList ((body.drop 7).dropWhile space) ++ tag o ">"
  else special o decl

private def htmlMisc (o : Opts) (t : Tok) : String :=
  match t.kind with
  | .comment => special o (rawOr t ("<!--" ++ t.value ++ "-->"))
  | .cdata => special o (rawOr t ("<![CDATA[" ++ t.value ++ "]]>"))
  | .directive => htmlDirective o t
  | .pi => special o (rawOr t ("<?" ++ piBody t ++ "?>"))
  | _ => ""

-- In XML the delimiter after the attributes is pending until we know whether
-- the element has content. A syntax error does not flush that delimiter.
private structure Layout where
  chunks : List String := []
  depth : Nat := 0
  pending : Bool := false
  -- A comment flushes the delimiter but does not cancel XML empty-tag folding.
  collapse : Bool := false
  breakClose : Bool := false
  afterText : Bool := false
  badPI : Bool := false

private def put (s : Layout) (chunk : String) : Layout :=
  { s with chunks := chunk :: s.chunks }

private def flush (s : Layout) (o : Opts) : Layout :=
  if s.pending then { put s (tag o ">") with pending := false } else s

private def childLine (s : Layout) (o : Opts) : String :=
  if s.depth == 0 then "" else newLine o s.depth

private def commentAt (o : Opts) (s : Layout) (body : String) (align : Bool := true) : Layout :=
  let before := if s.afterText then "" else childLine s o
  let after := if s.depth == 0 then newLine o 0 else ""
  let sep := if o.color then "\x1b[0m" ++ before ++ "\x1b[94m" else before
  let body := if align then body.replace "\n" sep else body
  put (flush s o) (before ++ body ++ after)

private def renderStep (html : Bool) (o : Opts) (s : Layout) (t : Tok) : Layout :=
  let t := if !html && t.kind == .cdata then {t with kind := .txt} else t
  match t.kind with
  | .doc => s
  | .txt =>
    let data := textAt o s.depth t.value
    let data := if !html && (data.contains '<' || data.contains '&') then "<![CDATA[" ++ data ++ "]]>" else data
    if data.isEmpty then s else
      { put (flush s o) data with collapse := false, afterText := true, breakClose := html && s.breakClose }
  | .start =>
    let single := t.single || (html && isVoid t.name)
    let delim := if single then tag o "/>" else if html then tag o ">" else ""
    let s := put (flush s o) (childLine s o ++ tagHead html o t ++ delim)
    { s with depth := if single then s.depth else s.depth + 1
             pending := !single && !html
             collapse := !single && !html
             afterText := false
             breakClose := single && (!html || s.breakClose) }
  | .stop =>
    let depth := s.depth - 1
    let name := if html then t.name.toLower else t.name
    let chunk := if s.collapse then tag o "/>" else
      (if s.breakClose then newLine o depth else "") ++ tag o ("</" ++ name ++ ">")
    { put s chunk with depth, pending := false, collapse := false, afterText := false, breakClose := true }
  | .comment | .pi | .directive | .cdata =>
    if html then commentAt o s (htmlMisc o t) (!(t.kind == .directive && t.value.toLower.startsWith "doctype")) else
    match t.kind with
    | .pi =>
      let (body, valid) := xmlPI o t
      { put s body with badPI := !valid }
    | .directive =>
      let after := if s.afterText then "" else newLine o s.depth
      put s (tag o "<!" ++ t.value ++ tag o ">" ++ after)
    | .comment => commentAt o s (special o "<!--" ++ special o t.value ++ special o "-->")
    | _ => s

private def run (html : Bool) (o : Opts) : Layout → List Tok → Layout
  | s, [] => s
  | s, t :: rest =>
    let next := renderStep html o s t
    if next.badPI then next else run html o next rest

private def render (html : Bool) (o : Opts) (ts : List Tok) : Result :=
  let s := run html o {} ts
  let out := String.join s.chunks.reverse
  if s.badPI then
    { out, err := "panic: runtime error: index out of range [1] with length 1\n", written := out.length, code := 2 }
  else ok out

private def finish (r : Result) : Result :=
  if r.code == 0 then { r with out := r.out ++ "\n" } else r

def formatXmlPrefix (o : Opts) (ts : List Tok) : Result := render false o ts

def formatXml (o : Opts) (ts : List Tok) : Result := finish (formatXmlPrefix o ts)

theorem formatXml_out_eq_prefix (o : Opts) (ts : List Tok) (h : (formatXmlPrefix o ts).code = 0) :
    (formatXml o ts).out = (formatXmlPrefix o ts).out ++ "\n" := by
  simp [formatXml, finish, h]

theorem formatXml_eq_prefix_of_error (o : Opts) (ts : List Tok) (h : (formatXmlPrefix o ts).code ≠ 0) :
    formatXml o ts = formatXmlPrefix o ts := by
  simp [formatXml, finish, h]

def formatHtml (o : Opts) (ts : List Tok) : Result := finish (render true o ts)

end Xq.Format
