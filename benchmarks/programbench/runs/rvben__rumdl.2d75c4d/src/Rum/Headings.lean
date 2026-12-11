import Rum.Types
namespace Rum.Headings
open Rum.Types

private def numberOpt (d : Doc) (key : String) (fallback := 1) : Nat :=
  (get d.opts key).toNat?.getD fallback

private def hashes (n : Nat) := repeatStr "#" n

private def leading (s : String) : Nat := s.length - (lstrip s).length

private def hashCount (s : String) : Nat :=
  (s.toList.takeWhile (· == '#')).length

-- Keep the raw opening/closing runs for spacing diagnostics. A closing
-- run without a separator is part of the title for the structural rules.
private structure Heading where
  line : Line
  level : Nat
  title : String
  style : String
  left : Nat
  right : Nat := 0
  closing : Nat := 0
  inner : String := ""

private def Heading.start (h : Heading) :=
  if h.style == "setext" then h.line.indent else h.line.indent + h.level + h.left

private def Heading.col (h : Heading) :=
  if h.title.isEmpty then 1 else h.start + 1

private def Heading.lastLine (h : Heading) :=
  if h.style == "setext" then h.line.no + 1 else h.line.no

private def Heading.pad (h : Heading) := firstN h.line.text h.line.indent

private def atx? (l : Line) : Option Heading := do
  let s := strip l.text
  let n := hashCount s
  guard (n > 0 && n <= 6)
  let rest := cut s n
  if rest.isEmpty then return {line := l, level := n, title := "", style := "atx", left := 1}
  let a := leading rest
  let k := (rest.toList.reverse.takeWhile (· == '#')).length
  let mid := firstN rest (rest.length - k)
  let b := mid.length - (rstrip mid).length
  let closed := k > 0 && b > 0
  return { line := l, level := n, title := if closed then strip mid else strip rest
           style := if closed then "atx-closed" else "atx"
           left := a, right := b, closing := k, inner := strip mid }

private def underline (s : String) : Nat :=
  let line := strip s
  if line.isEmpty then 0
  else if line.toList.all (· == '=') then 1
  else if line.toList.all (· == '-') then 2
  else 0

private def parse (d : Doc) (l : Line) : Option Heading := do
  guard (!l.skip && !l.blank && l.indent < 4)
  if let some h := atx? l then return h
  let title := strip l.text
  guard (!(title.startsWith "#" || title.startsWith ">" || title.startsWith "- " ||
           title.startsWith "* " || title.startsWith "+ " || underline title != 0))
  let under := d.line (l.no + 1)
  guard (!under.skip && under.indent < 4)
  let n := underline under.text
  guard (n != 0)
  return { line := l, level := n, title, style := "setext", left := 0 }

private def atxText (n : Nat) (s : String) : String :=
  if s.isEmpty then hashes n else hashes n ++ " " ++ s

private def render (h : Heading) (style : String) : String :=
  if h.title.isEmpty then ""
  else if style == "setext" then
    h.title ++ "\n" ++ repeatStr (if h.level == 1 then "=" else "-") h.title.length
  else h.pad ++ atxText h.level h.title ++
    (if style == "atx-closed" then " " ++ hashes h.level else "")

private def styleName (style : String) (level : Nat) : String :=
  if style == "atx-closed" then "# Heading #"
  else if style == "setext" then
    "Heading (underlined with " ++ (if level == 1 then "=" else "-") ++ ")"
  else "# Heading"

private def preferred (d : Doc) (hs : List Heading) : String := Id.run do
  let style := (get d.opts "MD003.style" "consistent").toLower.replace "_" "-"
  if style != "consistent" then return style
  let a := hs.countP (·.style == "atx")
  let b := hs.countP (·.style == "atx-closed")
  let c := hs.length - a - b
  if c > a && c > b then return "setext"
  return if b > a then "atx-closed" else "atx"

private def styleAt (style : String) (n : Nat) : String :=
  if style.startsWith "setext" then
    if n <= 2 then "setext"
    else if style.endsWith "closed" then "atx-closed" else "atx"
  else style

private def indentation (h : Heading) : List Issue := Id.run do
  let l := h.line
  let mut out := []
  if l.indent != 0 then
    let unit := if l.indent == 1 then "space" else "spaces"
    out := warn 23 l 1 s!"Heading should not be indented by {l.indent} {unit}"
      (edit l 0 l.indent "") :: out
  return out

private def spacing (h : Heading) : List Issue := Id.run do
  let l := h.line
  let mut out := []
  if h.style == "setext" then return out
  let pos := l.indent + h.level
  let start := hashes h.level
  let close := hashes h.closing
  let both := s!"(with {start} at start and end)"
  if h.left == 0 then
    out := warn 18 l (pos + 1) s!"No space after {start} in heading"
      (whole l (firstN l.text pos ++ " " ++ cut l.text pos)) :: out
  else if h.left > 1 then
    out := warn 19 l (pos + 1) s!"Multiple spaces ({h.left}) after {start} in heading"
      (edit l pos h.left " ") :: out
  if h.closing == 0 || h.inner.isEmpty || h.inner.endsWith "\\" then return out
  if h.right == 0 && h.closing != h.level then return out
  let fix := whole l (h.pad ++ start ++ " " ++ h.inner ++ " " ++ close)
  if h.left == 0 || h.right == 0 then
    let msg := if h.left == 0 && h.right == 0 then
        s!"Missing space inside hashes on closed heading {both}"
      else if h.left == 0 then s!"Missing space after {start} at start of closed heading"
      else s!"Missing space before {close} at end of closed heading"
    let col := if h.left == 0 then pos + 1 else h.start + h.inner.length
    out := warn 20 l col msg fix :: out
  if h.left > 1 || h.right > 1 then
    let msg := if h.left > 1 && h.right > 1 then
        s!"Multiple spaces ({h.left} at start, {h.right} at end) inside hashes on closed heading {both}"
      else if h.left > 1 then s!"Multiple spaces ({h.left}) after {start} at start of closed heading"
      else s!"Multiple spaces ({h.right}) before {close} at end of closed heading"
    out := warn 21 l 1 msg fix :: out
  return out

private def blankIssues (d : Doc) (h : Heading) (above : Bool) : List Issue := Id.run do
  let side := if above then "above" else "below"
  let opt := csv (get d.opts ("MD022.lines-" ++ side) "1")
  let count := (opt[h.level-1]?.getD (opt.headD "1")).toNat?.getD 1
  let mut missing := count
  for i in [:count] do
    let no := if above then h.line.no - 1 - i else h.lastLine + 1 + i
    if no == 0 || no > d.lines.size then return []
    let near := d.line no
    if near.kind == "front" || (above && near.kind == "comment") then return []
    if !above && i == 0 then
      let t := lstrip near.text
      let ol := String.ofList (t.toList.dropWhile Char.isDigit)
      if near.kind == "open" || ["- ","+ ","* "].any (fun p => t.startsWith p) ||
          (ol.length < t.length && (ol.startsWith ". " || ol.startsWith ") ")) then return []
    if !near.blank then break
    missing := missing - 1
  if missing == 0 then return []
  let atLine := if above then h.line else d.line (h.lastLine + 1)
  let unit := if count == 1 then "line" else "lines"
  return [warn 22 h.line 1 s!"Expected {count} blank {unit} {side} heading"
    (edit atLine 0 0 (repeatStr "\n" missing))]

private def punctuation (d : Doc) (h : Heading) : List Issue := Id.run do
  let chars := get d.opts "MD026.punctuation" ".,;:!。，；：！"
  let some c := h.title.toList.getLast? | return []
  if !chars.toList.contains c then return []
  let n := (h.title.toList.reverse.takeWhile (fun ch => chars.toList.contains ch)).length
  let col := h.start + h.title.length - n + 1
  let newText :=
    if h.left == 0 && h.style != "setext" then h.line.text
    else if h.style == "atx-closed" then firstN h.line.text (col-1) ++ cut h.line.text (col+n-1)
    else firstN h.line.text (col-1)
  return [warn 26 h.line col s!"Heading '{h.title}' ends with punctuation '{c}'"
    (whole h.line newText)]

-- YAML, TOML and JSON front matter are already marked by the caller.
private def frontTitle (d : Doc) (key : String) : Bool :=
  let pattern := get d.opts key "title"
  !pattern.isEmpty && pattern != "false" && d.lines.any fun l =>
    if l.kind != "front" then false else
    let s := ((strip l.text).replace "\"" "").replace "'" ""
    let name := strip (((s.replace "=" ":").splitOn ":").headD "")
    (s.contains ':' || s.contains '=') &&
      (name.toLower == pattern.toLower ||
        (name.toLower == "title" && (pattern == "true" || pattern.toLower.contains "title")))

private def firstHeading (d : Doc) (hs : List Heading) : List Issue := Id.run do
  if frontTitle d "MD041.front-matter-title" then return []
  let level := numberOpt d "MD041.level"
  let mdx := get d.opts "flavor" == "mdx" || d.path.endsWith ".mdx"
  let some l := d.lines.find? (fun l =>
    !l.blank && l.kind != "front" && l.kind != "comment" &&
    !(mdx && (l.text.startsWith "import " || l.text.startsWith "export "))) | return []
  if let some h := hs.head? then
    if h.line.no == l.no && h.level == level then return []
  if hashCount (strip l.text) == level then return []
  if (lstrip l.text).toLower.startsWith s!"<h{level}>" then return []
  return [warn 41 l 1 s!"First line in file should be a level {level} heading"]

private def isWildcard (s : String) : Bool := s == "*" || s == "+" || s == "?"

private def requiredHeadings (d : Doc) (hs : List Heading) : List Issue := Id.run do
  let mut expected := csv (get d.opts "MD043.headings" (get d.opts "MD043.headers"))
  if expected.isEmpty then return []
  let sensitive := get d.opts "MD043.match-case" == "true"
  let mut wildcard := false
  for h in hs do
    let actual := atxText h.level h.title
    let first := expected.headD ""
    if isWildcard first then
      expected := expected.drop 1
      wildcard := true
      if first == "+" then continue
    let want := expected.headD ""
    if want.isEmpty && wildcard then return []
    if actual == want || (!sensitive && actual.toLower == want.toLower) then
      expected := expected.drop 1
      wildcard := false
    else if !wildcard then
      if want.isEmpty then return [warn 43 h.line 1 s!"Unexpected heading: '{actual}'"]
      return [warn 43 h.line 1 s!"Expected heading '{want}', found '{actual}'"]
  if let some want := expected.find? (fun s => !isWildcard s) then
    return [warn 43 (d.line d.lines.size) 1 s!"Missing required heading: '{want}'"]
  return []

private def capitalizeWords (s : String) (titleCase : Bool) : String := Id.run do
  let words := s.splitOn " "
  let minor := ["a", "an", "and", "as", "at", "but", "by", "for", "in", "nor", "of",
                "on", "or", "the", "to", "with"]
  let mut out := []
  for w in words, i in [:words.length] do
    let beginWord := i == 0 || (titleCase &&
      (i + 1 == words.length || !minor.contains w.toLower))
    let v := if beginWord then w.capitalize
             else if titleCase then w.toLower else w
    out := v :: out
  return String.intercalate " " out.reverse

private def capitalization (d : Doc) (h : Heading) : List Issue := Id.run do
  let style := (get d.opts "MD063.style" "title-case").toLower.replace "_" "-"
  if style.isEmpty || h.title.isEmpty then return []
  let wanted := match style with
    | "title" | "title-case" => capitalizeWords h.title true
    | "sentence" | "sentence-case" => capitalizeWords h.title false
    | "lowercase" | "lower" => h.title.toLower
    | "uppercase" | "upper" => h.title.toUpper
    | _ => h.title
  if wanted == h.title then return []
  let label := style.replace "-" " "
  return [warn 63 h.line h.col s!"Heading should use {label}: '{h.title}' -> '{wanted}'"
    (whole h.line (firstN h.line.text h.start ++ wanted ++ cut h.line.text (h.start+h.title.length)))]

-- A numeric issue reference like '#123' can trigger the spacing check
-- without introducing a new section into the outline.
private def isSection (h : Heading) : Bool :=
  h.style == "setext" || h.left != 0 || h.level > 1 || (h.title.toList.head?.map Char.isUpper).getD false

private def outline (d : Doc) (hs : List Heading) : List Issue := Id.run do
  let style := preferred d hs
  let top := numberOpt d "MD025.level"
  let siblings := get d.opts "MD024.siblings-only"
    (get d.opts "MD024.allow-different-nesting" "true") == "true"
  let mut haveTop := has d.opts "MD025.front-matter-title" && frontTitle d "MD025.front-matter-title"
  let mut prev := 0
  let mut parents : List Heading := []
  let mut seen : Std.HashSet (Nat × String) := {}
  let mut out := []
  for h in hs do
    let l := h.line
    if prev > 0 && h.level > prev + 1 then
      let msg := s!"Expected heading level {prev + 1}, but found heading level {h.level}"
      out := warn 1 l 1 msg (whole l (h.pad ++ atxText (prev + 1) h.title)) "error" :: out
    prev := h.level
    let target := styleAt style h.level
    if target != h.style then
      let expected := if target == "setext" then "Heading\n" ++ repeatStr (if h.level == 1 then "=" else "-") 7
        else styleName target h.level
      let msg := s!"Heading style should be {expected}, found {styleName h.style h.level}"
      out := warn 3 l 1 msg (whole l (render h target)) :: out
    -- Preserve numeric rule order for coincident spans. Both sides
    -- of a heading may independently request a blank line.
    out := spacing h ++ out
    out := blankIssues d h false ++ blankIssues d h true ++ out
    out := indentation h ++ out
    parents := parents.dropWhile (fun p => p.level >= h.level)
    let parentNo := if siblings then (parents.head?.map (·.line.no)).getD 0 else 0
    let key := (parentNo, h.title)
    if seen.contains key && !h.title.isEmpty then
      out := warn 24 l h.col s!"Duplicate heading: '{h.title}'." none "error" :: out
    seen := seen.insert key
    parents := h :: parents
    if h.level == top then
      if haveTop then
        let msg := s!"Multiple top-level headings (level {top}) in the same document"
        out := warn 25 l h.col msg (whole l (h.pad ++ atxText (top + 1) h.title)) "error" :: out
      haveTop := true
    out := capitalization d h ++ punctuation d h ++ out
  return out.reverse

def check (d : Doc) : List Issue :=
  let parsed := d.lines.toList.filterMap (parse d)
  let hs := parsed.filter isSection
  outline d hs ++ (parsed.filter (!isSection ·)).flatMap spacing ++
    firstHeading d hs ++ requiredHeadings d hs

end Rum.Headings
