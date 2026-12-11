import Rum.Types
namespace Rum.Extras
open Rum.Types

private abbrev Chars := Array Char

private def atC (xs : Chars) (i : Nat) := xs[i]?.getD ' '

private def part (xs : Chars) (a b : Nat) : String :=
  String.ofList (xs.extract a b).toList

private def wordC (c : Char) : Bool := c.isAlphanum || c == '_'

-- Length of an uninterrupted delimiter.
private def runLen (xs : Chars) (i : Nat) : Nat := Id.run do
  let mut n := 0
  for j in [i:xs.size] do
    if atC xs j != atC xs i then break
    n := n+1
  return n

private def closeTicks (xs : Chars) (start n : Nat) : Option Nat := Id.run do
  let mut skip := start
  for j in [start:xs.size] do
    if j < skip || atC xs j != '`' then continue
    let k := runLen xs j
    if k == n then return some j
    skip := j+k
  return none

private structure Span where
  start : Nat
  stop : Nat
  mark : String
  body : String
  deriving Inhabited

private def spans (xs : Chars) : List Span := Id.run do
  let mut skip := 0
  let mut stack : List (String × Nat) := []
  let mut found : List Span := []
  for i in [0:xs.size] do
    if i < skip then continue
    let c := atC xs i
    if c == '\\' then
      skip := i+2
      continue
    if c != '*' && c != '_' && c != '`' then continue
    let n := runLen xs i
    skip := i+n
    let m := part xs i skip
    if c == '`' then
      if let some j := closeTicks xs skip n then
        found := ⟨i, j+n, m, part xs skip j⟩ :: found
        skip := j+n
      continue
    if n > 3 then continue
    let left := if i == 0 then ' ' else atC xs (i-1)
    let right := atC xs skip
    if c == '_' && wordC left && wordC right then continue
    let opening := stack.find? (·.1 == m)
    if let some (_,a) := opening then
      let body := part xs (a+n) i
      if !(strip body).isEmpty && (!wordC right || (!left.isWhitespace && c == '*')) then
        found := ⟨a,skip,m,body⟩ :: found
        stack := stack.filter (·.2 < a)
        continue
    if skip == xs.size || (wordC left && (right.isWhitespace || c == '_')) then continue
    if c == '*' && n == 1 && right.isWhitespace && (strip (part xs 0 i)).isEmpty then
      continue
    stack := (m,i) :: stack
  return found.mergeSort (fun a b => a.start <= b.start)

private structure Style where
  em : String
  strong : String

private def styleVal (s : String) :=
  if s == "asterisk" || s == "*" || s == "**" then "*"
  else if s == "underscore" || s == "_" || s == "__" then "_"
  else if s == "any" then "any" else ""

private def inlineRules (d : Doc) (l : Line) (st : Style) (ss : List Span) :
    Style × Array Issue := Id.run do
  let mut style := st
  let mut out := #[]
  for s in ss do
    let m := s.mark
    let t := strip s.body
    let col := s.start + 1
    let fix := fun r => edit l s.start (s.stop - s.start) r
    if t.isEmpty then continue
    if m.startsWith "`" then
      if t != s.body && !(s.body.startsWith " " && s.body.endsWith " ") &&
          !t.startsWith "`" && !t.endsWith "`" then
        out := out.push (warn 38 l col "Spaces inside code span elements" (fix (m ++ t ++ m)))
      continue
    let raw := m ++ s.body ++ m
    if s.body != t then
      out := out.push (warn 37 l col ("Spaces inside emphasis markers: \"" ++ raw ++ "\"")
        (fix (m ++ t ++ m)))
    else if raw == strip l.text && l.indent < 4 &&
        !(t.toList.any fun c => c == '*' || c == '_') &&
        !(get d.opts "MD036.punctuation" ".,;:!?。，；：！？").toList.contains (t.toList.getLastD ' ') then
      let fix := if get d.opts "MD036.fix" == "true" then
          whole l (repeatStr "#" ((get d.opts "MD036.heading-level").toNat?.getD 2) ++ " " ++ t)
        else none
      out := out.push (warn 36 l col ("Emphasis used instead of a heading: '" ++ t ++ "'") fix)
    if m.length > 2 then continue
    let strong := m.length == 2
    let want := if strong then style.strong else style.em
    let ch := firstN m 1
    if want == "" then
      style := if strong then { style with strong := ch } else { style with em := ch }
    else if want != "any" && want != ch then
      let use := repeatStr want m.length
      let what := if strong then "Strong emphasis" else "Emphasis"
      out := out.push (warn (if strong then 50 else 49) l col
        (what ++ " should use " ++ use ++ " instead of " ++ m)
        (fix (use ++ s.body ++ use)))
  return (style,out)

private def names (d : Doc) (l : Line) (xs : Chars) (ss : List Span)
    (proper : List String) : Array Issue := Id.run do
  let mut out := #[]
  for name in proper do
    let n := name.length
    if n == 0 || n > xs.size || !l.text.toLower.contains name.toLower then continue
    for i in [0:xs.size-n+1] do
      if i > 0 && wordC (atC xs (i-1)) || wordC (atC xs (i+n)) then continue
      let got := part xs i (i+n)
      if got == name || got.toLower != name.toLower then continue
      if get d.opts "MD044.code-blocks" == "false" &&
          ss.any (fun s => s.mark.startsWith "`" && s.start <= i && i < s.stop) then continue
      let prev := (part xs 0 i).splitOn " " |>.getLastD ""
      if prev.contains "://" || prev.contains "](" then continue
      out := out.push (warn 44 l (i+1)
        ("Proper name '" ++ got ++ "' should be '" ++ name ++ "'") (edit l i n name))
  return out

private structure Note where
  id : String
  line : Line
  isDef : Bool
  emptyBody : Bool
  deriving Inhabited

private def notes (d : Doc) (l : Line) (xs : Chars) (ss : List Span) :
    Array Note := Id.run do
  let mut out := #[]
  if !l.text.contains "[^" then return out
  for i in [0:xs.size] do
    if atC xs i != '[' || atC xs (i+1) != '^' || (i > 0 && atC xs (i-1) == '\\') then continue
    if ss.any (fun s => s.mark.startsWith "`" && s.start <= i && i < s.stop) then continue
    let mut j := i+2
    for k in [i+2:xs.size] do
      let c := atC xs k
      if c.isWhitespace || c == ']' || c == '[' then break
      j := k+1
    if j == i+2 || atC xs j != ']' then continue
    let defn := i == l.indent && atC xs (j+1) == ':'
    let mut emptyBody := defn && (strip (part xs (j+2) xs.size)).isEmpty
    if emptyBody then
      for k in [l.no:d.lines.size] do
        let next := d.lines[k]!
        if !next.blank then
          emptyBody := next.indent < 4 && !next.text.startsWith "\t"
          break
    out := out.push ⟨part xs i (j+1),l,defn,emptyBody⟩
  return out

private def noteRules (ns : Array Note) : Array Issue := Id.run do
  let mut out := #[]
  let mut defs : List Note := []
  let mut refs : List String := []
  for n in ns do
    if n.isDef then
      if let some f := defs.find? (·.id == n.id) then
        out := out.push (warn 66 n.line 1 ("Duplicate footnote definition '" ++ n.id ++
          "' (first defined on line " ++ toString f.line.no ++ ")") none "error")
      else
        defs := n :: defs
      if n.emptyBody then
        out := out.push (warn 68 n.line 1 ("Footnote definition '" ++ n.id ++ "' is empty") none "error")
    else if !refs.contains n.id then
      refs := n.id :: refs
  for n in ns do
    if !n.isDef && !defs.any (·.id == n.id) then
      out := out.push (warn 66 n.line 1 ("Footnote reference '" ++ n.id ++
        "' has no corresponding definition") none "error")
  let mut expected := refs.reverse
  for n in defs.reverse do
    let pre := "Footnote definition '" ++ n.id ++ "'"
    if !refs.contains n.id then
      out := out.push (warn 66 n.line 1 (pre ++ " is never referenced") none "error")
      continue
    if let some e := expected.head? then
      if e != n.id then
        out := out.push (warn 67 n.line 1 (pre ++ " is out of order; expected '" ++ e ++
          "' next (based on reference order)") )
    expected := ((expected.dropWhile (· != n.id)).drop 1)
  return out

private structure Row where
  line : Line
  left : Bool
  right : Bool
  cells : List String
  deriving Inhabited

private def row? (l : Line) : Option Row := Id.run do
  if l.skip || l.indent >= 4 || !l.text.contains "|" then return none
  let a := (strip l.text).toList.toArray
  let mut skip := 0
  let mut start := 0
  let mut fields := #[]
  for i in [0:a.size] do
    if i < skip then continue
    match atC a i with
    | '\\' => skip := i+2
    | '`' =>
      let n := runLen a i
      skip := (closeTicks a (i+n) n).getD i + n
    | '|' =>
      fields := fields.push (strip (part a start i))
      start := i+1
    | _ => continue
  if fields.isEmpty then return none
  let left := atC a 0 == '|'
  let right := start == a.size
  if !right then fields := fields.push (strip (part a start a.size))
  let cells := fields.toList.drop (if left then 1 else 0)
  return some ⟨l,left,right,cells⟩

private def separator (r : Row) : Bool :=
  !r.cells.isEmpty && r.cells.all fun s =>
    let t := if s.startsWith ":" then cut s 1 else s
    let t := if t.endsWith ":" then firstN t (t.length-1) else t
    !t.isEmpty && t.toList.all (· == '-')

private def pipeStyle (header : Row) (key : String) : Bool × Bool × String :=
  let (a,b) := match key.replace "-" "_" with
    | "leading_and_trailing" | "both" => (true,true)
    | "no_leading_or_trailing" | "none" => (false,false)
    | "leading_only" | "leading" => (true,false)
    | "trailing_only" | "trailing" => (false,true)
    | _ => (header.left,header.right)
  (a,b,if a && b then "leading and trailing" else if a then "leading only"
    else if b then "trailing only" else "no leading or trailing")

private def rePipe (r : Row) (left right : Bool) : String :=
  let s := strip r.line.text
  let s := if r.left && !left then lstrip (cut s 1)
           else if !r.left && left then "| " ++ s else s
  let s := if r.right && !right then rstrip (firstN s (s.length-1))
           else if !r.right && right then s ++ " |" else s
  firstN r.line.text r.line.indent ++ s

private def render (r : Row) (fields : List String) (compact : Bool := false) : String :=
  let space := if compact then "" else " "
  firstN r.line.text r.line.indent ++
    (if r.left then "|" ++ space else "") ++
    String.intercalate (space ++ "|" ++ space) fields ++
    (if r.right then space ++ "|" else "")

private def fitRow (r : Row) (n : Nat) (sep : Bool) : String :=
  if r.cells.length == n then r.line.text else
    render r (r.cells.take n ++ List.replicate (n-r.cells.length) (if sep then "---" else ""))

private def alignTable (rows : Array Row) (n : Nat) (style : String) : List String := Id.run do
  let mut widths := Array.replicate n 3
  for r in rows do
    for cell in r.cells, i in [0:n] do
      widths := widths.set! i (max widths[i]! cell.length)
  let sep := rows[1]!.cells.toArray
  let mut result := #[]
  for r in rows, j in [0:rows.size] do
    let mut fields := #[]
    for cell in r.cells, i in [0:n] do
      let a := sep[i]!.startsWith ":"
      let b := sep[i]!.endsWith ":"
      let w := if style == "aligned" then widths[i]! else cell.length
      if j == 1 then
        fields := fields.push ((if a then ":" else "") ++
          repeatStr "-" (w - a.toNat - b.toNat) ++ (if b then ":" else ""))
      else
        let pad := w - cell.length
        let before := if a && b then pad / 2 else if b then pad else 0
        fields := fields.push (repeatStr " " before ++ cell ++ repeatStr " " (pad-before))
    result := result.push (render r fields.toList (style == "tight"))
  return result.toList

private def tableRules (d : Doc) (rows : Array Row) : Array Issue := Id.run do
  let h := rows[0]!
  let first := h.line
  let last := rows.back!.line
  let n := h.cells.length
  let endPos := if last.no < d.lines.size then (d.line (last.no+1)).offset else d.src.utf8ByteSize
  let eol := if d.src.contains "\r\n" then "\r\n" else "\n"
  let fix := fun (lines : List String) =>
    some (Fix.mk first.offset endPos (String.intercalate eol lines ++
      if last.no < d.lines.size then eol else ""))
  let mut out := #[]
  if !(d.line (first.no-1)).blank then
    out := out.push (warn 58 first 1 "Missing blank line before table" (edit first 0 0 eol))
  if !(d.line (last.no+1)).blank then
    out := out.push (warn 58 last (last.text.length+1) "Missing blank line after table"
      (edit last last.text.length 0 eol))
  let key := get d.opts "MD055.style"
  let (a,b,label) := pipeStyle h key
  let wrong := rows.filter (fun r => r.left != a || r.right != b)
  if key != "any" && !wrong.isEmpty then
    let f := fix (rows.toList.map (rePipe · a b))
    for r in wrong do
      out := out.push (warn 55 r.line 1 ("Table pipe style should be " ++ label) f)
  let bad := rows.filter (·.cells.length != n)
  if !bad.isEmpty then
    let f := fix (rows.toList.map fun r => fitRow r n (r.line.no == first.no+1))
    for r in bad do
      out := out.push (warn 56 r.line 1 ("Table row has " ++ toString r.cells.length ++
        " cells, but expected " ++ toString n) f)
  else
    let style := get d.opts "MD060.style"
    if ["aligned","compact","tight"].contains style then
      let formatted := alignTable rows n style
      if formatted != rows.toList.map (·.line.text) then
        for r in rows, s in formatted do
          if r.line.text != s then
            out := out.push (warn 60 r.line 1 ("Table columns should be " ++ style) (fix formatted))
  return out

private def tables (d : Doc) : Array Issue := Id.run do
  let mut out := #[]
  let mut next := 1
  for i in [1:d.lines.size] do
    if i < next then continue
    let delim := d.line (i+1)
    if !delim.text.contains "-" then continue
    let some sep := row? delim | continue
    if !separator sep then continue
    let some h := row? (d.line i) | continue
    if h.cells.isEmpty || separator h then continue
    let mut rows := #[h,sep]
    for k in [i+1:d.lines.size] do
      let some body := row? d.lines[k]! | break
      rows := rows.push body
    out := out ++ tableRules d rows
    next := i + rows.size
  return out

private def frontmatter (d : Doc) : Array Issue := Id.run do
  if (d.line 1).kind != "front" then return #[]
  let front := d.lines.toList.takeWhile (·.kind == "front")
  let last := front.getLastD default
  let mut out := #[]
  if last.no > 1 && !(d.line (last.no + 1)).blank then
    let nl := if d.src.contains "\r\n" then "\r\n" else "\n"
    out := out.push (warn 71 last 1 "Missing blank line after frontmatter"
      (edit last last.text.length 0 nl))
  if get d.opts "MD072.enabled" == "true" then
    let keys := front.filter fun l => l.indent == 0 && l.text.contains ':'
    let keyName := fun (l : Line) => (l.text.splitOn ":").headD ""
    let sorted := keys.mergeSort fun a b => (keyName a).toLower <= (keyName b).toLower
    for a in keys, b in sorted do
      if a.no != b.no then
        let rest := d.lines.toList.drop front.length
        let body := String.intercalate "\n" (["---"] ++ sorted.map Line.text ++ ["---"] ++ rest.map Line.text)
        let fix := if keys.length+2 == front.length then some (Fix.mk 0 d.src.utf8ByteSize body) else none
        out := out.push (warn 72 a 1 s!"YAML frontmatter keys are not sorted alphabetically: '{keyName b}' should come before '{keyName a}'" fix)
        break
  for key in csv (get d.opts "MD072.required-keys") do
    if !front.any (fun l => l.text.startsWith (key ++ ":") || l.text.startsWith (key ++ " =")) then
      out := out.push (warn 72 (d.line 1) 1 ("Missing required frontmatter key: " ++ key))
  return out

private def toc (d : Doc) : Array Issue := Id.run do
  let some start := d.lines.find? (fun l => strip l.text.toLower == "<!-- toc -->") | return #[]
  let some stop := d.lines.find? (fun l => start.no < l.no &&
    ["<!-- /toc -->","<!-- tocstop -->","<!-- endtoc -->"].contains (strip l.text.toLower)) | return #[]
  let mut items := #[]
  let mut slugs : List String := []
  let mut actual := #[]
  let minLevel := (get d.opts "MD073.min-depth").toNat?.getD 2
  let maxLevel := (get d.opts "MD073.max-depth").toNat?.getD 6
  for l in d.lines do
    if start.no < l.no && l.no < stop.no then
      if !l.blank then actual := actual.push (strip l.text)
    else if !l.skip && l.text.startsWith "#" then
      let level := (l.text.toList.takeWhile (· == '#')).length
      if level < minLevel || level > maxLevel || !(cut l.text level).startsWith " " then continue
      let title := strip (cut l.text level)
      if title.toLower == "table of contents" then continue
      let base := String.ofList ((title.toLower.toList.filter
        (fun c => wordC c || c == '-' || c == ' ' || c.toNat > 127)).map
        (fun c => if c == ' ' then '-' else c))
      let count := slugs.count base
      slugs := base :: slugs
      let slug := base ++ if count > 0 then "-" ++ toString count else ""
      items := items.push (repeatStr "  " (level-minLevel) ++ "- [" ++ title ++ "](#" ++ slug ++ ")")
  if actual == items.map strip then return #[]
  let rep := "\n" ++ String.intercalate "\n" items.toList ++ "\n\n"
  return #[warn 73 start 1 "Table of contents is out of date"
    (some ⟨(d.line (start.no+1)).offset,stop.offset,rep⟩)]

private def forbidden (l : Line) (xs : Chars) (terms : List String) : Array Issue := Id.run do
  let mut out := #[]
  for term in terms do
    if !l.text.toLower.contains term.toLower then continue
    for i in [0:xs.size] do
      let j := i + term.length
      if i > 0 && wordC (atC xs (i-1)) || wordC (atC xs j) then continue
      if (part xs i j).toLower == term.toLower then
        out := out.push (warn 61 l (i+1) ("Forbidden term: '" ++ term ++ "'"))
  return out

def check (d : Doc) : List Issue := Id.run do
  let mut out := frontmatter d ++ tables d ++ toc d
  let mut style : Style := ⟨styleVal (get d.opts "MD049.style"),styleVal (get d.opts "MD050.style")⟩
  let mut ns := #[]
  let proper := csv (get d.opts "MD044.names")
  let terms := csv (get d.opts "MD061.terms" (get d.opts "MD061.forbidden-terms"))
  for l in d.lines do
    if l.blank then continue
    let xs := l.text.toList.toArray
    if l.skip || l.indent >= 4 then
      if (l.kind == "code" || !l.skip) && get d.opts "MD044.code-blocks" != "false" then
        out := out ++ names d l xs [] proper
      continue
    let ss := spans xs
    let (st,issues) := inlineRules d l style ss
    style := st
    out := out ++ issues ++ names d l xs ss proper ++ forbidden l xs terms
    ns := ns ++ notes d l xs ss
  return (out ++ noteRules ns).toList

end Rum.Extras
