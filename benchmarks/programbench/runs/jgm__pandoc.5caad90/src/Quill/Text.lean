import Quill.Types
import Quill.Html
namespace Quill.Text
open Quill.Types

-- Empty tokens are wrap opportunities. Other strings (including spaces
-- inside code and link destinations) are literal.
private abbrev Flow := List String
private def lit (s : String) : Flow := if s.isEmpty then [] else [s]
private def around (a : String) (x : Flow) (b : String) := lit a ++ x ++ lit b

private def plain (o : Opt) := o.writer == "plain"
private def rst (o : Opt) := o.writer == "rst"
private def org (o : Opt) := o.writer == "org"
private def cm (o : Opt) := o.writer.startsWith "commonmark" || o.writer == "gfm" || o.writer == "markdown_github"
private def md (o : Opt) := !(plain o || rst o || org o)
private def tab (o : Opt) := max 1 ((o.get "tab-stop").toNat?.getD 4)
private def less (w n : Nat) := if w == 0 then 0 else max 1 (w-n)

private def width (s : String) : Nat :=
  s.foldl (fun n c =>
    let u := c.toNat
    if (u >= 768 && u <= 879) || u == 8203 || u == 8205 || u == 65039 then n
    else if (u >= 4352 && u <= 4447) || (u >= 11904 && u <= 42191) ||
      (u >= 44032 && u <= 55203) || (u >= 63744 && u <= 64255) ||
      (u >= 65040 && u <= 65131) || (u >= 65281 && u <= 65376) ||
      (u >= 127744 && u <= 129791) || (u >= 131072 && u <= 262141) then n+2
    else n+1) 0

private def protect (o : Opt) (s : String) : String := Id.run do
  if !md o then return s
  if ["-", "+", "=", ">", "#", "---", "~~~"].contains s ||
      (s.startsWith "#" && s.toList.all (· == '#')) then return "\\" ++ s
  let a := String.ofList (s.toList.takeWhile Char.isDigit)
  if !a.isEmpty && (s == a ++ "." || s == a ++ ")") then
    return a ++ "\\" ++ drop a.length s
  return s

private def layout (o : Opt) (cols : Nat) (xs : Flow) (guardStart := false) : String := Id.run do
  let mut out := ""
  let mut line := ""
  let mut word := ""
  let mut n := 0
  for x in xs ++ [""] do
    if x != "" then word := word ++ x
    else if word != "" then
      for (part,i) in (word.splitOn "\n").zipIdx do
        let w := width part
        if i > 0 || (cols > 0 && n > 0 && n + 1 + w > cols) then
          out := out ++ line ++ "\n"
          line := ""
          n := 0
        if !part.isEmpty then
          if n == 0 then
            line := if guardStart && i == 0 then protect o part else part
            n := width line
          else
            line := line ++ " " ++ part
            n := n + 1 + w
      word := ""
  return out ++ line

private def indent (fst cont s : String) : String :=
  String.intercalate "\n" ((s.splitOn "\n").zipIdx.map fun (l,i) =>
    let p := if i == 0 then fst else cont
    if l.isEmpty then rtrim p else p ++ l)
private def nest (n : Nat) (s : String) := indent (rep n) (rep n) s
private def escQuote (s : String) := (s.replace "\\" "\\\\").replace "\"" "\\\""
private def attrs (a : J) (compact : Bool := false) : String :=
  let xs := (if a.ident == "" then [] else ["#" ++ a.ident]) ++
    a.classes.map ("." ++ ·) ++ a.kvs.map (fun (k,v) => k ++ "=\"" ++ escQuote v ++ "\"")
  if xs.isEmpty then ""
  else if compact && a.ident == "" && a.kvs.isEmpty && a.classes.length == 1 then a.classes.headD ""
  else "{" ++ String.intercalate " " xs ++ "}"
private def htmlAttrs (a : J) : String :=
  let fields := (if a.ident == "" then [] else [("id",a.ident)]) ++
    (if a.classes.isEmpty then [] else [("class",String.intercalate " " a.classes)]) ++ a.kvs
  String.join (fields.map fun (k,v) => " " ++ k ++ "=\"" ++ escapeHtml v ++ "\"")
private def tick (s : String) (n : Nat := 1) : String :=
  rep (max n (1 + ((s.splitToList (· != '`')).foldl (fun m l => max m l.length) 0))) '`'
private def codeInline (o : Opt) (s : String) (a : J) : String :=
  if plain o then s
  else if org o then "=" ++ s ++ "="
  else if rst o then "``" ++ s ++ "``"
  else
    let f := tick s
    let p := if s.startsWith "`" || s.endsWith "`" then " " else ""
    f ++ p ++ s ++ p ++ f ++ (if o.wext "inline_code_attributes" then attrs a else "")

private def unsmart (s : String) :=
  ((((((s.replace "’" "'").replace "‘" "'").replace "“" "\"").replace "”" "\"").replace
    "…" "...").replace "–" "--").replace "—" "---"
private def escape (o : Opt) (s : String) : String := Id.run do
  if plain o || org o then return s
  if rst o then return ((s.replace "\\" "\\\\").replace "*" "\\*").replace "`" "\\`"
  let smart := o.wext "smart"
  let mut out := ""
  let cs := s.toList
  let mut prev := ' '
  for (c,next) in cs.zip (cs.tail ++ [' ']) do
    if smart && "“”‘’…–—".contains c then out := out ++ unsmart (String.singleton c)
    else
      let special := "\\*`[]".contains c ||
        (c == '_' && !(prev.isAlphanum && next.isAlphanum && (cm o || o.wext "intraword_underscores"))) ||
        (c == '>' && !cm o) || (c == '<' && (next.isAlpha || next == '/' || next == '!' || !cm o)) ||
        (c == '&' && (next.isAlpha || next == '#') && s.contains ';') ||
        (c == '$' && o.wext "tex_math_dollars") ||
        (c == '~' && (o.wext "strikeout" || o.wext "subscript")) ||
        (c == '^' && o.wext "superscript") ||
        (c == '|' && o.wext "pipe_tables" && !cm o) ||
        (c == '@' && (o.wext "citations" || o.wext "example_lists") && !prev.isAlphanum) ||
        (smart && (c == '"' || (c == '\'' && !prev.isAlphanum) || (c == '-' && next == '-'))) ||
        (c == '#' && prev == ' ' && !cm o)
      if special then out := out.push '\\'
      out := out.push c
    prev := c
  return out

private def script (up : Bool) (s : String) : String := Id.run do
  let src := if up then "0123456789+-=()abcdefghijklmnoprstuvwxyz"
    else "0123456789+-=()aehijklmnoprstuvx"
  let dst := if up then "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖʳˢᵗᵘᵛʷˣʸᶻ"
    else "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓ"
  let pairs := src.toList.zip dst.toList
  let mut out := ""
  for c in s.toList do
    match pairs.lookup c with
    | none => return (if up then "^(" else "_(") ++ s ++ ")"
    | some d => out := out.push d
  return out

private def math (o : Opt) (display : Bool) (s : String) : String := Id.run do
  if rst o then return if display then "\n.. math::\n\n" ++ nest 3 s else ":math:`" ++ s ++ "`"
  if o.wext "tex_math_gfm" then
    return if display then "\x60\x60\x60 math\n" ++ s ++ "\n\x60\x60\x60" else "$\x60" ++ s ++ "\x60$"
  if plain o && Html.mathFallback s then
    let m := if display then "$$" else "$"
    return m ++ s ++ m
  if !plain o && (o.wext "tex_math_dollars" || org o) then
    let m := if display then "$$" else "$"
    return m ++ s ++ m
  if !plain o && (o.wext "tex_math_single_backslash" || o.wext "tex_math_double_backslash") then
    let m := if o.wext "tex_math_single_backslash" then "\\" else "\\\\"
    return m ++ (if display then "[" else "(") ++ s ++ m ++ (if display then "]" else ")")
  let mut x := s
  for (k,v) in [("\\alpha","α"),("\\beta","β"),("\\gamma","γ"),("\\theta","θ"),("\\pi","π"),
    ("\\infty","∞"),("\\times","×"),("\\sqrt","√"),("\\pm","±"),("\\sum","∑"),
    ("\\cdot","⋅"),("\\leq","≤"),("\\geq","≥"),("\\neq","≠"),("\\int","∫")] do
    x := x.replace k v
  let mut out := ""
  let mut rest := x.toList
  for _ in [:x.length] do
    match rest with
    | [] => break
    | c :: cs =>
      rest := cs
      if c == '^' || c == '_' then
        let group := cs.head? == some '{'
        let arg := if group then cs.tail.takeWhile (· != '}') else cs.take 1
        out := out ++ script (c == '^') (String.ofList arg)
        rest := cs.drop (arg.length + if group then 2 else 0)
      else if "+-=<>".contains c then
        let gap := if c == '+' || c == '-' then " " else " "
        out := out ++ gap ++ String.singleton (if c == '-' then '−' else c) ++ gap
      else if !"{} ".contains c then out := out.push c
  return out

private structure Book where
  notes : List (Nat × List J) := []
  num : Nat := 0
  refs : KV := []
  ids : List String := []
  deriving Inhabited
private abbrev R := StateM Book

private def noteId (o : Opt) (i : Nat) : String :=
  let n := o.get "id-prefix" ++ toString i
  if org o then "[fn:" ++ n ++ "]"
  else if rst o then "[" ++ n ++ "]_"
  else if !plain o && o.wext "footnotes" then "[^" ++ n ++ "]"
  else "[" ++ n ++ "]"

private def link (o : Opt) (j : J) (xs : Flow) : R Flow := do
  let a := j.arg 0
  let image := j.t == "Image"
  let url := ((j.arg 2).idx 0).s
  let title := ((j.arg 2).idx 1).s
  let txt := stringify (j.arg 1)
  if plain o then return if image then around "[" xs "]" else xs
  if org o then
    if image || txt == url then return lit ("[[" ++ url ++ "]]")
    return around ("[[" ++ url ++ "][") xs "]]"
  let atts := if o.wext "link_attributes" && !(a.classes == ["uri"] || a.classes == ["email"]) then attrs a else ""
  let addr := if url.startsWith "mailto:" then drop 7 url else url
  if !image && txt == addr && title == "" && atts == "" &&
      url.contains ':' && !url.contains ' ' then
    return lit (if rst o then addr else "<" ++ addr ++ ">")
  if rst o then
    if image then return lit (".. image:: " ++ url ++ (if txt == "" then "" else "\n   :alt: " ++ txt))
    return around "`" xs (" <" ++ url ++ ">`__")
  let start := if image then "![" else "["
  if !image && url.startsWith "#" && o.wext "implicit_header_references" &&
      url == "#" ++ slug {o with readerExt := o.writerExt} txt && title == "" && atts == "" &&
      (← get).ids.contains (drop 1 url) then return around start xs "[]"
  let target := (if url.contains ' ' then "<" ++ url ++ ">" else url) ++
    (if title == "" then "" else " \"" ++ escQuote title ++ "\"")
  if o.flag "reference-links" && !cm o then
    let target := target ++ (if atts == "" then "" else " " ++ atts)
    let refs := (← get).refs
    let mut k := layout o 0 xs
    let orig := k
    let lower := refs.map (fun (key,v) => (key.toLower,v))
    if let some (prev,_) := refs.find? fun x => x.2 == target then
      k := prev
    if k == "" || ((lower.lookup k.toLower).getD target != target) then
      for i in [:refs.length+1] do
        k := toString (i+1)
        if (lower.lookup k).isNone then break
    if (lower.lookup k.toLower).isNone then modify fun b => {b with refs := (k,target)::b.refs}
    let suf := if k == orig then (if o.wext "shortcut_reference_links" then "" else "[]") else "[" ++ k ++ "]"
    return around start xs ("]" ++ suf)
  return around start xs ("](" ++ target ++ ")" ++ atts)

private def raw (o : Opt) (fmt s : String) (block : Bool) :=
  if plain o then ""
  else if !block && fmt == "html" && o.wext "raw_attribute" then tick s 1 ++ s ++ tick s 1 ++ "{=html}"
  else if fmt == o.writer || (md o && (fmt == "markdown" ||
    (fmt == "html" && o.wext "raw_html") ||
    (["tex","latex"].contains fmt && o.wext "raw_tex"))) then s
  else if o.wext "raw_attribute" then
    let t := tick s (if block then 3 else 1)
    if block then t ++ "{=" ++ fmt ++ "}\n" ++ s ++ "\n" ++ t
    else t ++ s ++ t ++ "{=" ++ fmt ++ "}"
  else ""

private def style (o : Opt) (name html : String) (x : Flow) :=
  if o.wext name && md o then around "~~" x "~~"
  else if o.wext "raw_html" && md o then around ("<" ++ html ++ ">") x ("</" ++ html ++ ">")
  else x

private def inlines (o : Opt) : Nat → List J → R Flow
  | 0, _ => pure []
  | k+1, js => do
    let mut out := #[]
    for j in js do
      let a := j.arg 0
      let b := j.arg 1
      let go := fun (c : J) => inlines o k c.list
      let x ← (do
        match j.t with
        | "Space" => return [""]
        | "SoftBreak" =>
          if o.wrap == "preserve" && !(o.wext "hard_line_breaks") then return ["\n"]
          if o.wext "ignore_line_breaks" then return []
          return [""]
        | "LineBreak" => return [if org o then "\\\\\n" else if !md o || o.wext "hard_line_breaks" then "\n"
            else if o.wext "escaped_line_breaks" || cm o then "\\\n" else "  \n"]
        | "Str" => return lit (escape o j.c.s)
        | "RawInline" => return lit (raw o a.s b.s false)
        | "Code" => return lit (codeInline o b.s a)
        | "Math" => return lit (math o (a.t == "DisplayMath") b.s)
        | "Link" | "Image" => link o j (← go b)
        | "Quoted" =>
          let q := if a.t == "SingleQuote" then ("‘","’") else ("“","”")
          if !plain o && (o.wext "smart" || rst o || org o) then
            return around (unsmart q.1) (← go b) (unsmart q.2)
          return around q.1 (← go b) q.2
        | "Note" =>
          let i := (← get).num + 1
          modify fun st => {st with num := i, notes := (i,j.c.list)::st.notes}
          return [noteId o i]
        | "Cite" =>
          if o.wext "citations" && md o && !o.flag "citeproc" then return lit (stringify b)
          go b
        | "Span" =>
          let inner ← go b
          if a.classes.contains "emoji" || !md o || attrs a == "" then return inner
          if o.wext "bracketed_spans" then return around "[" inner ("]" ++ attrs a)
          if o.wext "raw_html" then return around ("<span" ++ htmlAttrs a ++ ">") inner "</span>"
          return inner
        | _ =>
          let inner ← go j.c
          if j.t == "Superscript" || j.t == "Subscript" then
            let up := j.t == "Superscript"
            let t := if up then "^" else "~"
            if md o && o.wext (if up then "superscript" else "subscript") then
              return [t ++ (layout o 0 inner).replace " " "\\ " ++ t]
            if org o then return around (if up then "^{" else "_{") inner "}"
            if rst o then return around (if up then ":sup:`" else ":sub:`") inner "`"
            if o.wext "raw_html" && md o then return style o "" (if up then "sup" else "sub") inner
            return lit (script up (layout o 0 inner))
          if plain o then
            if j.t == "SmallCaps" then return inner.map String.toUpper
            if j.t == "Strikeout" then return around "~~" inner "~~"
            return inner
          match j.t with
          | "Strong" => let d := if org o then "*" else "**"; return around d inner d
          | "Emph" => let d := if org o then "/" else "*"; return around d inner d
          | "Strikeout" => return if org o then around "+" inner "+" else style o "strikeout" "s" inner
          | "Underline" =>
            if org o then return around "_" inner "_"
            if o.wext "bracketed_spans" then return around "[" inner "]{.underline}"
            return style o "" "u" inner
          | "SmallCaps" =>
            if o.wext "bracketed_spans" then return around "[" inner "]{.smallcaps}"
            if o.wext "raw_html" then return around "<span class=\"smallcaps\">" inner "</span>"
            return inner.map String.toUpper
          | _ => return inner : R Flow)
      out := out ++ x.toArray
    return out.toList

private def codeBlock (o : Opt) (a : J) (s : String) : String := Id.run do
  let lang := a.classes.headD ""
  if org o then
    let t := if lang == "" then "example" else "src"
    return "#+begin_" ++ t ++ (if lang == "" then "" else " " ++ lang) ++ "\n" ++ s ++ "\n#+end_" ++ t
  if rst o then return (if lang == "" then "::" else ".. code:: " ++ lang) ++ "\n\n" ++ nest 3 s
  let info := if o.wext "fenced_code_attributes" then attrs a true else lang
  if !plain o && info != "" && (cm o || ((o.wext "backtick_code_blocks" || o.wext "fenced_code_blocks") &&
      (info != "" || attrs a != ""))) then
    let f := if cm o || o.wext "backtick_code_blocks" then tick s 3 else "~~~"
    return f ++ (if info == "" then "" else " " ++ info) ++ "\n" ++ s ++ "\n" ++ f
  return nest (tab o) s

private def roman (n : Nat) : String := Id.run do
  if n == 0 || n > 3999 then return toString n
  let mut s := ""
  let mut m := n
  for (k,d) in [(1000,"M"),(900,"CM"),(500,"D"),(400,"CD"),(100,"C"),(90,"XC"),
      (50,"L"),(40,"XL"),(10,"X"),(9,"IX"),(5,"V"),(4,"IV"),(1,"I")] do
    s := s ++ String.join (List.replicate (m/k) d)
    m := m%k
  return s

private def marker (o : Opt) (a : J) (i : Nat) : String :=
  let n := i + (if o.wext "startnum" || cm o || plain o then (a.idx 0).n else 1)
  let fancy := o.wext "fancy_lists" || plain o || rst o
  let s := match (a.idx 1).t with
    | "LowerAlpha" | "UpperAlpha" =>
      String.singleton (Char.ofNat ((if (a.idx 1).t == "UpperAlpha" then 65 else 97) + (n-1)%26))
    | "UpperRoman" => roman n
    | "LowerRoman" => (roman n).toLower
    | _ => toString n
  if !fancy then toString n ++ "."
  else match (a.idx 2).t with
    | "OneParen" => s ++ ")"
    | "TwoParens" => "(" ++ s ++ ")"
    | _ => s ++ "."

private abbrev Render := Nat → List J → R String
private def listBlock (o : Opt) (w : Nat) (go : Render) (j : J) : R String := do
  let ordered := j.t == "OrderedList"
  let items := if ordered then (j.arg 1).list else j.c.list
  let loose := items.any (fun i => i.list.any (·.t == "Para"))
  let mut lines := #[]
  for (item,i) in items.zipIdx do
    let m := if ordered then marker o (j.arg 0) i else "-"
    let n := if !ordered || org o || rst o then m.length+1 else max 4 (m.length+1)
    let mut s ← go (less w n) item.list
    if o.wext "task_lists" || org o then
      for (a,b) in [("☐","[ ]"),("☒","[x]"),("☑","[x]")] do
        if s.startsWith a then s := b ++ drop 1 s
    if ["CodeBlock","BulletList","OrderedList"].contains (item.idx 0).t then s := "\n" ++ s
    lines := lines.push (indent (m ++ rep (n-m.length)) (rep n) s)
  return String.intercalate (if loose then "\n\n" else "\n") lines.toList

private def header (o : Opt) (j : J) : R String := do
  let n := (j.arg 0).n
  let a := j.arg 1
  let xs := j.arg 2
  let t := layout o 0 (← inlines o 256 xs.list)
  if plain o then return t
  if org o then return rep n '*' ++ " " ++ t
  if rst o then return t ++ "\n" ++ rep (width t) ("=-~^\"'".toList[n-1]?.getD '-')
  let base := slug {o with readerExt := o.writerExt} (stringify xs)
  let ids := (← get).ids
  let mut key := base
  for i in [:ids.length] do
    if !ids.contains key then break
    key := base ++ "-" ++ toString (i+1)
  modify fun st => {st with ids := (if a.ident == "" then key else a.ident)::ids}
  let attr' := if o.wext "auto_identifiers" && a.ident == key then a.withId "" else a
  let atts := if o.wext "header_attributes" then attrs attr' else ""
  let s := t ++ (if atts == "" then "" else " " ++ atts)
  if n <= 2 && (o.get "markdown-headings" == "setext" || o.flag "setext-headers") then
    return s ++ "\n" ++ rep (width s) (if n == 1 then '=' else '-')
  return rep n '#' ++ " " ++ s

private def pad (s align : String) (n : Nat) :=
  let gap := n - width s
  let left := if align == "AlignRight" then gap else if align == "AlignCenter" then gap/2 else 0
  rep left ++ s ++ rep (gap-left)

private def table (o : Opt) (w : Nat) (go : Render) (j : J) : R String := do
  let caption ← go w ((j.arg 1).idx 1).list
  let as := (j.arg 2).list.map fun spec => (spec.idx 0).t
  let heads := ((j.arg 3).idx 1).list
  let rows := heads ++ (j.arg 4).list.flatMap (fun b => (b.idx 2).list ++ (b.idx 3).list)
    ++ ((j.arg 5).idx 1).list
  let simple := plain o || o.wext "simple_tables"
  let pipe := !simple && (org o || o.wext "pipe_tables")
  let mut data := #[]
  let mut widths := Array.replicate as.length (if pipe then 3 else 1)
  for row in rows do
    let mut cells := #[]
    for (cell,i) in (row.idx 1).list.zipIdx do
      let t := (← go 0 (cell.idx 4).list).replace "\n" " "
      let t := if pipe then t.replace "|" "\\|" else t
      widths := widths.modify i (max (width t))
      cells := cells.push t
    data := data.push cells
  if !simple && !pipe && !rst o then
    let mut html := "<table>\n"
    for (r,i) in data.toList.zipIdx do
      let tag' := if i < heads.length then "th" else "td"
      let open' := if i == 0 && !heads.isEmpty then "<thead>\n" else ""
      html := html ++ open' ++ (if i == heads.length then "<tbody>\n" else "") ++ "<tr>\n"
      for c in r do
        html := html ++ "<" ++ tag' ++ ">" ++ escapeHtml c ++ "</" ++ tag' ++ ">\n"
      html := html ++ "</tr>\n" ++ (if i+1 == heads.length then "</thead>\n" else "")
    return html ++ "</tbody>\n</table>"
  let mut divs := #[]
  for (a,i) in as.zipIdx do
    let n := widths[i]?.getD 1
    let l := pipe && !org o && (a == "AlignLeft" || a == "AlignCenter")
    let r := pipe && !org o && (a == "AlignRight" || a == "AlignCenter")
    divs := divs.push ((if l then ":" else "-") ++ rep n '-' ++ (if r then ":" else "-"))
  let edge := if pipe then "|" else if rst o then "" else "  "
  let sep := if org o then "+" else if pipe then "|" else " "
  let bar := edge ++ String.intercalate sep divs.toList ++ (if pipe then "|" else "")
  let bar := if rst o then bar.replace "-" "=" else bar
  let mut lines := #[]
  if (simple && heads.isEmpty) || rst o then lines := lines.push bar
  if pipe && heads.isEmpty && !org o then
    lines := (lines.push (bar.replace "-" " " |>.replace ":" " ")).push bar
  for (r,i) in data.toList.zipIdx do
    let mut parts := #[]
    for (a,k) in as.zipIdx do
      let n := widths[k]?.getD 1
      let cell := pad (r[k]?.getD "") a (if pipe then n else n+2)
      parts := parts.push (if pipe then " " ++ cell ++ " " else cell)
    lines := lines.push (rtrim (edge ++ String.intercalate (if pipe then "|" else " ") parts.toList ++
      (if pipe then "|" else "")))
    if i+1 == heads.length then lines := lines.push bar
  if (simple && heads.isEmpty) || rst o then lines := lines.push bar
  if caption != "" && (o.wext "table_captions" || plain o) then lines := lines.push ("\n  : " ++ caption)
  else if caption != "" then lines := lines.push ("\n" ++ caption)
  return String.intercalate "\n" lines.toList

private def definitions (o : Opt) (w : Nat) (go : Render) (j : J) : R String := do
  let mut lines := #[]
  for pair in j.c.list do
    let term := layout o w (← inlines o 256 (pair.idx 0).list)
    let mut s := term
    for ds in (pair.idx 1).list do
      let d ← go (less w 4) ds.list
      let loose := (ds.idx 0).t == "Para"
      if org o then s := "- " ++ s ++ " :: " ++ d
      else
        let mark := if rst o || plain o then "  " else if o.wext "definition_lists" then ": " else ""
        s := s ++ (if mark == "" then "  \n" else if loose && !rst o then "\n\n" else "\n") ++ indent mark "  " d
    lines := lines.push s
  return String.intercalate "\n\n" lines.toList

private def one (o : Opt) (w : Nat) (go : Render) (j : J) : R String := do
  let a := j.arg 0
  let b := j.arg 1
  match j.t with
  | "Plain" | "Para" => return layout o w (← inlines o 256 j.c.list) true
  | "LineBlock" =>
    let mut lines := #[]
    for line in j.c.list do
      let marker' := if rst o || o.wext "line_blocks" && !plain o then "| " else ""
      lines := lines.push (rtrim (marker' ++ layout o 0 (← inlines o 256 line.list)))
    return String.intercalate "\n" lines.toList
  | "Header" => header o j
  | "CodeBlock" => return codeBlock o a b.s
  | "RawBlock" => return raw o a.s b.s true
  | "HorizontalRule" =>
    return if org o then "--------------" else rep (max 3 o.columns) '-'
  | "BulletList" | "OrderedList" => listBlock o w go j
  | "DefinitionList" => definitions o w go j
  | "BlockQuote" =>
    if org o then return "#+begin_quote\n" ++ (← go w j.c.list) ++ "\n#+end_quote"
    let p := if plain o then "  " else if rst o then "   " else "> "
    return indent p p (← go (less w p.length) j.c.list)
  | "Div" =>
    let t ← go w b.list
    if !md o then return t
    if o.wext "fenced_divs" then
      let n := (t.splitOn "\n").foldl (fun m l =>
        max m (1 + (l.toList.takeWhile (· == ':')).length)) 3
      let f := rep n ':'
      return f ++ " " ++ (if attrs a == "" then "{}" else attrs a true) ++ "\n" ++ t ++ "\n" ++ f
    if o.wext "raw_html" then return "<div" ++ htmlAttrs a ++ ">\n\n" ++ t ++ "\n\n</div>"
    return t
  | "Figure" =>
    if md o && !o.wext "implicit_figures" && o.wext "raw_html" then
      return Html.write {o with writer := "html"} {blocks := [j]}
    let body ← go w (j.arg 2).list
    let cap := (b.idx 1).list
    if cap.isEmpty || !plain o || body == "[" ++ stringify (.arr cap) ++ "]" then return body
    return body ++ "\n\n" ++ (← go w cap)
  | "Table" => table o w go j
  | _ => return ""

private def blocks (o : Opt) : Nat → Render
  | 0 => fun _ _ => pure ""
  | k+1 => fun w js => do
    let mut out := ""
    let mut prev := ""
    for j in js do
      let s ← one o w (blocks o k) j
      if s != "" then
        let sep := if out == "" then "" else if prev == "Plain" then "\n" else
          if md o && !cm o && (prev == "BulletList" || prev == "OrderedList") &&
              (j.t == prev || j.t == "CodeBlock" && s.startsWith "    ") then "\n\n<!-- -->\n\n"
          else "\n\n"
        out := out ++ sep ++ s
        prev := j.t
    return out

private def toc (o : Opt) (js : List J) : R String := do
  if !o.standalone || !(o.flag "table-of-contents" || o.flag "toc") then return ""
  let depth := (o.get "toc-depth").toNat?.getD 3
  let mut levels := []
  let mut lines := #[]
  for j in js do
    let a := j.arg 1
    let n := (j.arg 0).n
    if j.t == "Header" && n <= depth && !a.classes.contains "unlisted" then
      levels := n :: levels.filter (· < n)
      let label := layout o 0 (← inlines o 256 ((j.arg 2).list.filter (·.t != "Note")))
      let t := if md o && !a.ident.isEmpty then "[" ++ label ++ "](#" ++ a.ident ++ ")" ++ (if o.wext "link_attributes" then "{#toc-" ++ a.ident ++ "}" else "") else label
      let m := "- "
      lines := lines.push (rep ((levels.length-1)*m.length) ++ m ++ t)
  return String.intercalate "\n" lines.toList

private def render (o : Opt) (d : Doc) : R String := do
  let w := if o.wrap == "auto" then max 1 o.columns else 0
  let head ← toc o d.blocks
  let body ← blocks o 256 w d.blocks
  let mut parts := #[head, body]
  let mut fuel := 256
  for _ in [:256] do
    let ns := (← get).notes.reverse
    if ns.isEmpty then break
    modify fun st => {st with notes := []}
    for (i,bs) in ns do
      let ref := noteId o i
      let m := if rst o then ".. [" ++ toString i ++ "] " else if !plain o && o.wext "footnotes"
        then ref ++ ": " else ref ++ " "
      let n := if rst o then 3 else tab o
      let s ← blocks o fuel (less w n) bs
      parts := parts.push (indent m (rep n) s)
    fuel := fuel - 1
  let refs := (← get).refs.reverse.map fun (k,v) => "  [" ++ k ++ "]: " ++ v
  parts := parts.push (String.intercalate "\n" refs)
  return rtrim (String.intercalate "\n\n" (parts.toList.filter (· != "")))

def write (o : Opt) (d : Doc) : String :=
  ((render o d).run {}).1

end Quill.Text
