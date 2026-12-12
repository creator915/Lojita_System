import Quill.Types
namespace Quill.Html
open Quill.Types

-- Keep layout decisions separate from markup. Only separators added by the
-- writer (not the contents of attributes, code or raw HTML) can break.
private def sp := "\x00"
private def lines (xs : List String) := String.intercalate "\n" (xs.filter (!·.isEmpty))
private def contentEsc (s : String) := ((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"
private def esc (s : String) := (escapeHtml s).replace "'" "&#39;"
private def html5 (o : Opt) := o.writer != "html4"
private def pref (o : Opt) := o.get "id-prefix"
private def brk (o : Opt) := if o.wrap == "preserve" then "\n" else sp

private def width (s : String) : Nat :=
  s.foldl (fun n c =>
    let i := c.toNat
    if (i >= 0x300 && i <= 0x36f) || i == 0xfe0e || i == 0xfe0f then n
    else if i >= 0x1100 && (i <= 0x115f || (i >= 0x2e80 && i <= 0xa4cf) ||
      (i >= 0xac00 && i <= 0xd7a3) || (i >= 0xf900 && i <= 0xfaff) ||
      (i >= 0xff01 && i <= 0xff60) || i >= 0x1f300) then n + 2
    else n + 1) 0

private def layout (o : Opt) (s : String) : String := Id.run do
  if o.wrap != "auto" then return s.replace sp " "
  let mut out := ""
  let mut first := true
  for ln in s.splitOn "\n" do
    if !first then out := out.push '\n'
    first := false
    let mut col := 0
    let mut sep := false
    for w in ln.splitOn sp do
      let n := width w
      if sep then
        if col > 0 && col + n + 1 > o.columns then
          out := out.push '\n'
          col := 0
        else
          out := out.push ' '
          col := col + 1
      out := out ++ w
      col := col + n
      sep := true
  return out

private def kv (k v : String) := sp ++ k ++ "=\"" ++ esc v ++ "\""
private def optKV (k v : String) := if v == "" then "" else kv k v
private def classKV := optKV "class"
private def role (o : Opt) (r : String) := if html5 o then kv "role" r else ""
private def el (k atts s : String) := "<" ++ k ++ atts ++ ">" ++ s ++ "</" ++ k ++ ">"
private def box (k atts s : String) := el k atts ("\n" ++ s ++ "\n")

private def knownAttrs := words ("abbr accept accesskey action alt async autocomplete autofocus autoplay " ++
  "color border cellpadding cellspacing charset checked cite cols colspan content contenteditable controls " ++
  "coords crossorigin datetime default defer dir dirname disabled download draggable enctype for form " ++
  "headers height hidden high href hreflang http-equiv id integrity ismap itemid itemprop itemref " ++
  "itemscope itemtype kind label lang list loading loop low max maxlength media method min multiple " ++
  "muted name novalidate open optimum pattern placeholder poster preload readonly referrerpolicy rel " ++
  "required reversed role rows rowspan sandbox scope selected shape size sizes span spellcheck src srcdoc " ++
  "srclang srcset start step style tabindex target title translate type usemap value width wrap xmlns")

private def attrs (o : Opt) (a : J) : String := Id.run do
  let mut s := if a.ident == "" then "" else kv "id" (pref o ++ a.ident)
  s := s ++ classKV (String.intercalate " " a.classes)
  for (k,v) in a.kvs do
    let k' := if !html5 o || k.startsWith "data-" || k.startsWith "aria-" ||
      k.contains ':' || knownAttrs.contains k then k else "data-" ++ k
    s := s ++ kv k' v
  return s

private def addClass (a : J) (cls : String) := attr a.ident (cls :: a.classes) a.kvs
private def fmOk (o : Opt) (s : String) :=
  s == "html" || (if html5 o then s == "html5" else s == "html4")

private def hex (n : Nat) : String :=
  let d := fun i => Char.ofNat (if i < 10 then 48 + i else 55 + i)
  String.ofList [d (n / 16), d (n % 16)]

private def urlEncode (s : String) : String := Id.run do
  let mut t := ""
  for b in s.toUTF8.data do
    let c := Char.ofNat b.toNat
    if c.isAlphanum || ("-_.~".contains c) then t := t.push c
    else t := t ++ "%" ++ hex b.toNat
  return t

private def gcdRound (n d : Nat) : Nat :=
  let q := n / d
  if (n % d) * 2 > d || ((n % d) * 2 == d && q % 2 == 1) then q+1 else q

private def decimal (s : String) : Nat × Nat :=
  let (a,b) := splitOnce "." s
  ((a ++ b).toNat?.getD 0, 10 ^ b.length)

private def imageAttrs (o : Opt) (a : J) : String := Id.run do
  let dpi := (o.get "dpi").toNat?.getD 96
  let mut styles := ""
  let mut rest := []
  for (k,v) in a.kvs do
    if k == "width" || k == "height" then
      let num := String.ofList (v.toList.takeWhile fun c => c.isDigit || c == '.')
      let unit := drop num.length v
      let (n,d) := decimal num
      if num != "" && ["%","em","ex"].contains unit then
        styles := styles ++ k ++ ":" ++ num ++ (if num.contains '.' then "" else ".0") ++ unit ++ ";"
      else
        let px := match unit with
          | "in" => gcdRound (n*dpi) d
          | "cm" => gcdRound (n*dpi*100) (254*d)
          | "mm" => gcdRound (n*dpi*10) (254*d)
          | "pt" => gcdRound (n*dpi) (72*d)
          | _ => gcdRound n d
        let v' := if num != "" && ["","px","pt","cm","in","mm"].contains unit then toString px else v
        rest := rest ++ [(k,v')]
    else rest := rest ++ [(k,v)]
  if styles != "" then
    rest := ("style", (styles.dropEnd 1).toString) :: rest
  return attrs o (attr a.ident a.classes rest)

private def imageTag (o : Opt) (j : J) : String :=
  let target := j.arg 2
  let src := (target.idx 0).s
  let title := (target.idx 1).s
  let props := kv "src" src ++ optKV "title" title ++ imageAttrs o (j.arg 0)
  let alt := stringify (j.arg 1)
  let ext := ((splitOnce "?" src).1.splitOn ".").getLast?.getD ""
  if ["mp4","m4v","ogv","webm","mov"].contains ext then
    el "video" (props ++ kv "controls" "") (el "a" (kv "href" src) (esc alt))
  else if ["mp3","wav","ogg","oga","flac"].contains ext then
    el "audio" (props ++ kv "controls" "") (el "a" (kv "href" src) (esc alt))
  else "<img" ++ props ++ optKV "alt" alt ++ " />"

private def entity (c : Char) : String := Id.run do
  let n := c.toNat
  if n % 2 == 0 then return "&#" ++ toString n ++ ";"
  let mut digits := ""
  let mut v := n
  for _ in [:6] do
    if v == 0 then break
    let i := v % 16
    digits := String.singleton (Char.ofNat (if i < 10 then i + 48 else i + 87)) ++ digits
    v := v / 16
  return "&#x" ++ digits ++ ";"

private def obfuscate (s : String) := String.join (s.toList.map entity)

private def anchor (o : Opt) (j : J) (body : String) : String :=
  let a := j.arg 0
  let t := j.arg 2
  let href := (t.idx 0).s
  let href' := if href.startsWith "#" then "#" ++ pref o ++ drop 1 href else href
  let label := stringify (j.arg 1)
  let email := href.startsWith "mailto:" && label == drop 7 href
  let att := attrs o a ++ optKV "title" (t.idx 1).s
  if href.startsWith "mailto:" && o.get "email-obfuscation" == "references" then
    (el "a" (sp ++ "href=\"" ++ obfuscate href ++ "\"" ++ att) (if email then obfuscate label else body)).replace sp " "
  else el "a" (kv "href" href' ++ att) body

-- A small TeX atom renderer for plain HTML and presentation MathML.
private def symbols : KV :=
  let names := words "alpha beta gamma delta epsilon zeta eta theta iota kappa lambda mu nu xi omicron pi rho sigma tau upsilon phi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Upsilon Phi Psi Omega times cdot div pm le leq ge geq ne neq approx infty sum prod int to rightarrow leftarrow in notin forall exists partial nabla ldots dots equiv sim propto cup cap subset subseteq wedge vee perp varepsilon varphi"
  let vals := words "α β γ δ ϵ ζ η θ ι κ λ μ ν ξ ο π ρ σ τ υ ϕ χ ψ ω Γ Δ Θ Λ Ξ Π Σ Υ Φ Ψ Ω × ⋅ ÷ ± ≤ ≤ ≥ ≥ ≠ ≠ ≈ ∞ ∑ ∏ ∫ → → ← ∈ ∉ ∀ ∃ ∂ ∇ … … ≡ ∼ ∝ ∪ ∩ ⊂ ⊆ ∧ ∨ ⊥ ε φ"
  names.zip vals

private def lexMath (s : String) : List String := Id.run do
  let mut out := []
  let mut word := ""
  for c in s.toList do
    if word == "\\" || (word.startsWith "\\" && c.isAlpha && (drop 1 word).toList.all Char.isAlpha)
        || (c.isDigit && word.toList.all Char.isDigit) then
      word := word.push c
    else
      if word != "" then out := word :: out
      word := if c.isWhitespace then "" else String.singleton c
  if word != "" then out := word :: out
  return out.reverse

private def mathAtom (ml : Bool) (w : String) : String :=
  let x := if w.startsWith "\\" then (symbols.lookup (drop 1 w)).getD (drop 1 w)
    else if w == "-" then "−" else w
  let var := x.length == 1 && ((x.toList.all Char.isAlpha) || "αβγδεϵζηθικλμνξοπρστυφϕχψωΓΔΘΛΞΠΣΥΦΨΩ".contains x)
  if ml then
    let k := if var then "mi" else if x.toNat?.isSome then "mn" else "mo"
    el k "" (esc x)
  else if var then el "em" "" x
  else if ["=","≈","≠","≤","≥","<",">","→","∈","≡","∼","∝","⊆"].contains x then " " ++ esc x ++ " "
  else if ["+","−","×","⋅","÷","±","∪","∩"].contains x then " " ++ esc x ++ " "
  else if x == "," then ", " else esc x

private def mathParts (ml : Bool) : Nat → List String → String × List String
  | 0, ws => ("",ws)
  | n+1, ws => Id.run do
    let mut rem := ws
    let mut out : List String := []
    let mut op := ""
    let mut numerator := ""
    let mut sub := ""
    for _ in ws do
      let w :: tail := rem | break
      rem := tail
      if w == "}" then break
      if w == "^" || w == "_" || w == "\\sqrt" || w == "\\frac" then
        op := w
        continue
      if w == "\\left" || w == "\\right" then continue
      let mut a := ""
      if w == "{" then
        let (g,rest) := mathParts ml n tail
        rem := rest
        a := g
      else a := mathAtom ml w
      if op == "\\frac" && numerator == "" then
        numerator := a
        continue
      if op == "^" || op == "_" then
        let base := out.head?.getD ""
        out := out.drop 1
        if ml then
          if op == "_" && rem.head? == some "^" then
            sub := a
            a := base
          else if sub != "" then
            a := el "msubsup" "" (base ++ sub ++ a)
            sub := ""
          else a := el (if op == "^" then "msup" else "msub") "" (base ++ a)
        else a := base ++ el (if op == "^" then "sup" else "sub") "" a
      else if op == "\\sqrt" then a := if ml then el "msqrt" "" a else "√" ++ a
      else if op == "\\frac" then
        a := el "mfrac" "" (numerator ++ a)
        numerator := ""
      op := ""
      out := a :: out
    let body := String.join out.reverse
    return (if ml && out.length != 1 then el "mrow" "" body else body, rem)

def mathFallback (x : String) : Bool :=
  (x.contains "\\sum_" || x.contains "\\int_") || (lexMath x).any fun t => t.startsWith "\\" && !(symbols.lookup (drop 1 t)).isSome &&
      !["\\left","\\right","\\sin","\\cos","\\tan","\\log","\\ln","\\lim","\\exp","\\max","\\min"].contains t

private def math (o : Opt) (j : J) : String :=
  let display := (j.arg 0).t == "DisplayMath"
  let x := (j.arg 1).s
  let cls := classKV (if display then "math display" else "math inline")
  let span := el "span" cls
  let raw := (contentEsc x).replace " " sp
  let dollars := if display then "$$" else "$"
  if o.has "mathjax" then span (if display then "\\[" ++ raw ++ "\\]" else "\\(" ++ raw ++ "\\)")
  else if o.has "katex" then span raw
  else if o.has "webtex" then
    let url := o.get "webtex" ++ urlEncode ((if display then "\\displaystyle " else "\\textstyle ") ++ x)
    let img := "<img" ++ kv "style" "vertical-align:middle" ++ kv "src" url ++
      kv "alt" x ++ kv "title" x ++ cls ++ " />"
    img
  else if o.has "mathml" then
    (el "math" (kv "display" (if display then "block" else "inline") ++ kv "xmlns" "http://www.w3.org/1998/Math/MathML")
      (el "semantics" "" ((mathParts true 64 (lexMath x)).1 ++ el "annotation" (kv "encoding" "application/x-tex") raw))).replace sp " "
  else if o.has "gladtex" then el "eq" (kv "env" (if display then "displaymath" else "math")) raw
  else
    let ts := lexMath x
    let fallback := mathFallback x
    let body := span (if fallback then dollars ++ raw ++ dollars else (mathParts false 64 ts).1)
    body

private structure St where
  counter : List Int := []
  nextNote : Nat := 1
  pending : List (Nat × String) := []
  isToc : Bool := false
  deriving Inhabited

private abbrev Emit := StateM St String
private abbrev Render := J → Emit

private def ils (go : Render) (xs : List J) : Emit := do
  return String.join (← xs.mapM go)

private def bls (go : Render) (xs : List J) : Emit := do
  return lines (← xs.mapM go)

private def note (o : Opt) (go : Render) (xs : List J) : Emit := do
  if (← get).isToc then return ""
  let n := (← get).nextNote
  modify fun s => { s with nextNote := n+1 }
  let ident := pref o ++ "fn" ++ toString n
  let ref := pref o ++ "fnref" ++ toString n
  let back := el "a" (kv "href" ("#" ++ ref) ++ classKV "footnote-back" ++ role o "doc-backlink") "↩︎"
  let last := xs.getLast?.getD .null
  let blocks := if ["Para","Plain"].contains last.t then
      xs.dropLast ++ [node last.t (last.c.list ++ [tag "HtmlLiteral" (.str back)])]
    else xs ++ [node "Plain" [tag "HtmlLiteral" (.str back)]]
  let li := el "li" (kv "id" ident) (← bls go blocks)
  modify fun s => { s with pending := (n,li) :: s.pending }
  return el "a" (kv "href" ("#" ++ ident) ++ classKV "footnote-ref" ++ kv "id" ref ++ role o "doc-noteref")
    (el "sup" "" (toString n))

private def notes (o : Opt) (loc : String) : Emit := do
  let ns := (← get).pending.mergeSort (fun a b => a.1 <= b.1)
  if ns.isEmpty then return ""
  modify fun s => { s with pending := [] }
  let start := (ns.head?.map Prod.fst).getD 1
  let a := (if loc == "document" then kv "id" (pref o ++ "footnotes") else "") ++
    classKV ("footnotes footnotes-end-of-" ++ loc) ++ role o "doc-endnotes"
  let ol := box "ol" (if start == 1 then "" else kv "start" (toString start)) (lines (ns.map Prod.snd))
  return box (if html5 o then "section" else "div") a ("<hr />\n" ++ ol)

private def inline (o : Opt) (go : Render) (j : J) : Emit := do
  let x := j.arg 0
  let y := j.arg 1
  match j.t with
  | "Str" => return contentEsc j.c.s
  | "Space" => return sp
  | "SoftBreak" => return brk o
  | "LineBreak" => return "<br />\n"
  | "HtmlLiteral" => return j.c.s
  | "Highlight" => return el "mark" "" (← ils go j.c.list)
  | "Emph" | "Strong" | "Strikeout" | "Superscript" | "Subscript" | "Underline" | "SmallCaps" =>
    let k := match j.t with
      | "Emph" => "em" | "Strong" => "strong" | "Strikeout" => "del"
      | "Superscript" => "sup" | "Subscript" => "sub" | "Underline" => "u" | _ => "span"
    return el k (if k == "span" then classKV "smallcaps" else "") (← ils go j.c.list)
  | "Quoted" =>
    let body ← ils go y.list
    if o.flag "html-q-tags" then return el "q" "" body
    if x.t == "SingleQuote" then return "‘" ++ body ++ "’"
    return "“" ++ body ++ "”"
  | "Code" => return el "code" (attrs o x) (contentEsc y.s)
  | "Math" => return math o j
  | "RawInline" | "RawBlock" => return if fmOk o x.s then y.s else ""
  | "Note" => note o go j.c.list
  | "Link" =>
    let body ← ils go y.list
    if (← get).isToc then return body
    return anchor o j body
  | "Image" => return imageTag o j
  | "Cite" =>
    let ids := String.intercalate " " (x.list.map fun c => (c.get "citationId").s)
    let cs := if html5 o then kv "data-cites" ids else ""
    return el "span" (classKV "citation" ++ cs) (← ils go y.list)
  | "Span" =>
    let body ← ils go y.list
    if html5 o && x.classes.contains "mark" then
      return el "mark" (attrs o (attr x.ident (x.classes.erase "mark") x.kvs)) body
    return el "span" (attrs o x) body
  | _ => return ""

private def taskItem (xs : List J) : Option Bool := do
  let j ← xs.head?
  if !["Plain","Para"].contains j.t || (j.arg 1).t != "Space" then none
  else match (j.arg 0).c.s with
    | "☐" => some false
    | "☒" | "☑" => some true
    | _ => none

private def listBlock (o : Opt) (go : Render) (j : J) : Emit := do
  let ord := j.t == "OrderedList"
  let items := (if ord then j.arg 1 else j.c).list.map J.list
  let mut a := ""
  if !items.isEmpty && items.all (fun xs => (taskItem xs).isSome) then a := classKV "task-list"
  if ord then
    let info := j.arg 0
    let start := (info.idx 0).s
    if start != "1" then a := a ++ kv "start" start
    let (ty,sty) := match (info.idx 1).t with
      | "Decimal" => ("1","decimal") | "LowerRoman" => ("i","lower-roman")
      | "UpperRoman" => ("I","upper-roman") | "LowerAlpha" => ("a","lower-alpha")
      | "UpperAlpha" => ("A","upper-alpha") | _ => ("","")
    if ty != "" then
      a := a ++ if html5 o then kv "type" ty else kv "style" ("list-style-type: " ++ sty)
  let mut out := []
  for xs in items do
    let mut body := ""
    if let some checked := taskItem xs then
      let input := "<input" ++ kv "type" "checkbox" ++ (if checked then kv "checked" "" else "") ++ " />"
      let j' := xs.head?.getD .null
      let label := el "label" "" (input ++ (← ils go (j'.c.list.drop 2)))
      let first := if j'.t == "Para" then el "p" "" label else label
      body := lines [first, ← bls go (xs.drop 1)]
    else body ← bls go xs
    out := el "li" "" body :: out
  return box (if ord then "ol" else "ul") a (lines out.reverse)

private def definitions (go : Render) (xs : List J) : Emit := do
  let mut ds := []
  for x in xs do
    ds := el "dt" "" (← ils go (x.idx 0).list) :: ds
    for d in (x.idx 1).list do
      ds := box "dd" "" (← bls go d.list) :: ds
  return box "dl" "" (lines ds.reverse)

private def caption (go : Render) (cap : J) : Emit := do
  match (cap.idx 1).list with
  | [x] => if x.t == "Para" then ils go x.c.list else go x
  | xs => bls go xs

private def figure (o : Opt) (go : Render) (j : J) : Emit := do
  let a := j.arg 0
  let body ← bls go (j.arg 2).list
  let cap ← caption go (j.arg 1)
  let capTag := if cap == "" then "" else if html5 o then
      el "figcaption" (kv "aria-hidden" "true") cap
    else el "p" (classKV "caption") cap
  let content := if o.get "figure-caption-position" == "above" then lines [capTag,body] else lines [body,capTag]
  return if html5 o then box "figure" (attrs o a) content else box "div" (attrs o (addClass a "figure")) content

-- Table row occupancy carries spanning cells into subsequent rows.  Column
-- defaults refer to grid positions, not the ordinal of a cell within a row.
private def alignAttr (o : Opt) (al : String) :=
  let side := match al with
    | "AlignLeft" => "left" | "AlignRight" => "right" | "AlignCenter" => "center" | _ => ""
  if side == "" then "" else if html5 o then kv "style" ("text-align: " ++ side ++ ";") else kv "align" side

private def rows (o : Opt) (go : Render) (specs rs : List J) (head : Bool)
    (nHeads : Nat := 0) (off : Nat := 0) : Emit := do
  let mut occupied : List (Nat × Nat) := []
  let mut output := []
  let mut ix := off
  for r in rs do
    let mut col := 0
    let mut cells := []
    for c in (r.idx 1).list do
      for _ in specs do
        if !occupied.any (fun (i,endRow) => i == col && ix < endRow) then break
        col := col+1
      let rowspan := (c.idx 2).n
      let colspan := (c.idx 3).n
      let spec := specs[col]?.getD .null
      let al := if (c.idx 1).t == "AlignDefault" then (spec.idx 0).t else (c.idx 1).t
      let mut ca := attrs o (c.idx 0) ++ alignAttr o al
      if rowspan > 1 then
        ca := ca ++ kv "rowspan" (toString rowspan)
        for k in [:min colspan specs.length] do occupied := (col+k,ix+rowspan) :: occupied
      if colspan > 1 then ca := ca ++ kv "colspan" (toString colspan)
      let tagName := if head || col < nHeads then "th" else "td"
      cells := el tagName ca (← bls go (c.idx 4).list) :: cells
      col := col + colspan
    let ra := attrs o (r.idx 0)
    output := box "tr" ra (lines cells.reverse) :: output
    ix := ix + 1
  return lines output.reverse

private def colGroup (o : Opt) (specs : List J) : String :=
  if specs.all (fun s => (s.idx 1).t == "ColWidthDefault") then ""
  else
    let col := fun (s : J) =>
      let w := s.idx 1
      let (n,d) := decimal w.c.s
      let pc := toString (gcdRound (n * 100) d) ++ "%"
      let a := if w.t != "ColWidth" then "" else if html5 o then kv "style" ("width: " ++ pc) else kv "width" pc
      "<col" ++ a ++ " />"
    box "colgroup" "" (lines (specs.map col))

private def table (o : Opt) (go : Render) (j : J) : Emit := do
  let cap ← caption go (j.arg 1)
  let below := o.get "table-caption-position" == "below"
  let specs := (j.arg 2).list
  let hd := j.arg 3
  let ft := j.arg 5
  let mut parts := []
  if cap != "" then
    parts := [el "caption" (if below then kv "style" "caption-side: bottom;" else "") cap]
  parts := colGroup o specs :: parts
  if !(hd.idx 1).list.isEmpty then
    let hdr ← rows o go specs (hd.idx 1).list true
    parts := box "thead" (attrs o (hd.idx 0)) hdr :: parts
  let mut off := 0
  for b in (j.arg 4).list do
    let hs ← rows o go specs (b.idx 2).list true
    let bs ← rows o go specs (b.idx 3).list false (b.idx 1).n off
    parts := box "tbody" (attrs o (b.idx 0)) (lines [hs,bs]) :: parts
    off := off + (b.idx 3).list.length
  if !(ft.idx 1).list.isEmpty then
    let footer ← rows o go specs (ft.idx 1).list false 0 off
    parts := box "tfoot" (attrs o (ft.idx 0)) footer :: parts
  return box "table" (attrs o (j.arg 0)) (lines parts.reverse)

private def headerTag (o : Opt) (h : J) (a : J) (numAttr title : String) : String :=
  let lev := (h.arg 0).n + ((o.get "base-header-level" "1").toNat?.getD 1 - 1)
  let cls := if lev > 6 then "heading" :: a.classes else a.classes
  let props := classKV (String.intercalate " " cls) ++ numAttr ++ attrs o (attr "" [] a.kvs) ++ (if a.ident == "" then "" else kv "id" (pref o ++ a.ident))
  el (if lev > 6 then "p" else "h" ++ toString lev) props title

private def division (o : Opt) (go : Render) (j : J) : Emit := do
  let a := j.arg 0
  if a.classes.contains "cell" && a.classes.contains "markdown" then
    if let h::rest := (j.arg 1).list then
      if h.t == "Header" then
        let id' := if a.ident == "" then (h.arg 1).ident else a.ident
        let title := node "Header" [h.arg 0,noAttr,h.arg 2]
        return box "section" (attrs o (a.withId id')) (← bls go (title::rest))
  let entry := a.classes.contains "csl-entry"
  let bs := if entry then (j.arg 1).list.map (fun b => if b.t == "Para" then tag "Plain" b.c else b) else (j.arg 1).list
  let body ← bls go bs
  let mut cls := a.classes
  let mut k := "div"
  if html5 o then
    for t in ["section","article","aside","nav","main","header","footer"] do
      if cls.contains t then
        cls := cls.erase t
        k := t
        break
  let props := attrs o (attr a.ident cls a.kvs)
  let prop := if entry then role o "listitem" else if cls.contains "csl-bib-body" then role o "list" else ""
  return box k (props ++ prop) body

private def render : Nat → Opt → Render
  | 0, _, _ => pure ""
  | n+1, o, j => do
    let go := render n o
    match j.t with
    | "Plain" => ils go j.c.list
    | "Para" => return el "p" "" (← ils go j.c.list)
    | "LineBlock" =>
      let ls ← j.c.list.mapM (fun l => ils go l.list)
      return el "div" (classKV "line-block") (String.intercalate "<br />\n" ls)
    | "CodeBlock" => return layout o ("<pre" ++ attrs o (j.arg 0) ++ "><code>") ++ esc (j.arg 1).s ++ "</code></pre>"
    | "BlockQuote" => return box "blockquote" "" (← bls go j.c.list)
    | "Div" => division o go j
    | "Header" => return headerTag o j (j.arg 1) "" (← ils go (j.arg 2).list)
    | "HorizontalRule" => return "<hr />"
    | "OrderedList" | "BulletList" => listBlock o go j
    | "DefinitionList" => definitions go j.c.list
    | "Table" => table o go j
    | "Figure" => figure o go j
    | _ => inline o go j

-- Separate a sibling run, leaving each child run to the next depth. The
-- same hierarchy drives the section wrappers and the table of contents.
private structure Group where
  header : Option J
  body : List J

private def groups (xs : List J) : List Group := Id.run do
  let mut out := []
  let mut h : Option J := none
  let mut body := []
  let mut level := 0
  for x in xs do
    if x.t == "Header" && (h.isNone || (x.arg 0).n <= level) then
      if h.isSome || !body.isEmpty then out := Group.mk h body.reverse :: out
      h := some x
      level := (x.arg 0).n
      body := []
    else body := x :: body
  if h.isSome || !body.isEmpty then out := Group.mk h body.reverse :: out
  return out.reverse

private def sectionNumber (o : Opt) (h : J) : Emit := do
  let a := h.arg 1
  if !o.flag "number-sections" || a.classes.contains "unnumbered" then return ""
  let lev := min 128 (max 1 ((h.arg 0).n - (o.get "section-adjust").toNat?.getD 0))
  let counter := (← get).counter
  let old := if counter.isEmpty then ((o.get "number-offset").splitOn ",").map (fun i => (trim i).toInt?.getD 0) else counter
  let parent := (old ++ List.replicate lev 0).take (lev-1)
  let cur := parent ++ [old[lev-1]?.getD 0 + 1]
  modify fun s => { s with counter := cur }
  return String.intercalate "." (cur.map toString)

private def tocEntry (o : Opt) (a : J) (title sub : String) : String :=
  let link := if a.ident == "" then title else
    el "a" (kv "href" ("#" ++ pref o ++ a.ident) ++ kv "id" (pref o ++ "toc-" ++ a.ident)) title
  el "li" "" (lines [link,sub])

private def sectionEntry (o : Opt) (h : J) (num title sub : String) : String :=
  let a := h.arg 1
  let nattr := if html5 o then optKV "data-number" num else optKV "number" num
  if o.flag "section-divs" then
    let level := "level" ++ (h.arg 0).s
    let cls := (if html5 o then [level] else ["section",level]) ++ a.classes
    let props := attrs o (attr a.ident cls) ++ nattr ++ attrs o (attr "" [] a.kvs)
    let heading := headerTag o h (attr "" a.classes a.kvs) nattr title
    box (if html5 o then "section" else "div") props (lines [heading,sub])
  else lines [headerTag o h a nattr title,sub]

private def content : Nat → Opt → List J → Emit
  | 0, _, _ => pure ""
  | n+1, o, xs => do
    let isToc := (← get).isToc
    let loc := o.get "reference-location" "document"
    let go := render 256 o
    let mut out := []
    for g in groups xs do
      match g.header with
      | none =>
        if !isToc then
          for j in g.body do
            out := (← go j) :: out
            if loc == "block" then out := (← notes o loc) :: out
      | some h =>
        let a := h.arg 1
        let num ← sectionNumber o h
        if isToc && ((h.arg 0).n > (o.get "toc-depth").toNat?.getD 3 || a.classes.contains "unlisted") then
          continue
        if !isToc && loc == "section" then out := (← notes o loc) :: out
        let label := if isToc then "toc-section-number" else "header-section-number"
        let lead := if num == "" then "" else el "span" (classKV label) num ++ sp
        let title := lead ++ (← ils go (h.arg 2).list)
        let after ← if !isToc && loc == "block" then notes o loc else pure ""
        let body ← content n o g.body
        if isToc then
          out := tocEntry o a title body :: out
        else
          let tailNotes ← if loc == "section" then notes o loc else pure ""
          out := sectionEntry o h num title (lines [after,body,tailNotes]) :: out
    let result := lines out.reverse
    return if isToc && result != "" then box "ul" "" result else result

def inlines (o : Opt) (xs : List J) : String :=
  layout o ((ils (render 256 o) xs).run' {})

private def adjust (o : Opt) (d : Doc) :=
  let level := d.blocks.foldl (fun n b => if b.t == "Header" then min (b.arg 0).n n else n) 128
  if level <= 1 || o.has "number-offset" then o
  else {o with opts := o.opts ++ [("section-adjust",toString (level-1))]}

def toc (o : Opt) (d : Doc) : String :=
  let o := adjust o d
  layout o ((content 128 o d.blocks).run' { isToc := true })

def write (o : Opt) (d : Doc) : String :=
  let o := adjust o d
  let body : Emit := do
    let s ← content 128 o d.blocks
    return lines [s, ← notes o (o.get "reference-location" "document")]
  (layout o (body.run' {})).dropEndWhile (· == '\n') |>.toString

end Quill.Html
