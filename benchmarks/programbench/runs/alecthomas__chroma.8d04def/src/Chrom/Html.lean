import Chrom.Types
import Std.Data.HashMap.Basic
namespace Chrom.Html
open Chrom.Types

-- In stylesheet order. Some lexer token subtypes do not have a class of their
-- own; those tokens use the nearest named subcategory or category.
private def classes : List (String × String) :=
  [("Background", "bg"), ("PreWrapper", "chroma"), ("Other", "x"), 
   ("Error", "err"), ("CodeLine", "cl"), ("LineLink", "lnlinks"), 
   ("LineTableTD", "lntd"), ("LineTable", "lntable"), ("LineHighlight", "hl"), 
   ("LineNumbersTable", "lnt"), ("LineNumbers", "ln"), ("Line", "line"), 
   ("Keyword", "k"), ("KeywordConstant", "kc"), ("KeywordDeclaration", "kd"), 
   ("KeywordNamespace", "kn"), ("KeywordPseudo", "kp"), ("KeywordReserved", "kr"), 
   ("KeywordType", "kt"), ("Name", "n"), ("NameAttribute", "na"), 
   ("NameClass", "nc"), ("NameConstant", "no"), ("NameDecorator", "nd"), 
   ("NameEntity", "ni"), ("NameException", "ne"), ("NameLabel", "nl"), 
   ("NameNamespace", "nn"), ("NameOther", "nx"), ("NameProperty", "py"), 
   ("NameTag", "nt"), ("NameBuiltin", "nb"), ("NameBuiltinPseudo", "bp"), 
   ("NameVariable", "nv"), ("NameVariableClass", "vc"), ("NameVariableGlobal", "vg"), 
   ("NameVariableInstance", "vi"), ("NameVariableMagic", "vm"), ("NameFunction", "nf"), 
   ("NameFunctionMagic", "fm"), ("Literal", "l"), ("LiteralDate", "ld"), 
   ("LiteralString", "s"), ("LiteralStringAffix", "sa"), ("LiteralStringBacktick", "sb"), 
   ("LiteralStringChar", "sc"), ("LiteralStringDelimiter", "dl"), ("LiteralStringDoc", "sd"), 
   ("LiteralStringDouble", "s2"), ("LiteralStringEscape", "se"), ("LiteralStringHeredoc", "sh"), 
   ("LiteralStringInterpol", "si"), ("LiteralStringOther", "sx"), ("LiteralStringRegex", "sr"), 
   ("LiteralStringSingle", "s1"), ("LiteralStringSymbol", "ss"), ("LiteralNumber", "m"), 
   ("LiteralNumberBin", "mb"), ("LiteralNumberFloat", "mf"), ("LiteralNumberHex", "mh"), 
   ("LiteralNumberInteger", "mi"), ("LiteralNumberIntegerLong", "il"), ("LiteralNumberOct", "mo"), 
   ("Operator", "o"), ("OperatorWord", "ow"), ("OperatorReserved", "or"), 
   ("Punctuation", "p"), ("Comment", "c"), ("CommentHashbang", "ch"), 
   ("CommentMultiline", "cm"), ("CommentSingle", "c1"), ("CommentSpecial", "cs"), 
   ("CommentPreproc", "cp"), ("CommentPreprocFile", "cpf"), ("Generic", "g"), 
   ("GenericDeleted", "gd"), ("GenericEmph", "ge"), ("GenericError", "gr"), 
   ("GenericHeading", "gh"), ("GenericInserted", "gi"), ("GenericOutput", "go"), 
   ("GenericPrompt", "gp"), ("GenericStrong", "gs"), ("GenericSubheading", "gu"), 
   ("GenericTraceback", "gt"), ("GenericUnderline", "gl"), ("TextWhitespace", "w")]

private def scopes (kind : String) : List String :=
  (["NameBuiltin", "NameFunction", "NameVariable", "LiteralString", "LiteralNumber",
    "CommentPreproc", "Keyword", "Name", "Literal", "Operator", "Punctuation",
    "Comment", "Generic", "Text"] : List String).filter fun k =>
    k != kind && kind.startsWith k

private abbrev Dict := List (String × String)

private def trim (s : String) := s.trimAscii.toString

private def cssRule? (line : String) : Option (String × String) := do
  guard (line.startsWith "/* " && line.endsWith " }")
  let [label, rhs] := (line.drop 3).toString.splitOn " */ " | none
  let [_, body] := rhs.splitOn " { " | none
  return (label, (body.dropEnd 2).toString)

private def readCSS (css : String) : Dict := (css.splitOn "\n").filterMap cssRule?

private def digitVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 97 + 10
  else 16

private def readNat (radix : Nat) (s : String) : Option Nat :=
  if s.isEmpty then none else
    s.toList.foldlM (fun acc c => do
      let n := digitVal c
      guard (n < radix)
      return acc * radix + n) 0

private def intArg? (s : String) (autoBase : Bool) : Option Int := do
  let neg := s.startsWith "-"
  let s := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let (b, digits) := if autoBase then
    let x := s.toLower
    if x.startsWith "0x" then (16, (x.drop 2).toString)
    else if x.startsWith "0b" then (2, (x.drop 2).toString)
    else if x.startsWith "0o" then (8, (x.drop 2).toString)
    else if x.startsWith "0" then (8, x)
    else (10, x)
    else (10, s)
  let n ← readNat b (if autoBase then digits.replace "_" "" else digits)
  return if neg then -(n : Int) else (n : Int)

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 97 + n - 10)

private def hex8 (n : Nat) : String :=
  String.ofList ((List.range 8).reverse.map fun i => hexDigit ((n / 16^i) % 16))

private def namedColours : Dict :=
  [("red","#ff0000"), ("green","#00ff00"), ("blue","#0000ff"), ("white","#ffffff"), ("black","#000000"), ("yellow","#ffff00"),
   ("fuchsia","#ff00ff"), ("purple","#7f007f"), ("teal","#007f7f"), ("darkgreen","#007f00"), ("darkred","#7f0000"),
   ("darkblue","#00007f"), ("brown","#7f7fe0"), ("darkgray","#555555"), ("lightgray","#e5e5e5"), ("turquoise","#00ffff")]

private def normColour (s : String) : String := Id.run do
  let word := (s.drop 1).toString
  if let some named := namedColours.lookup (if word.startsWith "ansi" then (word.drop 4).toString else word) then
    return named
  let digits := word.toLower
  let digits := if digits.length == 3 then
      String.ofList (digits.toList.flatMap fun c => [c,c])
    else digits
  let some n := readNat 16 digits | return ""
  if n ≥ 4294967295 then return ""
  let neg := n ≥ 2147483648
  let abs := if neg then 4294967296 - n else n
  let hex := hex8 abs
  let cs := hex.toList.dropWhile (· == '0')
  let pad := List.replicate (6 - (cs.length + (if neg then 1 else 0))) '0'
  return (if neg then "#-" else "#") ++ String.ofList (pad ++ cs)

-- Compact declarations keep internal whitespace in values (notably padding).
-- Colours are shortened at the end of a value, not inside a selector or name.
private def compactDecl (decl : String) : String :=
  let s := (trim decl).replace ": " ":"
  if s.contains '#' then
    match s.toList.reverse with
    | f :: e :: d :: c :: b :: a :: rest =>
        if a == b && c == d && e == f && digitVal a < 16 && digitVal c < 16 &&
            digitVal e < 16 then
          String.ofList ((e :: c :: a :: rest).reverse)
        else s
    | _ => s
  else s

private def compactCSS (s : String) : String :=
  ";".intercalate ((s.splitOn ";").map compactDecl)

-- "unset", "on", and "off" must remain distinct: e.g. noitalic may
-- produce an explicit empty style attribute rather than unwrapped text.
private structure Paint where
  fg : String := ""
  bg : String := ""
  border : String := ""
  bold : Option Bool := none
  italic : Option Bool := none
  under : Option Bool := none
  noInherit : Bool := false
  deriving Inhabited, BEq

private def parseElement (p : Paint) (w : String) : Paint :=
  if w == "bold" then {p with bold := some true}
  else if w == "italic" then {p with italic := some true}
  else if w == "underline" then {p with under := some true}
  else if w == "nobold" then {p with bold := some false}
  else if w == "noitalic" then {p with italic := some false}
  else if w == "nounderline" then {p with under := some false}
  else if w == "noinherit" then {p with noInherit := true}
  else if w == "inherit" then {p with noInherit := false}
  else if w.startsWith "#" then {p with fg := normColour w}
  else if w == "bg:" then {p with bg := ""}
  else if w.startsWith "bg:#" then {p with bg := normColour (w.drop 3).toString}
  else if w.startsWith "border:#" then {p with border := normColour (w.drop 7).toString}
  else p

private def fieldSpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 ||
    n == 0x202f || n == 0x205f || n == 0x3000

private def parsePaint (s : String) : Paint :=
  (s.splitToList fieldSpace).foldl parseElement {}

private def hasPaint (p : Paint) : Bool :=
  !p.fg.isEmpty || !p.bg.isEmpty || !p.border.isEmpty ||
    p.bold.isSome || p.italic.isSome || p.under.isSome

private def painted (p : Paint) := hasPaint p || p.noInherit

private def parseDecls (s : String) : Paint :=
  (s.splitOn ";").foldl (fun p decl =>
    match (trim decl).splitOn ": " with
    | ["color", fg] => {p with fg}
    | ["background-color", bg] => {p with bg}
    | ["font-weight", "bold"] => {p with bold := some true}
    | ["font-style", "italic"] => {p with italic := some true}
    | ["text-decoration", "underline"] => {p with under := some true}
    | _ => p) ({} : Paint)

private def putOver (p base : Paint) : Paint :=
  if p.noInherit then p else {
    fg := if p.fg.isEmpty then base.fg else p.fg
    bg := if p.bg.isEmpty then base.bg else p.bg
    border := if p.border.isEmpty then base.border else p.border
    bold := p.bold <|> base.bold
    italic := p.italic <|> base.italic
    under := p.under <|> base.under
  }

private def difference (p base : Paint) : Paint := {
  fg := if p.fg == base.fg then "" else p.fg
  bg := if p.bg == base.bg then "" else p.bg
  border := if p.border == base.border then "" else p.border
  bold := if p.bold == base.bold then none else p.bold
  italic := if p.italic == base.italic then none else p.italic
  under := if p.under == base.under then none else p.under
}

private def paintCSS (p : Paint) : String :=
  "; ".intercalate <| ([if p.fg.isEmpty then "" else "color: " ++ p.fg,
    if p.bg.isEmpty then "" else "background-color: " ++ p.bg,
    if p.bold == some true then "font-weight: bold" else "",
    if p.italic == some true then "font-style: italic" else "",
    if p.under == some true then "text-decoration: underline" else ""]
    : List String).filter (!·.isEmpty)

-- Overrides use the base theme's inherited colours, not the previous line
-- colour. The XML, when present, can also describe invisible attributes such
-- as a border or "nobold" that have no representation in the stylesheet.
private def attribute? (tag key : String) : Option String := do
  let _ :: suffix :: _ := tag.splitOn key | none
  let '=' :: rest := (trim suffix).toList | none
  let q :: cs := rest.dropWhile Char.isWhitespace | none
  guard (q == '"' || q == '\'')
  return String.ofList (cs.takeWhile (· != q))

private def xmlEntries (xml : String) : List (String × Paint) :=
  (((xml.splitOn "<entry").drop 1).filterMap fun part => do
    let tag := (part.splitOn ">").headD ""
    let name ← attribute? tag "type"
    let val ← attribute? tag "style"
    return (name, parsePaint val)).reverse

private def relativeXML (entries : List (String × Paint)) (key : String)
    (textPaint bg : Paint) : Paint :=
  let parent := (scopes key).foldr (fun k base =>
    putOver ((entries.lookup k).getD {}) base) textPaint
  difference (putOver ((entries.lookup key).getD {}) parent) bg

-- Empty declarations are omitted from a CSS dump. These built-in overrides
-- (negative font attributes or a border) nevertheless get a span in inline
-- mode. XML themes supply this information directly in their entries.
private def unprinted (style : String) : List String :=
  if style == "bw" then ["Error","KeywordPseudo","KeywordType","CommentPreproc","CommentPreprocFile"]
  else if (["algol","algol_nu","emacs","friendly","pygments","vim","vs"] : List String).contains style
    then ["Error"]
  else []

private def range? (s : String) : Option (Int × Int) := do
  match s.splitOn ":" with
  | [left] =>
    let n ← intArg? left false
    return (n, n)
  | [left,right] =>
    let a ← intArg? left false
    let b ← intArg? right false
    return (a,b)
  | _ => none

private structure Geometry where
  pfx : String := ""
  tabWidth : Int := 8
  base : Int := 1
  numbers : Bool := false
  tableFlag : Bool := false
  links : Bool := false
  bare : Bool := false
  fragment : Bool := false
  inlined : Bool := false
  ranges : List (Int × Int) := []

private def geometry (o : Opts) : Geometry := {
  pfx := o.get "html-prefix" ""
  tabWidth := (intArg? (o.get "html-tab-width" "8") true).getD 8
  base := (intArg? (o.get "html-base-line" "1") true).getD 1
  numbers := o.has "html-lines"
  tableFlag := o.has "html-lines-table"
  links := o.has "html-linkable-lines"
  bare := o.has "html-prevent-surrounding-pre"
  fragment := o.has "html-only"
  inlined := o.has "html-inline-styles"
  ranges := (((o.get "html-highlight" "").splitOn ",").filterMap range?).mergeSort
    (fun x y => x.1 ≤ y.1)
}

private def tabStyle (w : Int) : String :=
  if w == 0 || w == 8 then "" else
    "-moz-tab-size: " ++ toString w ++ "; -o-tab-size: " ++ toString w ++
      "; tab-size: " ++ toString w ++ ";"

private def numberBase := "white-space: pre; -webkit-user-select: none; user-select: none; margin-right: 0.4em; padding: 0 0.4em 0 0.4em;"
private def textAdjust := " -webkit-text-size-adjust: none;"

private def updateRule (d : Dict) (name : String) (v : Option String) : Dict :=
  let ds := d.filter (fun pair => pair.1 != name)
  match v with
  | some body => (name,body) :: ds
  | none => ds

private structure Sheet where
  -- Absent and present-but-empty rules render differently in inline mode.
  rules : Dict
  target : String

private def makeSheet (css : String) (o : Opts) (g : Geometry) : Sheet := Id.run do
  let mut d := readCSS css
  let entries := xmlEntries o.styleXML
  let rawText := (entries.lookup "Text").getD {}
  let rawBg := (entries.lookup "Background").getD {}
  let bgRule := (d.lookup "Background").getD ";"
  let bg := putOver (parseDecls bgRule) (putOver rawBg rawText)
  let textPaint := if !entries.isEmpty then putOver rawText bg
    else putOver (parseDecls ((d.lookup "Line").getD "")) bg
  let textDiff := difference textPaint bg
  if hasPaint textDiff then d := ("Text",paintCSS textDiff) :: d
  if entries.isEmpty then
    for k in unprinted o.style.toLower do
      if (d.lookup k).isNone then d := (k,"") :: d
  else
    for (k,_) in classes do
      if (d.lookup k).isNone then
        let delta := relativeXML entries k textPaint bg
        if hasPaint delta && (paintCSS delta).isEmpty then d := (k,"") :: d

  let userHl := parsePaint (o.get "html-highlight-style" "")
  let hl := if painted userHl then putOver userHl textPaint else
    match entries.lookup "LineHighlight" with
    | some v => if painted v then putOver v textPaint else
        putOver (parseDecls ((d.lookup "LineHighlight").getD "")) textPaint
    | none => putOver (parseDecls ((d.lookup "LineHighlight").getD "")) textPaint
  if painted userHl then
    let diff := difference hl bg
    d := updateRule d "LineHighlight" (if hasPaint diff then some (paintCSS diff) else none)
  let userLn := parsePaint (o.get "html-lines-style" "")
  if painted userLn then
    let diff := difference (putOver userLn textPaint) bg
    d := updateRule d "LineNumbers" (some (numberBase ++ paintCSS diff))

  let tabs := tabStyle g.tabWidth
  let preRule := (d.lookup "PreWrapper").getD (bgRule ++ textAdjust)
  let pre := if preRule.endsWith textAdjust then
    (preRule.dropEnd textAdjust.length).toString ++ tabs ++ textAdjust
    else preRule ++ tabs
  d := updateRule d "Background" (some (bgRule ++ tabs))
  d := updateRule d "PreWrapper" (some (pre ++ (if g.ranges.isEmpty then "" else "display: grid;")))
  return {rules := d, target := paintCSS hl}

private def ruleLine (label selector body : String) : String :=
  "/* " ++ label ++ " */ " ++ selector ++ " { " ++ body ++ " }\n"

private def sheetCSS (sheet : Sheet) (g : Geometry) : String := Id.run do
  let mut css := ""
  let outer := "." ++ g.pfx ++ "chroma ." ++ g.pfx
  for (k,c) in classes do
    let decl := (sheet.rules.lookup k).getD ""
    if !decl.isEmpty then
      let selector := if k == "PreWrapper" || k == "Background" then "." ++ g.pfx ++ c else outer ++ c
      css := css ++ ruleLine k selector (if g.inlined then compactCSS decl else decl)
    if k == "PreWrapper" then
      if g.numbers && g.tableFlag then
        css := css ++ ruleLine "LineTableTD" (outer ++ "lntd:last-child") "width: 100%;"
      if (g.numbers || g.tableFlag) && !sheet.target.isEmpty then
        css := css ++ ruleLine "LineNumbers targeted by URL anchor" (outer ++ "ln:target") sheet.target
        css := css ++ ruleLine "LineNumbersTable targeted by URL anchor" (outer ++ "lnt:target") sheet.target
  return css

private def selectsHTML (o : Opts) : Bool :=
  !o.has "json" && (o.has "html" || (!o.has "svg" && o.formatter == "html"))

private def quoteMessage (s : String) : String := Id.run do
  let mut q := "\""
  for c in s.toList do
    let part := match c.toNat with
      | 7 => "\\a" | 8 => "\\b" | 9 => "\\t" | 10 => "\\n"
      | 11 => "\\v" | 12 => "\\f" | 13 => "\\r" | 34 => "\\\"" | 92 => "\\\\"
      | n =>
        if n < 32 || n == 127 then "\\x" ++ ((hex8 n).takeEnd 2).toString
        else if (0x80 ≤ n && n ≤ 0xa0) || n == 0x2028 || n == 0x2029 || n == 0xfeff then
          "\\u" ++ ((hex8 n).takeEnd 4).toString
        else String.singleton c
    q := q ++ part
  return q ++ "\""

private def badStyleWord? (w : String) : Option String :=
  let known := ["","bold","nobold","italic","noitalic","underline","nounderline","inherit","noinherit","bg:"]
  if known.contains w then none else
    let col := if w.startsWith "#" then some ("colour", w)
      else if w.startsWith "bg:#" then some ("background colour", (w.drop 3).toString)
      else if w.startsWith "border:#" then some ("border colour", (w.drop 7).toString)
      else none
    match col with
    | some (name,v) => if (normColour v).isEmpty then some ("invalid " ++ name ++ " " ++ quoteMessage w) else none
    | none => some ("unknown style element " ++ quoteMessage w)

private def badEntry? (o : Opts) (key label : String) : Option String := do
  let err ← ((o.get key "").splitToList fieldSpace).findSome? badStyleWord?
  return "invalid entry for " ++ label ++ ": " ++ err

private def rangeIntError? (part label : String) : Option String := Id.run do
  let msg := label ++ " value of range should be integer not " ++ quoteMessage part ++
      ": strconv.ParseInt: parsing " ++ quoteMessage part ++ ": "
  let some n := intArg? part false | return some (msg ++ "invalid syntax")
  if n < -9223372036854775808 || n > 9223372036854775807 then
    return some (msg ++ "value out of range")
  return none

private def rangeError? (range : String) : Option String :=
  match range.splitOn ":" with
  | [left] => rangeIntError? left "min"
  | [left,right] => rangeIntError? left "min" <|> rangeIntError? right "max"
  | _ => some ("range should be N[:M], not " ++ quoteMessage range)

-- Formatter-level errors, after command-line scalar parsing and style lookup.
-- The caller supplies the executable diagnostic prefix/newline and exit code.
def optionError? (o : Opts) : Option String :=
  badEntry? o "html-highlight-style" "LineHighlight" <|>
  badEntry? o "html-lines-style" "LineNumbers" <|>
  (let h := o.get "html-highlight" ""
   if selectsHTML o && !h.isEmpty then (h.splitOn ",").findSome? rangeError? else none)

-- When the selected formatter is HTML its settings are used to write CSS;
-- otherwise the CLI uses a fresh HTML formatter with default layout.
def styles (css : String) (o : Opts) : String :=
  if o.flags.isEmpty && o.values.isEmpty then css
  else if selectsHTML o then
    let g := geometry o
    sheetCSS (makeSheet css o g) g
  else if !painted (parsePaint (o.get "html-highlight-style" "")) &&
      !painted (parsePaint (o.get "html-lines-style" "")) then css
  else sheetCSS (makeSheet css o {}) {}

-- Split token payloads, rather than the already-generated markup: an LF
-- belongs to the preceding piece and retains that token's class. A final LF
-- terminates its line and does not create an extra empty numbered line.
private abbrev SplitAcc := List (List Tok) × List Tok

private def cutParts (kind : String) (st : SplitAcc) : List String → SplitAcc
  | [] => st
  | [tail] => if tail.isEmpty then st else (st.1, ⟨kind, tail⟩ :: st.2)
  | s :: t :: ss =>
    let line := (⟨kind, s ++ "\n"⟩ :: st.2).reverse
    cutParts kind (line :: st.1, []) (t :: ss)

private def pushToken (st : SplitAcc) (t : Tok) : SplitAcc :=
  cutParts t.kind st (t.val.splitOn "\n")

private def finishRows : SplitAcc → List (List Tok)
  | (doneRows, []) => doneRows.reverse
  | (doneRows, t :: ts) => ((t :: ts).reverse :: doneRows).reverse

def splitLines (ts : List Tok) : List (List Tok) :=
  finishRows (ts.foldl pushToken ([],[]))

private def NonemptyRows (ls : List (List Tok)) : Prop := ∀ row ∈ ls, row ≠ []

private theorem cut_nonempty (kind : String) (parts : List String) (st : SplitAcc)
    (h : NonemptyRows st.1) : NonemptyRows (cutParts kind st parts).1 := by
  induction parts generalizing st with
  | nil => exact h
  | cons x xs ih =>
    cases xs with
    | nil => simp only [cutParts]; split <;> exact h
    | cons y rest =>
      apply ih
      intro row hr
      rcases List.mem_cons.mp hr with eq | mem
      · subst row; simp
      · exact h _ mem

private theorem collect_nonempty (ts : List Tok) (st : SplitAcc) (h : NonemptyRows st.1) :
    NonemptyRows (ts.foldl pushToken st).1 := by
  induction ts generalizing st with
  | nil => exact h
  | cons t ts ih => exact ih (pushToken st t) (cut_nonempty _ _ _ h)

private theorem finish_nonempty (st : SplitAcc) (h : NonemptyRows st.1) :
    NonemptyRows (finishRows st) := by
  obtain ⟨ls, pending⟩ := st
  cases pending with
  | nil =>
    intro row hr
    exact h _ (List.mem_reverse.mp hr)
  | cons t ts =>
    intro row hr
    rcases List.mem_cons.mp (List.mem_reverse.mp hr) with eq | mem
    · subst row; simp
    · exact h _ mem

-- Padding and anchor generation never count an empty token-list row, even if
-- the last token ends in LF or the lexer hands us empty tokens.
theorem splitLines_row_nonempty (ts : List Tok) (row : List Tok)
    (h : row ∈ splitLines ts) : row ≠ [] :=
  finish_nonempty _ (collect_nonempty ts ([],[]) (by intro _ hm; cases hm)) _ h

private def escape (s : String) : String :=
  (((s.replace "&" "&amp;").replace "<" "&lt;").replace ">" "&gt;"
    |>.replace "\"" "&#34;").replace "'" "&#39;"

private def quotedAttr (name val : String) := " " ++ name ++ "=\"" ++ val ++ "\""
private def modeAttr (g : Geometry) (v : String) :=
  quotedAttr (if g.inlined then "style" else "class") v

private abbrev AttrMap := Std.HashMap String String

private def attrs (s : Sheet) (g : Geometry) : AttrMap := Id.run do
  let mut cache : AttrMap := {}
  for (k,c) in ("Text","") :: classes do
    let a := if g.inlined then
        let rule := (k :: scopes k).findSome? (fun key => s.rules.lookup key)
        match rule with
        | some body => modeAttr g (compactCSS body)
        | none => ""
      else if c.isEmpty then "" else modeAttr g (g.pfx ++ c)
    cache := cache.insert k a
  return cache

private def attrAt (a : AttrMap) (k : String) : String := (a[k]?).getD ""

private def tokenAttr (a : AttrMap) (k : String) : String :=
  match a[k]? with
  | some v => v
  | none => ((scopes k).findSome? fun p => a[p]?).getD ""

private def spanTag (attr : String) : String := "<span" ++ attr ++ ">"

private def appendTokens (a : AttrMap) (acc : String) (line : List Tok) : String :=
  line.foldl (fun out t =>
    let attr := tokenAttr a t.kind
    if attr.isEmpty then out ++ escape t.val
    else out ++ spanTag attr ++ escape t.val ++ "</span>") acc

private def drawNumber (g : Geometry) (a : AttrMap) (width : Nat) (n : Int)
    (table : Bool) : String := Id.run do
  let digits := toString n
  let padded := String.ofList (List.replicate (width - digits.length) ' ') ++ digits
  let attr := attrAt a (if table then "LineNumbersTable" else "LineNumbers")
  let nl := if table then "\n" else ""
  if g.links then
    let idVal := "L" ++ digits
    let idAttr := quotedAttr "id" idVal
    let href := quotedAttr "href" ("#" ++ idVal)
    return spanTag (attr ++ idAttr) ++ "<a" ++ attrAt a "LineLink" ++ href ++ ">" ++
      padded ++ "</a>" ++ nl ++ "</span>"
  return spanTag attr ++ padded ++ nl ++ "</span>"

private def inlineDecl (s : Sheet) (k : String) := compactCSS ((s.rules.lookup k).getD "")

private def wrapLine (n : Int) : Int :=
  if n > 9223372036854775807 then n - 18446744073709551616 else n

private def linesBody (s : Sheet) (a : AttrMap) (g : Geometry) (ls : List (List Tok)) : String := Id.run do
  let table := g.numbers && g.tableFlag
  let width := (toString (wrapLine (g.base + (ls.length : Int) - 1))).length
  let lineOpen := spanTag (attrAt a "Line")
  let hiOpen := spanTag (modeAttr g (if g.inlined then inlineDecl s "Line" ++ " " ++ inlineDecl s "LineHighlight"
    else g.pfx ++ "line " ++ g.pfx ++ "hl"))
  let contentOpen := spanTag (attrAt a "CodeLine")
  let numsHiOpen := spanTag (attrAt a "LineHighlight")
  let mut numBody := ""
  let mut code := ""
  let mut n := g.base
  let mut ranges := g.ranges
  for line in ls do
    ranges := ranges.dropWhile fun r => r.2 < n
    let hi := match ranges with
      | (lo,top) :: _ => lo ≤ n && n ≤ top
      | [] => false
    let num := if g.numbers && (!g.bare || table) then drawNumber g a width n table else ""
    if table then
      if hi then numBody := numBody ++ numsHiOpen ++ num ++ "</span>"
      else numBody := numBody ++ num
    if !g.bare then
      code := code ++ (if hi then hiOpen else lineOpen)
      if !table then code := code ++ num
      code := code ++ contentOpen
    code := appendTokens a code line
    if !g.bare then code := code ++ "</span></span>"
    n := wrapLine (n + 1)

  let pre := "<pre" ++ attrAt a "PreWrapper" ++ ">"
  if !g.bare then code := pre ++ "<code>" ++ code ++ "</code></pre>"
  if !table then return code
  if !g.bare then numBody := pre ++ numBody ++ "</pre>"
  let td := attrAt a "LineTableTD"
  let tdLast := if g.inlined then modeAttr g (inlineDecl s "LineTableTD" ++ ";width:100%") else td
  return "<div" ++ attrAt a "PreWrapper" ++ ">\n<table" ++ attrAt a "LineTable" ++
    "><tr><td" ++ td ++ ">\n" ++ numBody ++ "</td>\n<td" ++ tdLast ++ ">\n" ++
    code ++ "</td></tr></table>\n</div>\n"

def render (css : String) (o : Opts) (ts : List Tok) : String := Id.run do
  let g := geometry o
  let s := makeSheet css o g
  let a := attrs s g
  let fragment := linesBody s a g (splitLines ts)
  if g.fragment then return fragment
  let stylesheet := if g.inlined then "" else
    "<style type=\"text/css\">\n" ++ sheetCSS s g ++ "body { " ++ inlineDecl s "Background" ++ "; }\n</style>"
  return "<html>\n" ++ stylesheet ++ "<body" ++ attrAt a "Background" ++ ">\n" ++
    fragment ++ "\n</body>\n</html>\n"

end Chrom.Html

