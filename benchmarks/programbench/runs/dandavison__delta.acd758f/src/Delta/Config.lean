import Delta.Types
import Delta.Style
import Delta.Manual
namespace Delta.Config
open Delta.Types Delta.Style

def iniValue (s : String) : String := Id.run do
  let mut quote := false
  let mut back := false
  let mut x := ""
  for c in (trim s).toList do
    if back then
      x := x.push (if c == 't' then '\t' else if c == 'n' then '\n' else c)
      back := false
    else if c == '\\' then back := true
    else if c == '"' then quote := !quote
    else if (c == '#' || c == ';') && !quote then break
    else x := x.push c
  return if s.trimAscii.endsWith "\"" then x else trim x

def parseIni (cfg : String) : List (String × String × String) := Id.run do
  let mut sec := "-"
  let mut items := []
  for l in lines cfg do
    let s := trim l
    if s.startsWith "[" then
      let heading := trim (((drop s 1).splitOn "]").headD "")
      sec := if heading.toLower == "delta" then ""
        else if heading.toLower.startsWith "delta " || heading.toLower.startsWith "delta." then iniValue (drop heading 6)
        else "-"
    else if sec != "-" && s != "" && !s.startsWith "#" && !s.startsWith ";" then
      let xs := s.splitOn "="
      let key := (trim (xs.headD "")).toLower
      let val := if xs.length < 2 then "true" else iniValue (String.intercalate "=" xs.tail)
      items := (sec,key,val) :: items
  return items

def loadOptions (cli env : Options) (config : String) : Options := Id.run do
  let tbl := parseIni config
  let subsec := fun (s : String) => tbl.filterMap fun (k,x) => if k == s then some x else none
  let opts := cli ++ subsec ""
  let cfgFeat := (lookup opts "features").getD ""
  let envFeat := (lookup env "DELTA_FEATURES").getD cfgFeat
  let feats := if envFeat.startsWith "+" then cfgFeat ++ " " ++ drop envFeat 1 else envFeat
  let mut extra : Options := []
  for f in words feats do
    let localOpts := subsec f
    if ["raw","color-only","navigate","hyperlinks","line-numbers","side-by-side","diff-highlight","diff-so-fancy"].contains f then
      extra := (f,"true") :: extra
    for g in words ((lookup localOpts "features").getD "") do
      extra := (g,"true") :: subsec g ++ extra
    extra := localOpts ++ extra
  return opts ++ extra

def bgDefault (c : Cfg) (plus emph : Bool) :=
  if c.rgb then
    if c.light then (if plus then (if emph then "#a0efa0" else "#d0ffd0") else if emph then "#ffc0c0" else "#ffe0e0")
    else (if plus then (if emph then "#006000" else "#002800") else if emph then "#901011" else "#3f0001")
  else if c.light then (if plus then (if emph then "157" else "194") else if emph then "217" else "224")
  else if plus then (if emph then "28" else "22") else if emph then "124" else "52"

def numFmt (c : Cfg) (left : Bool) :=
  if left then c.get "line-numbers-left-format" (if c.side then "│{nm:^4}│" else "{nm:^4}⋮")
  else c.get "line-numbers-right-format" (if c.side then "│{np:^4}│" else "{np:^4}│")

def baseStyle (c : Cfg) (key : String) : String :=
  let fancy := c.flag "diff-so-fancy"
  let hl := c.flag "diff-highlight"
  let raw := c.flag "raw"
  let orig := (c.flag "color-only" || raw || hl)
  match key with
  | "merge-conflict-ours-diff-header-decoration-style" | "merge-conflict-theirs-diff-header-decoration-style" => "box"
  | "file-style" => if orig then "raw" else if fancy then "bright-yellow" else "blue"
  | "commit-style" => "raw"
  | "file-decoration-style" => if orig then "" else if fancy then "bold yellow ul ol" else "blue ul"
  | "hunk-header-style" => if orig then "raw" else if fancy then "file line-number bold syntax" else "line-number syntax"
  | "hunk-header-decoration-style" => if orig then "" else if fancy then "magenta box" else "blue box"
  | "line-numbers-left-style" | "line-numbers-right-style" | "hunk-header-file-style"
  | "hunk-header-line-number-style" | "inline-hint-style" => "blue"
  | "line-numbers-minus-style" => "88"
  | "line-numbers-plus-style" => "28"
  | "line-numbers-zero-style" => "#444444"
  | "grep-file-style" => "magenta"
  | "grep-line-number-style" => "green"
  | "whitespace-error-style" => "magenta reverse"
  | "zero-style" => if raw || fancy || hl then "normal" else "syntax"
  | _ =>
    if key.startsWith "plus-" || key.startsWith "minus-" then
      let plus := key.startsWith "plus"
      let emph := key.contains "-emph-"
      let col := if plus then "green" else "red"
      if key.contains "empty-line" then "normal auto"
      else if key.contains "non-emph" then (if plus then "plus-style" else "minus-style")
      else if raw then col
      else if hl then col ++ (if emph then " reverse" else "")
      else if fancy then "bold " ++ col ++ (if emph then " " ++ bgDefault c plus false else "")
      else if plus || c.flag "side-by-side" then "syntax auto" else "normal auto"
    else ""

def styleSpec (c : Cfg) (key : String) : String := Id.run do
  let mut k := key
  for _ in [:16] do
    let base := baseStyle c k
    let s := c.get k base
    let s := if !k.endsWith "decoration-style" && !["file-style","commit-style","hunk-header-style"].contains k then s.replace "underline" "ul" else s
    if s.endsWith "-style" && !(s.contains ' ') then k := s
    else
      if !s.contains "auto" then return s
      if k.startsWith "line-numbers-" then return s.replace "auto" base
      let col := if k.startsWith "plus-" || k.startsWith "minus-" then
        bgDefault c (k.startsWith "plus-") (k.contains "-emph-")
        else "normal"
      let mut n := 0
      let mut out := []
      for word in splitStyle s do
        if !(cols [word]).isEmpty then n := n+1
        out := (if word == "auto" then (if n == 1 then "normal" else col) else word) :: out
      return String.intercalate " " out.reverse
  return "normal"

def paint (c : Cfg) (key : String) := parseStyle c (styleSpec c key)
def palette (c : Cfg) := words (c.get "blame-palette" (if c.light then "#FFFFFF #DDDDDD #BBBBBB" else "#000000 #222222 #444444"))
def label (c : Cfg) (kind : String) := c.get ("file-" ++ kind ++ "-label")
  (if kind == "modified" then (if c.flag "navigate" then "Δ" else "") else kind ++ ":")
def hunkLabel (c : Cfg) := c.get "hunk-label" (if c.flag "navigate" then "•" else "")
def navRegex (c : Cfg) := c.get "navigate-regex" (if c.flag "navigate" then
  "^(commit|" ++ String.intercalate "|" ((["added","removed","renamed","modified"].map (label c)) ++ [hunkLabel c]) ++ ")" else "")

def options (cli env : Options) (cfg : String) : Except String (Cfg × String) := do
  let opts := loadOptions cli env cfg
  let opts := if (lookup cli "light").isSome && (lookup cli "dark").isNone then ("dark","false") :: opts
    else if (lookup cli "dark").isSome && (lookup cli "light").isNone then ("light","false") :: opts else opts
  let o : Cfg := {opts}
  if o.flag "light" && o.flag "dark" then throw "--light and --dark cannot be used together."
  let defTheme := if o.flag "light" then "GitHub" else "Monokai Extended"
  let th := o.get "syntax-theme" ((lookup env "BAT_THEME").getD defTheme)
  let th := if th.toLower == "none" then "none" else th
  let unknown := th != "none" && !(Manual.themes.contains ("\t" ++ th ++ "\n"))
  let theme := if unknown then defTheme else th
  let warning := if unknown then esc ++ "33m[bat warning]" ++ reset ++ ": Unknown theme '" ++ th ++ "', using default.\n" else ""
  let light := o.flag "light" || (!o.flag "dark" && Manual.themes.contains ("light\t" ++ theme ++ "\n"))
  let tc := o.get "true-color" (o.get "24-bit-color" "auto")
  let rgb := tc == "always" || (tc == "auto" && ["truecolor","24bit"].contains ((lookup env "COLORTERM").getD ""))
  let width0 := ((lookup env "width").getD "80").toNat?.getD 80
  let w := o.get "width" (toString width0)
  let varWidth := w == "variable"
  let some width := (if varWidth then some width0 else if w.startsWith "+" || w.startsWith "-" then (drop w 1).toNat? else w.toNat?)
    | throw ("Invalid value for width: \"" ++ w ++ "\" is not an integer")
  if w.startsWith "-" && width > width0 then throw ("Invalid value for width: the current terminal width of " ++ toString width0 ++ " minus " ++ toString width ++ " is negative")
  let width := if w.startsWith "-" then width0-width else width
  let side := o.flag "side-by-side" && !(o.flag "color-only")
  let keep := o.flag "raw" || o.flag "color-only" || o.flag "keep-plus-minus-markers"
  let numbers := o.flag "line-numbers" || (side && (!o.flag "no-gitconfig" || (lookup cli "side-by-side").isSome))
  let c := {o with light, theme, rgb, side, width, keep, variableWidth := varWidth, numbers, tabs := o.num "tabs" (if o.flag "raw" || o.flag "color-only" then 0 else 8)}
  let wrap := o.get "wrap-max-lines" "2"
  if wrap != "unlimited" && wrap.toNat?.isNone then throw "Invalid wrap-max-lines argument: invalid digit found in string"
  let pct := o.get "wrap-right-percent" "37"
  if (pct.replace "." "").toInt?.isNone then throw ("Could not parse wrap-right-percent argument " ++ pct ++ ": invalid float literal.")
  if pct.startsWith "-" || ((pct.splitOn ".").headD "").toNat?.getD 0 > 100 then throw "Invalid value for wrap-right-percent, not between 0 and 100."
  for (k,v) in c.opts do
    if k.endsWith "-style" then
      if v.endsWith "-style" && !v.contains ' ' && !c.has v && !Manual.specs.any (fun x => x.name == v) then throw ("Style key not found in git config: delta." ++ v)
      if let some e := checkStyle c k (styleSpec c k) then throw e
    if (k == "commit-regex" || k == "word-diff-regex") && (["[","(","*","+","?","\\"].contains v || (v.contains '[' && !v.contains ']') || (v.contains '(' && !v.contains ')')) then
      throw ("Invalid " ++ k ++ ": " ++ v ++ ". The value must be a valid Rust regular expression. See https://docs.rs/regex.")
  for name in palette c do
    if (color rgb true name.toLower).isNone then throw ("Invalid color or style attribute: " ++ name)
  return (c,warning)

def shown (s : String) : String :=
  if s == "" || s.toList.any (fun c => c.isWhitespace || "'\":{}^|\\/".contains c) then "'" ++ s ++ "'" else s

def showStyle (c : Cfg) (name : String) :=
  let spec := styleSpec c name
  let ws := splitStyle spec
  let p := parseStyle c spec
  p.wrap (if ws.contains "raw" then "raw" else describe p (ws.contains "syntax") (ws.contains "omit"))

def ansiFill (c : Cfg) := c.flag "terminal" && c.get "line-fill-method" != "spaces"

def display (c : Cfg) : String := Id.run do
  let mut out := ""
  let row := fun (k v : String) => "    " ++ k ++ spaces (30-k.length) ++ "= " ++ v ++ "\n"
  let styles := words "commit file hunk-header minus minus-non-emph minus-emph minus-empty-line-marker zero plus plus-non-emph plus-emph plus-empty-line-marker grep-file grep-line-number whitespace-error"
  for name in styles do
    let k := name ++ "-style"
    out := out ++ row k (showStyle c k)
  out := out ++ row "blame-palette" (String.intercalate " " ((palette c).map fun s => (parseStyle c ("normal " ++ s)).wrap s))
  out := out ++ row "true-color" (toString c.rgb)
  for kind in ["added","modified","removed","renamed"] do
    out := out ++ row ("file-" ++ kind ++ "-label") (shown (label c kind))
  out := out ++ row "right-arrow" (shown (c.get "right-arrow" "⟶  ")) ++ row "hyperlinks" (toString (c.flag "hyperlinks"))
  if c.flag "hyperlinks" then out := out ++ row "hyperlinks-file-link-format" (shown (c.get "hyperlinks-file-link-format" "file://{path}"))
  out := out ++ row "inspect-raw-lines" (c.get "inspect-raw-lines" "true") ++ row "keep-plus-minus-markers" (toString c.keep) ++ row "line-numbers" (toString c.numbers)
  if c.numbers then
    for k in ["minus","zero","plus","left","right"] do
      let name := "line-numbers-" ++ k ++ "-style"
      out := out ++ row name (showStyle c name)
    out := out ++ row "line-numbers-left-format" (shown (numFmt c true)) ++ row "line-numbers-right-format" (shown (numFmt c false))
  let d := c.get "max-line-distance" "0.6"
  out := out ++ row "max-line-distance" (if d.endsWith ".0" then take d (d.length-2) else d)
  out := out ++ row "max-line-length" (c.get "max-line-length" "3000") ++ row "diff-stat-align-width" (c.get "diff-stat-align-width" "48")
  let nav := navRegex c
  out := out ++ row "line-fill-method" (if ansiFill c then "ansi" else "spaces") ++ row "navigate" (toString (c.flag "navigate")) ++ row "navigate-regex" (if nav == "" then "" else shown nav)
  out := out ++ row "pager" (c.get "pager" "none") ++ row "paging" (c.get "paging" "auto") ++ row "side-by-side" (toString c.side) ++ row "syntax-theme" c.theme
  out := out ++ row "width" (if c.variableWidth then "variable" else toString c.width) ++ row "tabs" (toString c.tabs) ++ row "word-diff-regex" (shown (c.get "word-diff-regex" "\\w+"))
  return out
end Delta.Config
