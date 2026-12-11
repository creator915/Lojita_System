import Delta.Types
import Delta.Style
import Delta.Config
import Delta.Syntax
import Delta.Edits
namespace Delta.Body
open Delta.Types Delta.Style Delta.Config

def wc (c : Char) : Nat :=
  let n := c.toNat
  if n < 32 || (n >= 0x300 && n < 0x370) || n == 0x200d || n == 0xfe0f then 0
  else if (n >= 0x2e80 && n <= 0xa4cf) || (n >= 0xac00 && n <= 0xd7a3) || (n >= 0xff01 && n <= 0xff60) || (n >= 0x1f300 && n <= 0x1faff) then 2
  else 1

def columns (s : String) := (strip s).toList.foldl (fun n x => n + wc x) 0
def link (url s : String) := "\x1b]8;;" ++ url ++ "\x1b\\" ++ s ++ "\x1b]8;;\x1b\\"

def fileLink (c : Cfg) (path : String) (num : Nat) (s : String) :=
  if c.flag "hyperlinks" && path != "" then
    let abs := if path.startsWith "/" then path else c.get "cwd" "/work" ++ "/" ++ path
    let url := ((c.get "hyperlinks-file-link-format" "file://{path}").replace "{path}" abs).replace "{line}" (toString num)
    link url s
  else s

structure Pos where
  path : String := ""
  m : Nat := 0
  p : Nat := 0
  digits : Nat := 1
  deriving Inhabited

abbrev Runs := List (Paint × String)

def padded (spec s : String) (digits : Nat) :=
  let width := (String.ofList (spec.toList.filter Char.isDigit)).toNat?.getD 0
  let n := min 10000 (max digits width) - s.length
  let before := if spec.contains '>' then n else if spec.contains '<' then 0 else (n+1)/2
  spaces before ++ s ++ spaces (n-before)

def numbers (c : Cfg) (pos : Pos) (kind : String) (left blank : Bool) : Runs := Id.run do
  if !c.numbers then return []
  let style := paint c (if left then "line-numbers-left-style" else "line-numbers-right-style")
  let fs := (numFmt c left).splitOn "{"
  let sep := if !left && c.side && ansiFill c && c.width % 2 == 1 then " " else ""
  let mut runs := [(style,sep ++ fs.headD "")]
  for f in fs.tail do
    let fmt := f.splitOn "}"
    let x := fmt.headD ""
    let m := x.startsWith "nm"
    if m || x.startsWith "np" then
      let num := if m then pos.m else pos.p
      let present := !blank && (kind == "zero" || kind == (if m then "minus" else "plus"))
      let part := if kind == "zero" then "zero" else if m then "minus" else "plus"
      let p := paint c ("line-numbers-" ++ part ++ "-style")
      let txt := padded x (if present then toString num else "") pos.digits
      let txt := if present && !m then fileLink c pos.path num txt else txt
      runs := runs ++ [(p,txt), (style,String.intercalate "}" fmt.tail)]
    else runs := runs ++ [(style,"{" ++ f)]
  return runs

def tokens (c : Cfg) (path s : String) : Tokens :=
  let n := c.num "max-syntax-highlighting-length" 400
  if n == 0 || n >= s.length then Syntax.highlight c path s
  else Syntax.highlight c path (take s n) ++ [(drop s n,"")]

def highlighted (c : Cfg) (path s : String) (p : Paint := {}) :=
  printRuns ((tokens c path s).map fun (x,fg) => ({p with fg},x))

def code (c : Cfg) (path kind : String) (a : Edited) : Runs × Paint := Id.run do
  let s := a.line
  let key := kind ++ "-style"
  let raw := (words (styleSpec c key)).contains "raw"
  let base := paint c key
  let mut runs : Runs := []
  if c.keep then
    runs := [(base, if kind == "minus" then "-" else if kind == "plus" then "+" else " ")]
  if raw then return (runs ++ scanAnsi s,base)
  let non := if a.emph.contains true then kind ++ "-non-emph-style" else key
  let emp := if a.emph.contains true then kind ++ "-emph-style" else key
  let regular := paint c non
  let marked := paint c emp
  let whitespace := paint c "whitespace-error-style"
  let syn := (splitStyle (styleSpec c non)).contains "syntax"
  let synEm := (splitStyle (styleSpec c emp)).contains "syntax"
  let flags := a.emph.toArray
  let trimmed := s.trimAsciiEnd.toString.length
  let cut := if kind == "plus" && !(trimmed > 0 && flags[trimmed-1]?.getD false && flags[trimmed]?.getD false) then trimmed else s.length
  let ts := if syn || synEm then tokens c path s else [(s,"")]
  let mut index := 0
  let mut last : Paint := {}
  let mut part := ""
  let mut chunks := []
  for (x,fg) in ts do
    for ch in x.toList do
      let flag := flags[index]?.getD false || (kind == "minus" && index >= trimmed && trimmed > 0 && flags[trimmed-1]?.getD false)
      let st := if flag then marked else regular
      let st := if index >= cut then whitespace
        else if (if flag then synEm else syn) then {st with fg} else st
      if st != last then
        if part != "" then chunks := (last,part) :: chunks
        last := st
        part := ""
      part := part.push ch
      index := index+1
  if part != "" then chunks := (last,part) :: chunks
  return (runs ++ chunks.reverse, regular)

def hasFill (p : Paint) := p.bg != "" || (p.attrs.contains "7" && p.fg != "")

def unified (c : Cfg) (pos : Pos) (kind : String) (a : Edited) : String :=
  let (rs,p) := code c pos.path kind a
  let gutter := numbers c pos kind true false ++ numbers c pos kind false false
  let fill := if !c.variableWidth && hasFill p then p.wrap (esc ++ "0K") else ""
  printRuns (gutter ++ rs) ++ fill ++ "\n"

def runWidth (rs : Runs) := rs.foldl (fun n x => n + columns x.2) 0

def splitRuns (rs : Runs) (n : Nat) : Runs × Runs := Id.run do
  let mut front := []
  let mut back := []
  let mut remaining := n
  for (st,txt) in rs do
    let mut part := ""
    let mut rest := ""
    for ch in txt.toList do
      if wc ch > remaining || !rest.isEmpty then
        remaining := 0
        rest := rest.push ch
      else
        remaining := remaining - wc ch
        part := part.push ch
    if !part.isEmpty then front := (st,part) :: front
    if !rest.isEmpty then back := (st,rest) :: back
  return (front.reverse,back.reverse)

def wrapRows (c : Cfg) (rs : Runs) (p : Paint) (width : Nat) : Array Runs := Id.run do
  if width < 2 then return #[rs]
  let mut out := #[]
  let mut rest := rs
  let mut len := runWidth rs
  let limit := if c.get "wrap-max-lines" == "unlimited" then len else c.num "wrap-max-lines" 2
  let hint := paint c "inline-hint-style"
  let hint := {hint with bg := p.bg}
  for _ in [:min limit len] do
    if len <= width then break
    let (head,tail) := splitRuns rest (width-1)
    let remain := runWidth tail
    let right := remain + 1 < width && remain*100 < width * (c.num "wrap-right-percent" 37)
    let sym := if right then c.get "wrap-right-symbol" "↴" else c.get "wrap-left-symbol" "↵"
    out := out.push (head ++ [(hint,sym)])
    if right then
      rest := (p,spaces (width-remain-1)) :: (hint,c.get "wrap-right-prefix-symbol" "…") :: tail
      len := width
    else
      rest := tail
      len := remain
  if len > width then
    let (head,_) := splitRuns rest (width-1)
    let trailing := ((splitRuns rest (width-1)).2).map fun (paint,_) => (paint,"")
    rest := head ++ trailing ++ [({},""),({attrs := ["7"]},"→")]
  return out.push rest

def panel (c : Cfg) (pos : Pos) (kind : String) (left : Bool) (a : Option Edited) : Array String × String := Id.run do
  let n := if left then c.width/2 else c.width - c.width/2
  let gutter := numbers c pos kind left false
  let blank := numbers c pos kind left true
  let width := min 100000 (n-runWidth gutter)
  let empty := printRuns blank ++ if left then spaces width else ""
  let some edit := a | return (#[],empty)
  let (rs,base) := code c pos.path kind edit
  let pad := !c.variableWidth && hasFill base
  let ws := wrapRows c rs base width
  let mut rows := #[]
  for r in ws, i in [:ws.size] do
    let k := width - runWidth r
    let space := if !left && pad && ansiFill c then base.wrap (esc ++ "0K") else if k == 0 then "" else if pad then base.wrap (spaces k) else if left then spaces k else ""
    let g := if i == 0 then gutter else blank
    rows := rows.push (printRuns (g ++ r) ++ space)
  return (rows,empty)

def sideLine (c : Cfg) (pos : Pos) (row : Row) (zero : Bool) : String := Id.run do
  let (a,x) := panel c pos (if zero then "zero" else "minus") true row.1
  let (b,y) := panel c pos (if zero then "zero" else "plus") false row.2
  let mut out := ""
  for i in [:max a.size b.size] do
    out := out ++ a[i]?.getD x ++ b[i]?.getD y ++ "\n"
  return out

def contextLine (c : Cfg) (pos : Pos) (s : String) : String :=
  let a : Edited := {line := s}
  if c.side then sideLine c pos (some a,some a) true else unified c pos "zero" a

def changes (c : Cfg) (pos : Pos) (ms ps : List String) : String := Id.run do
  let rows := Edits.align c ms ps
  let mut out := ""
  let mut loc := pos
  if c.side then
    for pair in rows do
      out := out ++ sideLine c loc pair false
      loc := {loc with m := loc.m + (if pair.1.isSome then 1 else 0), p := loc.p + (if pair.2.isSome then 1 else 0)}
  else
    for pair in rows do
      if let some a := pair.1 then
        out := out ++ unified c loc "minus" a
        loc := {loc with m := loc.m+1}
    for pair in rows do
      if let some a := pair.2 then
        out := out ++ unified c loc "plus" a
        loc := {loc with p := loc.p+1}
  return out
end Delta.Body
