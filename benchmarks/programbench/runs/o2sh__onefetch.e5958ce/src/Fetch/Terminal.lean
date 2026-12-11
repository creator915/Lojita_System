import Fetch.Types
import Fetch.Logos
import Fetch.Document
namespace Fetch.Terminal
open Fetch.Types Fetch.Logos Fetch.Document

def esc := "\x1b["
def sgr (code : String) := esc ++ code ++ "m"
def ansi (n : Nat) := toString (if n < 8 then n+30 else n+82)
def paint (code : String) (bold : Bool) (s : String) :=
  sgr (if bold then code ++ ";1" else code) ++ s ++ sgr "0"

def groupNumber (sep : String) (n : Nat) : String := Id.run do
  let digits := toString n
  let sym := match sep with
    | "comma" => ","
    | "space" => " "
    | "underscore" => "_"
    | _ => ""
  if sym.isEmpty || digits.length <= 3 then return digits
  let mut out := ""
  for (d,i) in digits.toList.zipIdx do
    if i > 0 && (digits.length - i) % 3 == 0 then out := out ++ sym
    out := out.push d
  return out

structure Style where
  logo : Logo
  palette : List String
  rgb : Bool
  bold : Bool
  title : String
  tilde : String
  underline : String
  label : String
  colon : String
  info : String

def style (o : Options) (st : SourceStats) (rgb : Bool) : Style :=
  let key := match st.languages.head? with
    | none => ""
    | some (lang,_) => if o.asciiLang.isEmpty then byName lang else o.asciiLang
  let logo := (lookup key).1
  let defaults := (if rgb then logo.rgb else logo.standard).splitOn " "
  let pal := o.asciiColors.map ansi ++ defaults.drop o.asciiColors.length
  let accent := pal.headD "37"
  let color := fun (i : Nat) (fallback : String) => (o.textColors[i]?.map ansi).getD fallback
  ⟨logo, pal, rgb, !o.noBold, color 0 accent, color 1 "39", color 2 "39", color 3 accent, color 4 "39", color 5 "39"⟩

def heading (s : Style) (i : Info) : List String :=
  let title := paint s.title s.bold
  let sep := if i.username.isEmpty then "" else " " ++ paint s.tilde s.bold "~" ++ " "
  let len := i.username.length + i.gitVersion.length + (if i.username.isEmpty then 0 else 3)
  [title i.username ++ sep ++ title i.gitVersion,
   sgr s.underline ++ String.ofList (List.replicate len '-') ++ sgr "39"]

def label (s : Style) (name : String) :=
  paint s.label s.bold name ++ paint s.colon s.bold ":" ++ " "

def many (s : Style) (name : String) (values : List String) : List String :=
  values.zipIdx.map fun (v,j) =>
    (if j == 0 then label s name else "") ++
      paint s.info false ((if j == 0 then "" else spaces (name.length+2)) ++ v)

def swatches : String :=
  String.join ((List.range 8).map fun n => sgr (toString (40+n)) ++ "   " ++ sgr "49")

def summary (n : Nat) (unit : String) (plural : String := "") :=
  if n == 0 then "" else toString n ++ " " ++ (if n == 1 then unit else
    if plural.isEmpty then unit ++ "s" else plural)

def withNotes (s : String) (notes : List String) : String :=
  let remarks := notes.filter (!·.isEmpty)
  if remarks.isEmpty then s else s ++ " (" ++ String.intercalate ", " remarks ++ ")"

def pending (i : Info) :=
  String.intercalate " " ([(i.modified,"+-"),(i.added,"+"),(i.deleted,"-")].filterMap fun (n,k) =>
    if n > 0 then some (toString n ++ k) else none)

def chunkPairs : List String → List String
  | [] => []
  | [s] => [s ++ " "]
  | a::b::rest => (a ++ " " ++ b) :: chunkPairs rest

def languageRows (s : Style) (o : Options) (st : SourceStats) : List String := Id.run do
  if st.languages.isEmpty then return []
  let total := st.loc
  let shown := st.languages.take o.numLanguages
  let other := total - (shown.map Prod.snd).sum
  let rows := if other > 0 then shown ++ [("Other",other)] else shown
  let tag := if st.languages.length > 1 then "Languages" else "Language"
  let mut bar := ""
  let mut entries := []
  for ((name,n),j) in rows.zipIdx do
    let (_,color,icon) := lookup (byName name)
    let dot := if o.nerd then icon else "●"
    let code := if name == "Other" then "7" else
      if s.rgb then "8;2;" ++ color else toString (j % 6 + 1)
    let width := max 1 ((26*n + total/2) / total)
    bar := bar ++ sgr ("4" ++ code) ++ spaces width ++ sgr "49"
    let (p,q) := binary n total
    let (a,b) := binary (p*100) q
    let pct := nearest (a*10) b
    let desc := name ++ " (" ++ toString (pct/10) ++ "." ++ toString (pct%10) ++ " %)"
    let chip := sgr ("3" ++ code) ++ dot ++ sgr "39" ++ " " ++ sgr s.info ++ desc ++ sgr "39"
    entries := chip :: entries
  return many s tag (bar :: chunkPairs entries.reverse)

def authorRows (s : Style) (o : Options) (i : Info) :=
  let tag := if i.authors.length > 1 then "Authors" else "Author"
  let width := ((i.authors.head?.map fun a => toString a.percent).getD "").length
  many s tag (i.authors.map fun a =>
    let pct := toString a.percent
    spaces (width-pct.length) ++ pct ++ "% " ++ a.name ++
    (if o.email then " <" ++ a.email ++ ">" else "") ++ " " ++ groupNumber o.separator a.count)

def descriptionLines (s : String) : List String := Id.run do
  let clean := s.map (fun c => if c.isWhitespace then ' ' else c)
  let words := (clean.splitOn " ").filter (!·.isEmpty)
  let mut rest := words
  let mut lines := []
  for _ in [:(words.length + 4) / 5] do
    lines := String.intercalate " " (rest.take 5) :: lines
    rest := rest.drop 5
  return lines.reverse

def field (s : Style) (o : Options) (i : Info) (k : String) : List String :=
  let one := fun name val => if (val : String).isEmpty then [] else many s name [val]
  let fmt := groupNumber o.separator
  match k with
  | "project" => if i.repoName.isEmpty then [] else
      one "Project" (withNotes i.repoName [summary i.branches "branch" "branches",summary i.tags "tag"])
  | "description" => many s "Description" (descriptionLines (i.description.getD ""))
  | "head" => one "HEAD" (withNotes i.shortId i.refs)
  | "pending" => one "Pending" (pending i)
  | "version" => one "Version" i.version
  | "created" => one "Created" i.created
  | "languages" => languageRows s o i.stats
  | "dependencies" => one "Dependencies" i.stats.dependencies
  | "authors" => authorRows s o i
  | "last-change" => one "Last change" i.lastChange
  | "contributors" => if i.contributors > o.numAuthors then one "Contributors" (fmt i.contributors) else []
  | "url" => one "URL" i.url
  | "commits" => one "Commits" (fmt i.commits ++ (if i.shallow then " (shallow)" else ""))
  | "churn" => many s ("Churn (" ++ fmt i.poolSize ++ ")") (i.churns.map fun (path,n) => path ++ " " ++ fmt n)
  | "lines-of-code" => if i.stats.loc == 0 then [] else one "Lines of code" (fmt i.stats.loc)
  | "size" => one "Size" (withNotes i.size [summary i.files "file"])
  | "license" => one "License" i.stats.license
  | _ => []

-- Art is parsed into runs, then each line is measured before colors are
-- applied. Width and padding do not depend on the length of ANSI escapes.
abbrev Runs := List (Nat × String)
def runs (line : String) : Runs :=
  match line.splitOn "\t" with
  | [] => []
  | first :: rest =>
    (0, first) :: rest.map fun r =>
      let n := (r.take 1).toString
      (if n == "a" then 10 else n.toNat?.getD 0, (r.drop 1).toString)

def customRuns (line : String) : Runs := Id.run do
  let chars := line.toList
  let mut buf := ""
  let mut result := []
  let mut col := 0
  let mut rest := chars
  for _ in chars do
    let c::tail := rest | break
    rest := tail
    if let '{' :: d :: '}' :: r := c::tail then
      if d.isDigit then
        result := (col,buf)::result
        col := d.toNat - '0'.toNat + 1
        rest := r
        buf := ""
        continue
    buf := buf.push c
  return ((col,buf)::result).reverse

def widthOf (r : Runs) := (r.map (fun p => p.2.length)).sum

-- Color changes do not occupy columns. Crop the entire drawing to its
-- visible bounding box, keeping interior spaces within their color run.
def crop (left right : Nat) (runs : Runs) : Runs := Id.run do
  let mut pos := 0
  let mut out := []
  for (c, part) in runs do
    if pos >= right then break
    let slice := ((part.take (right-pos)).drop (left-pos)).toString
    out := (c,slice) :: out
    pos := pos + part.length
  return out.reverse

def customArt (raw : String) : Nat × List Runs :=
  let lines := ((raw.replace "\r\n" "\n").splitOn "\n").dropWhile String.isEmpty
  let rows := (lines.map customRuns).map fun r => (r,String.join (r.map Prod.snd))
  let rows := (rows.reverse.dropWhile fun (_,x) => x.trimAscii.isEmpty).reverse
  let right := rows.foldl (fun n p => max n p.2.trimAsciiEnd.toString.length) 0
  let left := rows.foldl (fun n p => min n (p.2.length - p.2.trimAsciiStart.toString.length)) right
  (right - left, rows.map fun p => crop left right p.1)

def art (s : Style) (o : Options) : Nat × List String := Id.run do
  if o.noArt then return (0,[])
  let (w, lines) := match o.asciiInput with
    | none =>
      (s.logo.width, if s.logo.drawing.isEmpty then [] else (s.logo.drawing.splitOn "\n").map runs)
    | some raw => customArt raw
  let colors := "39" :: s.palette
  let formatted := lines.map fun line =>
    let pieces := line.map fun (n,x) => paint (colors[n]?.getD "39") s.bold x
    String.join pieces ++ spaces (w - widthOf line)
  return (w, formatted)

def render (o : Options) (i : Info) (rgb : Bool) (image : String) : String := Id.run do
  let s := style o i.stats rgb
  let header := if o.noTitle then [] else heading s i
  let body := (fields.filter o.showField).flatMap (field s o i)
  let text := (header ++ body ++ (if o.noPalette then [] else ["",swatches])).toArray
  if !image.isEmpty then
    let up := toString (2^32 - 2 : Nat)
    let down := toString (2^64 - 1 - text.size : Nat)
    let lines := text.toList.map fun row => esc ++ "s   " ++ row ++ esc ++ "u" ++ esc ++ "1B"
    return esc ++ "?7l" ++ image ++ esc ++ up ++ "A" ++ String.join lines ++ "\n" ++ esc ++ down ++ "B" ++ esc ++ "?7h"
  let (w, rows) := art s o
  let artRows := rows.toArray
  let mut out := esc ++ "?7l"
  for j in [:max text.size artRows.size] do
    if !artRows.isEmpty then
      out := out ++ artRows[j]?.getD (spaces w)
      if j < text.size then out := out ++ "   "
    out := out ++ text[j]?.getD "" ++ "\n"
  return out ++ esc ++ "?7h"

end Fetch.Terminal
