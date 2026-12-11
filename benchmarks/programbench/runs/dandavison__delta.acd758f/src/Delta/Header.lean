import Delta.Types
import Delta.Style
import Delta.Body
import Delta.Config
namespace Delta.Header
open Delta.Types Delta.Style Delta.Config Delta.Body

structure Border where
  box : Bool
  ul : Bool
  ol : Bool
  ink : Paint

def border (c : Cfg) (key : String) : Border :=
  let ds := splitStyle (styleSpec c (key ++ "-decoration-style"))
  let ws := splitStyle (styleSpec c (key ++ "-style"))
  let d := if c.flag "color-only" then [] else ds ++ ws.filter (["box","underline","overline"].contains ·)
  let p := paint c (key ++ "-decoration-style")
  ⟨d.contains "box", d.contains "ul" || d.contains "underline", d.contains "ol" || d.contains "overline", {p with attrs := p.attrs.filter (· != "4")}⟩

def Border.none (d : Border) := !d.box && !d.ul && !d.ol

def decorate (c : Cfg) (d : Border) (text : String) :=
  let size := columns text
  let width := if c.variableWidth then size else min c.width 100000
  let heavy := d.ink.attrs.contains "1"
  let draw := d.ink.wrap
  let bar := fun n => draw (String.ofList (List.replicate n (if heavy then '━' else '─')))
  if d.box then
    let top := bar size ++ draw (if heavy then "┓" else "┐")
    let bot := bar size ++
      (if d.ul then draw (if heavy then "┻" else "┴") ++ bar (width-size-1) else draw (if heavy then "┛" else "┘"))
    top ++ "\n" ++ text ++ draw (if heavy then "┃" else "│") ++ "\n" ++ bot ++ "\n"
  else
    (if d.ol then bar width ++ "\n" else "") ++ text ++ "\n" ++ (if d.ul then bar width ++ "\n" else "")

def commitLinks (c : Cfg) (s : String) : String := Id.run do
  let fmt := c.get "hyperlinks-commit-link-format"
  if !c.flag "hyperlinks" || fmt == "" then return s
  let renderWord := fun (w : String) =>
    if 7 ≤ w.length && w.length ≤ 40 && w.toList.all (fun x => x.isDigit || "abcdef".contains x) && !w.toList.all Char.isDigit then
      link (fmt.replace "{commit}" w) w else w
  let mut out := ""
  let mut w := ""
  for ch in s.toList do
    if ch.isAlphanum || ch == '_' then w := w.push ch
    else
      out := (out ++ renderWord w).push ch
      w := ""
  return out ++ renderWord w

def simple (c : Cfg) (key raw : String) : String :=
  let d := border c key
  let ws := splitStyle (styleSpec c (key ++ "-style"))
  let s := raw ++ if d.box then " " else ""
  if ws.contains "omit" then "" else
    let original := ws.contains "raw"
    let s := if original then s else strip s
    let s := if key == "commit" && !(original && d.none) then commitLinks c s else s
    decorate c d (if original then s else (paint c (key ++ "-style")).wrap s)

def transform (c : Cfg) (path : String) : String := Id.run do
  let cmd := c.get "file-transformation"
  if !cmd.startsWith "s" || cmd.length < 4 then return path
  let sep := take (drop cmd 1) 1
  let parts := (((drop cmd 2).replace ("\\" ++ sep) "\x01").splitOn sep).map (·.replace "\x01" sep)
  let a := ((parts.headD "").replace "\\." ".").replace "\\/" "/"
  let b := parts[1]?.getD ""
  if a == "^.*/" || a == ".*/" then return b ++ ((path.splitOn "/").getLast?.getD path)
  if a.startsWith "^" then
    let old := drop a 1
    if old.endsWith "(.*)" then
      let pre := take old (old.length-4)
      if path.startsWith pre then return b.replace "$1" (drop path pre.length)
    if path.startsWith old then return b ++ drop path old.length
  else if a.endsWith "$" then
    let old := take a (a.length-1)
    if path.endsWith old then return take path (path.length-old.length) ++ b
  else if !a.isEmpty then
    if parts[2]?.getD "" == "g" then return path.replace a b
    let xs := path.splitOn a
    if xs.length > 1 then return xs.headD "" ++ b ++ String.intercalate a xs.tail
  return path

def cleanPath (s : String) (git : Bool) :=
  let p := (s.splitOn "\t").headD ""
  let p := if p.startsWith "\"" && p.endsWith "\"" then take (drop p 1) (p.length-2) else p
  if git && ["a/","b/","i/","w/","c/","o/","1/","2/"].any (p.startsWith ·) then drop p 2 else p

structure FileInfo where
  git : Bool := true
  src : String := ""
  dst : String := ""
  kind : String := "modified"
  info : String := ""
  haveOld : Bool := false
  haveNew : Bool := false
  binary : Bool := false
  deriving Inhabited

def startFile (s : String) : FileInfo :=
  let names := (drop s 11).splitOn " b/"
  let a := cleanPath (names.headD "") true
  let p := if names[1]? == some a then a else if s.startsWith "diff --cc " then drop s 10 else ""
  {git := s.startsWith "diff --" || !s.startsWith "diff -", src := p, dst := p}

def note (f : FileInfo) (s : String) : FileInfo :=
  if s.startsWith "--- " then {f with src := cleanPath (drop s 4) f.git, haveOld := true}
  else if s.startsWith "+++ " then {f with dst := cleanPath (drop s 4) f.git, haveNew := true}
  else if s.startsWith "new file mode " then {f with kind := "added"}
  else if s.startsWith "deleted file mode " then {f with kind := "removed"}
  else if s.startsWith "new mode " then {f with info := if s.endsWith "755" then "mode +x" else "mode -x"}
  else if s.startsWith "rename from " then {f with src := cleanPath (drop s 12) false, kind := "renamed"}
  else if s.startsWith "rename to " then {f with dst := cleanPath (drop s 10) false, kind := "renamed", haveNew := true}
  else if s.startsWith "copy from " then {f with src := cleanPath (drop s 10) false, kind := "copied"}
  else if s.startsWith "copy to " then {f with dst := cleanPath (drop s 8) false, kind := "copied", haveNew := true}
  else if s.startsWith "Binary files " then {f with info := "binary file", binary := true}
  else f

def pathOf (f : FileInfo) := if f.dst == "/dev/null" then f.src else f.dst

def fileHeading (c : Cfg) (f : FileInfo) : String :=
  let ws := words (styleSpec c "file-style")
  let showPath := fun s => fileLink c s 1 (transform c s)
  let arrow := " " ++ c.get "right-arrow" "⟶  " ++ " "
  let kind := if !f.git then "" else if f.src == "/dev/null" then "added" else if f.dst == "/dev/null" then "removed" else f.kind
  let lbl := if kind == "" then "" else label c kind
  let name := if kind == "added" then showPath f.dst
    else if kind == "removed" then showPath f.src
    else if f.src == f.dst && f.git then showPath f.dst
    else showPath f.src ++ arrow ++ showPath f.dst
  let s := (if lbl == "" then "" else lbl ++ " ") ++ name ++ (if f.info.isEmpty then "" else " (" ++ f.info ++ ")")
  let d := border c "file"
  if ws.contains "omit" || c.flag "color-only" || (ws.contains "raw" && d.none) then ""
  else "\n" ++ decorate c d ((paint c "file-style").wrap (s ++ if d.box then " " else ""))

def rangeOf (s : String) : Option (Nat × Nat) := do
  let xs := (drop s 1).splitOn ","
  let start ← (xs.headD "").toNat?
  return (start, (xs[1]?.getD "1").toNat?.getD 1)

structure Hunk where
  loc : Pos
  rest : String
  raw : String
  combined : Bool
  deriving Inhabited

def parseHunk (path raw : String) : Option Hunk := do
  let s := strip raw
  let combined := s.startsWith "@@@ "
  let marker := if combined then "@@@" else "@@"
  let xs := (drop s marker.length).splitOn marker
  guard (xs.length >= 2)
  let coords := words (xs.headD "")
  let a ← coords.head?
  let b ← coords.getLast?
  guard (a.startsWith "-" && b.startsWith "+")
  let (m,mc) ← rangeOf a
  let (p,pc) ← rangeOf b
  let loc : Pos := {m,p,path,digits := (toString (max (m+mc) (p+pc))).length}
  return ⟨loc,String.intercalate marker xs.tail,raw,combined⟩

def hunkHeading (c : Cfg) (h : Hunk) : String := Id.run do
  let d := border c "hunk-header"
  let spec := splitStyle (styleSpec c "hunk-header-style")
  let p := paint c "hunk-header-style"
  if spec.contains "omit" then return "\n"
  if spec.contains "raw" then
    if d.none then return h.raw ++ "\n"
    return "\n" ++ decorate c d (h.raw ++ " ")
  if c.flag "color-only" then return p.wrap (strip h.raw) ++ "\n"
  let path := h.loc.path
  let labelStyle := paint c "hunk-header-file-style"
  let labelText := hunkLabel c
  let mark := if labelText == "" then "" else labelStyle.wrap labelText ++ " "
  let mut parts := []
  if spec.contains "file" then parts := [labelStyle.wrap (transform c path)]
  if spec.contains "line-number" then parts := parts ++ [(paint c "hunk-header-line-number-style").wrap (toString h.loc.p)]
  let location := if parts == [] then "" else fileLink c path h.loc.p (String.intercalate ":" parts) ++ ":"
  let extra := if h.rest == "" then " " else if spec.contains "syntax" then highlighted c path (h.rest ++ " ") p else p.wrap (h.rest ++ " ")
  if parts == [] && h.rest == "" && mark == "" then return "\n"
  return "\n" ++ decorate c d (mark ++ location ++ extra)
end Delta.Header
