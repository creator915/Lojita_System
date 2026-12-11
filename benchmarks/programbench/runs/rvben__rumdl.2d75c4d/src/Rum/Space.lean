import Rum.Types
namespace Rum.Space
open Rum.Types

def rows (src : String) : List String :=
  let xs := src.splitOn "\n"
  if src.isEmpty || src.endsWith "\n" then xs.dropLast else xs

def scan (src : String) : Array Line := Id.run do
  let raw := rows src
  let front := strip (raw.headD "")
  let mut fm := (front == "---" || front == "+++") && raw.tail.any (fun s => strip s == front || strip s == "...")
  let mut marker := ""
  let mut comment := false
  let mut pos := 0
  let mut ls := #[]
  for text in raw do
    let s := strip text
    let mut kind := ""
    if fm then
      kind := "front"
      if pos > 0 && (s == front || s == "...") then fm := false
    else if !marker.isEmpty then
      if s.startsWith marker && (cut s marker.length).toList.all (fun c => marker.startsWith (String.singleton c)) then
        kind := "close"
        marker := ""
      else kind := "code"
    else if comment || s.startsWith "<!--" then
      kind := "comment"
      comment := !(s.contains "-->")
    else if s.startsWith "```" || s.startsWith "~~~" then
      let ch := s.toList.headD ' '
      marker := String.ofList (s.toList.takeWhile (· == ch))
      kind := "open"
    ls := ls.push ({no := ls.size+1, text, offset := pos, kind} : Line)
    pos := pos + text.utf8ByteSize + 1
  return ls

def num (d : Doc) (key : String) (fallback : Nat) : Nat :=
  (get d.opts key).toNat?.getD fallback

def tabs (l : Line) (n : Nat) : List Issue := Id.run do
  let mut acc := []
  let mut col := 0
  let mut count := 0
  for ch in l.text.toList ++ [' '] do
    if ch == '\t' then count := count+1
    else if count != 0 then
      let i := col-count
      let desc := if count > 1 then s!"{count} " else ""
      let suffixText := if count > 1 then "tabs" else "tab"
      let detail := if i == 0 then s!"leading {suffixText}, use {count*n} spaces instead"
        else s!"{suffixText} for alignment, use spaces instead"
      acc := warn 10 l (i+1) ("Found " ++ desc ++ detail) (edit l i count (repeatStr " " (n*count))) :: acc
      count := 0
    col := col+1
  return acc.reverse

def markerSpace (s : String) : Bool :=
  let s := strip s
  ["-","+", "*", ">","- [ ]","- [x]","* [ ]","* [x]","+ [ ]","+ [x]"].contains s || (s.endsWith "." || s.endsWith ")") && (firstN s (s.length-1)).toNat?.isSome

def consecutive (l : Line) (sent : Bool) : List Issue := Id.run do
  let mut acc := []
  let mut i := 0
  let mut n := 0
  let mut code := false
  for ch in l.text.toList do
    if ch == ' ' && !code then n := n+1
    else
      if n > 1 && i > n then
        let pre := firstN l.text (i-n)
        if !(markerSpace pre) && !(sent && n == 2 && [".","?","!"].any (fun x => pre.endsWith x)) then
          acc := warn 64 l (pre.utf8ByteSize+1) s!"Multiple consecutive spaces ({n}) found" (edit l (i-n) n " ") :: acc
      n := 0
      if ch == '`' then code := !code
    i := i+1
  return acc.reverse

def wrap (s : String) (width : Nat) : String := Id.run do
  let mut res := ""
  let mut line := ""
  for word in (s.splitOn " ").filter (!·.isEmpty) do
    if line.isEmpty then line := word
    else if line.length + 1 + word.length > width then
      res := res ++ line ++ "\n"
      line := word
    else line := line ++ " " ++ word
  return res ++ line

def lengthIssue (d : Doc) (l : Line) (table code : Bool) : List Issue := Id.run do
  let opts := d.opts
  let width := num d "MD013.line-length" (num d "line-length" 80)
  let s := l.text
  let heading := s.startsWith "#"
  if width == 0 || s.length <= width || l.kind == "front" || (table && get opts "MD013.tables" != "true") ||
     (code && get opts "MD013.code-blocks" == "false") || (heading && get opts "MD013.headings" == "false") then return []
  if get opts "MD013.strict" != "true" then
    let count := ((s.splitOn " ").filter (fun w => !(w.contains "://") && !(w.startsWith "(" && w.endsWith ")"))).map (·.length)
    if count.sum + count.length <= width + 1 && (s.splitOn " ").any (fun w => w.contains "://" && w.length >= width/2) then return []
  if get opts "MD013.reflow" == "true" && !code && !heading && !table then
    let endPos := min (l.stop+1) d.src.utf8ByteSize
    return [warn 13 l 1 s!"Line length exceeds {width} characters" (some ⟨l.offset,endPos,wrap s width ++ "\n"⟩)]
  return [warn 13 l (width+1) s!"Line length {s.length} exceeds {width} characters"]

def check (d : Doc) : List Issue := Id.run do
  let mut out : Array Issue := #[]
  let mut blanks := 0
  let mut start := true
  let mut indented := false
  let maxBlank := num d "MD012.maximum" 1
  let lastContent := d.lines.foldl (fun n l => if l.blank then n else l.no) 0
  let last := d.lines.size
  let hard := max 2 (num d "MD009.br-spaces" 2)
  for l in d.lines do
    let s := l.text
    let table := s.contains "|" && ((strip s).startsWith "|" || (d.line (l.no+1)).text.contains "|" || (d.line (l.no-1)).text.contains "|")
    let prev := d.line (l.no-1)
    let fenced := ["code","open","close"].contains l.kind
    indented := !fenced && (s.startsWith "    " || s.startsWith "\t") && (indented || prev.blank)
    if !fenced && s.contains '\t' then out := out ++ (tabs l (num d "MD010.spaces-per-tab" 4)).toArray
    if !fenced && !indented then
      let trail := (s.toList.reverse.takeWhile (· == ' ')).length
      let base := s.length-trail
      if trail > 0 && (l.blank || hard < 2 || l.stop == d.src.utf8ByteSize || trail != hard || get d.opts "MD009.strict" == "true") then
        let msg := if l.blank then "Empty line has trailing spaces" else
          if trail == 1 then "Trailing space found" else s!"{trail} trailing spaces found"
        out := out.push (warn 9 l (base+1) msg (edit l base trail ""))
      if s.contains "  " && !table && l.kind != "front" then
        out := out ++ (consecutive l (get d.opts "MD064.allow-sentence-double-space" == "true")).toArray
    out := out ++ (lengthIssue d l table (indented || fenced)).toArray
    if l.blank && !fenced then
      blanks := blanks+1
      if l.no == last && (blanks > maxBlank || d.src.endsWith "\n\n") then
        out := out.push (warn 12 l 1 "Multiple consecutive blank lines at end of file"
          (some ⟨(d.line (lastContent+1)).offset,d.src.utf8ByteSize,""⟩))
      else if blanks > maxBlank && l.no < lastContent then
        let loc := if start then "at start of file" else "between content"
        out := out.push (warn 12 l 1 ("Multiple consecutive blank lines " ++ loc) (some ⟨l.offset,l.stop+1,""⟩))
    else
      blanks := 0
      start := false
  if !d.src.isEmpty && !d.src.endsWith "\n" then
    let l := d.line last
    out := out.push (warn 47 l (l.text.utf8ByteSize+1) "File should end with a single newline character"
      (some ⟨l.stop,l.stop,"\n"⟩))
  return out.toList
end Rum.Space
