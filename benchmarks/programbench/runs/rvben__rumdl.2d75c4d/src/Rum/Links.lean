import Rum.Types
namespace Rum.Links
open Rum.Types

abbrev Chars := Array Char

def atC (a : Chars) (i : Nat) := a[i]?.getD '\x00'

def part (a : Chars) (i j : Nat) := String.ofList (a.extract i j).toList

def seek (a : Chars) (i : Nat) (p : Char → Bool) : Nat := Id.run do
  for j in [i:a.size] do
    if p (atC a j) then return j
  return a.size

def runEnd (a : Chars) (i : Nat) (c : Char) := seek a i (· != c)

def closeAt (a : Chars) (i : Nat) (o c : Char) : Nat := Id.run do
  let mut depth := 0
  let mut esc := false
  for j in [i+1:a.size] do
    let t := atC a j
    if esc then esc := false
    else if t == '\\' then esc := true
    else if t == o then depth := depth + 1
    else if t == c then
      if depth == 0 then return j
      depth := depth - 1
  return a.size

def codeEnd (a : Chars) (i : Nat) : Nat := Id.run do
  let k := runEnd a i '`'
  for j in [k:a.size] do
    if atC a j == '`' && atC a (j-1) != '`' && runEnd a j '`' - j == k-i then
      return j + (k-i)
  return k

def blockTags := ("address article aside base basefont blockquote body caption center col colgroup " ++
  "dd details dialog dir div dl dt fieldset figcaption figure footer form frame frameset " ++
  "h1 h2 h3 h4 h5 h6 head header hr html iframe legend li link main menu menuitem nav " ++
  "noframes ol optgroup option p param pre script search section style summary table tbody " ++
  "td textarea tfoot th thead title tr track ul").splitOn " "

def tag (s : String) : String := Id.run do
  let a := s.toList.toArray
  let j := seek a 1 (fun c => !(c.isAlphanum || c == '-'))
  if !(atC a 1).isAlpha || !((atC a j).isWhitespace || ['>', '/'].contains (atC a j)) then
    return ""
  let name := (part a 1 j).toLower
  let inline := ("a abbr acronym area audio b bdi bdo big br button canvas cite code data datalist del dfn em embed font i img input ins kbd label map mark meter noscript object output picture progress q ruby s samp select slot small source span strike strong sub sup svg time tt u var video wbr").splitOn " "
  if !blockTags.contains name && !inline.contains name then return ""
  return name

def headingKey (s : String) : String := Id.run do
  let a := (strip s).toLower.toList.toArray
  let mut out := ""
  let mut pos := 0
  for i in [0:a.size] do
    if i < pos then continue
    let c := atC a i
    if c == '<' then
      let j := seek a (i+1) (· == '>')
      if j < a.size then pos := j+1
    else if c == '(' && i > 0 && atC a (i-1) == ']' then
      let j := closeAt a i '(' ')'
      if j < a.size then pos := j+1
    else if c.isWhitespace then out := out.push '-'
    else if c.isAlphanum || c == '-' || c == '_' || c.toNat > 127 then
      out := out.push c
  return out

def addHeading (keys : List String) (s : String) : List String := Id.run do
  let base := headingKey s
  if !keys.contains base then return base :: keys
  for i in [1:keys.length+2] do
    let k := base ++ "-" ++ toString i
    if !keys.contains k then return k :: keys
  return keys

def refDef (s : String) : Option String := do
  if !s.startsWith "[" then none else
  let a := s.toList.toArray
  let j := closeAt a 0 '[' ']'
  if j <= 1 || atC a (j+1) != ':' || (strip (cut s (j+2))).isEmpty || atC a 1 == '^' then none
  else some (strip (part a 1 j))

structure Index where
  anchors : List String := []
  defs : List (String × Line) := []
  blocks : Array Bool := #[]

def indexDoc (d : Doc) : Index := Id.run do
  let mut keys := []
  let mut defs := []
  let mut blocks := #[]
  let mut html := false
  for l in d.lines do
    let s := strip l.text
    if s.isEmpty || l.skip then html := false
    else if s.startsWith "<" && blockTags.contains (tag s) then html := true
    blocks := blocks.push html
    if l.skip || s.isEmpty then continue
    if s.contains '<' then
      for attr in ["id=\"", "name=\"", "id='", "name='"] do
        for v in ((s.toLower.splitOn attr).drop 1) do
          keys := ((v.splitOn (cut attr (attr.length-1))).headD "") :: keys
    if html then continue
    if let some r := refDef s then
      defs := (r,l) :: defs
    let a := s.toList.toArray
    let k := runEnd a 0 '#'
    if k > 0 && k <= 6 && (atC a k).isWhitespace then
      let body := cut s k
      let plain := String.ofList ((body.toList.reverse.dropWhile (· == '#')).reverse)
      keys := addHeading keys plain
      if s.contains "{#" && s.endsWith "}" then
        let idStr := (s.splitOn "{#").getLast?.getD ""
        keys := (firstN idStr (idStr.length-1)).toLower :: keys
    else if (s.toList.all (· == '=') || s.toList.all (· == '-')) && l.no > 1 then
      let prev := d.line (l.no-1)
      if !prev.skip && !prev.blank then keys := addHeading keys prev.text
  return ⟨keys, defs.reverse, blocks⟩

def normalize (s : String) : String :=
  let parts := (s.splitOn "/").foldl (fun (acc : List String) p =>
    if p.isEmpty || p == "." then acc
    else if p == ".." && !acc.isEmpty && acc.head? != some ".." then acc.drop 1
    else p :: acc) []
  String.intercalate "/" parts.reverse

def pathIssues (d : Doc) (l : Line) (i start : Nat) (img : Bool) (url : String) :
    List Issue := Id.run do
  if d.path == "<stdin>" || url.startsWith "/" || url.contains ':' || url.startsWith "{" then return []
  let path := (((url.splitOn "#").headD "").splitOn "?").headD ""
  if path.isEmpty then return []
  let dir := String.intercalate "/" (d.path.splitOn "/").dropLast
  let key := normalize (dir ++ "/" ++ path.replace "%20" " ")
  if key.isEmpty || key == normalize d.path ||
      d.files.any (fun f => f == key || f.startsWith (key ++ "/")) then return []
  let err := fun col => warn 57 l col ("Relative link '" ++ path ++ "' does not exist") none "error"
  return (if img then [err (i+1)] else []) ++ (if img && i == 0 then [] else [err (start+1)])

def altText (url : String) : String :=
  let path := (url.splitOn "?").headD ""
  let name := (path.splitOn "/").getLast?.getD ""
  let stem := if name.contains '.' then String.intercalate "." (name.splitOn ".").dropLast else name
  let words := ((((stem.replace "-" " ").replace "_" " ").replace "%20" " ").splitOn " ").filter
    (fun w => !w.isEmpty)
  if words.isEmpty then "Image" else String.intercalate " " (words.map String.capitalize) ++ " image"

def destination (s : String) : String :=
  if s.startsWith "<" && s.contains '>' then ((cut s 1).splitOn ">").headD ""
  else
    let noTitle := ((s.splitOn " \"").headD "" |>.splitOn " '").headD ""
    if noTitle.endsWith ")" then (noTitle.splitOn " (").headD "" else noTitle

def styleIssue (d : Doc) (l : Line) (i : Nat) (style : String) : List Issue :=
  if get d.opts ("MD054." ++ style) == "false" then
    [warn 54 l (i+1) ("Link style '" ++ style ++ "' is not allowed")]
  else []

def altMsg := "Image missing alt text (add description for accessibility: ![description](url))"

def inlineIssues (d : Doc) (ix : Index) (l : Line) (i j k : Nat) (img : Bool)
    (label raw : String) : List Issue := Id.run do
  let mut issues := []
  let pre := if img then "![" else "["
  let fmt := fun t u => pre ++ t ++ "](" ++ u ++ ")"
  let fix := fun t u => edit l i (k+1-i) (fmt t u)
  let clean := strip label
  let dest := strip raw
  let url := destination dest
  if label != clean then
    issues := issues ++ [warn 39 l (i+1) "Remove spaces inside link text" (fix clean raw)]
  if !img && url.isEmpty then
    issues := issues ++ [warn 42 l (i+1) ("Empty link found: " ++ fmt label raw) none "error"]
  if img && clean.isEmpty then
    issues := issues ++ [warn 45 l (i+1)
      altMsg
      (fix (altText url) raw) "error"]
  if !img && url.startsWith "#" && url != "#" &&
      !ix.anchors.contains (((cut url 1).replace "%20" "-").toLower) then
    issues := issues ++ [warn 51 l (i+1)
      ("Link anchor '" ++ url ++ "' does not exist in document headings") none "error"]
  issues := issues ++ styleIssue d l i (if label == url then "url-inline" else "inline")
  let start := j + 2 + (raw.length - (lstrip raw).length) + (if dest.startsWith "<" then 1 else 0)
  issues := issues ++ pathIssues d l i start img url
  if !img && ["click here", "here", "more", "link", "click", "this link"].contains clean.toLower then
    issues := issues ++ [warn 59 l (i+2) "Link text should be descriptive"]
  if raw != dest then
    let side := if raw == lstrip raw then "trailing" else if raw == rstrip raw then "leading"
                else "leading and trailing"
    issues := issues ++ [warn 62 l (i+1) ("Link destination has " ++ side ++ " whitespace")
      (fix label dest)]
  return issues

def urlHead (s : String) : Bool :=
  ["https://", "http://", "ftp://", "www."].any (s.toLower.startsWith ·)

def localChar (c : Char) := c.isAlphanum || ['.', '_', '-', '+', '%'].contains c

def emailEnd (a : Chars) (i : Nat) : Nat := Id.run do
  let j := seek a i (!localChar ·)
  if i == j || atC a j != '@' || atC a (j-1) == '.' then return i
  let k := seek a (j+1) (fun c => !(c.isAlphanum || c == '.' || c == '-'))
  let stop := if atC a (k-1) == '.' then k-1 else k
  let domains := (part a (j+1) stop).splitOn "."
  let tld := domains.getLast?.getD ""
  if domains.length < 2 || domains.any (·.isEmpty) || tld.length < 2 ||
      !tld.toList.all Char.isAlpha then return i
  return stop

def urlEnd (a : Chars) (i : Nat) : Nat := Id.run do
  let mut stop := i
  let mut depth := 0
  for j in [i:a.size] do
    let c := atC a j
    if c.isWhitespace || "<>`\"'[]{}|".contains c then break
    if c == '(' then depth := depth + 1
    if c == ')' then
      if depth == 0 then break
      depth := depth - 1
    if !".,;:!?*_~".contains c then stop := j+1
  return stop

def bareIssue (l : Line) (i : Nat) (s : String) (email : Bool) : Issue :=
  let desc := if email then "Email address" else "URL"
  let dest := if s.toLower.startsWith "www." then "https://" ++ s else s
  warn 34 l (i+1) (desc ++ " without angle brackets or link formatting: '" ++ s ++ "'")
    (edit l i s.length ("<" ++ dest ++ ">"))

structure Scan where
  issues : Array Issue := #[]
  used : List String := []

def scanLine (d : Doc) (ix : Index) (allowed : List String) (st : Scan) (l : Line) : Scan := Id.run do
  let a := l.text.toList.toArray
  let html := ix.blocks[l.no-1]?.getD false
  let mut out := st.issues
  let mut used := st.used
  let mut pos := 0
  let mut reverseEnd := 0
  for i in [0:a.size] do
    if i < pos then continue
    let c := atC a i
    if c == '\\' then
      pos := i+2
      continue
    if c == '`' then
      pos := codeEnd a i
      continue
    if c == '<' then
      if part a i (i+4) == "<!--" then
        pos := a.size
        for j in [i+4:a.size] do
          if atC a j == '-' && part a j (j+3) == "-->" then
            pos := j+3
            break
        continue
      let k := seek a (i+1) (fun x => x == '>' || x == '<')
      if atC a k == '>' then
        let raw := part a i (k+1)
        let name := tag raw
        if !name.isEmpty then
          if !allowed.contains name && !allowed.contains "*" then
            out := out.push (warn 33 l (i+1) ("Inline HTML found: " ++ raw))
          pos := k+1
          continue
        if raw.startsWith "</" || raw.startsWith "<!" || raw.startsWith "<?" then
          pos := k+1
          continue
        let body := part a (i+1) k
        if !body.toList.any Char.isWhitespace && (body.contains ':' || body.contains '@' ||
            urlHead body) then
          out := out ++ (styleIssue d l i "autolink").toArray
          pos := k+1
          continue
    if !html && c == '(' && i >= reverseEnd && (i == 0 || atC a (i-1) != ']') then
      let j := closeAt a i '(' ')'
      if j > i+1 && atC a (j+1) == '[' then
        let k := closeAt a (j+1) '[' ']'
        if k < a.size && k > j+2 && atC a (k+1) != '(' then
          let repl := part a (j+1) (k+1) ++ part a i (j+1)
          out := out.push (warn 11 l (i+1) ("Reversed link syntax: use " ++ repl ++ " instead")
            (edit l i (k+1-i) repl) "error")
          reverseEnd := k+1
    let img := c == '!' && atC a (i+1) == '['
    if !html && (c == '[' || img) && i >= reverseEnd then
      let b := if img then i+1 else i
      let j := closeAt a b '[' ']'
      if j == a.size then continue
      let label := part a (b+1) j
      if atC a (j+1) == '(' then
        let k := closeAt a (j+1) '(' ')'
        if k < a.size then
          -- A linked image has its own destination and alt text.
          if !img && label.startsWith "![" then
            let q := closeAt a (b+2) '[' ']'
            if atC a (q+1) == '(' then
              let z := closeAt a (q+1) '(' ')'
              if z < j then
                out := out ++ (inlineIssues d ix l (b+1) q z true
                  (part a (b+3) q) (part a (q+2) z)).toArray
          out := out ++ (inlineIssues d ix l i j k img label (part a (j+2) k)).toArray
          pos := k+1
          continue
      let k := if atC a (j+1) == '[' then closeAt a (j+1) '[' ']' else j
      if k < a.size && !label.startsWith "^" then
        let ref := if k == j then "" else strip (part a (j+2) k)
        let key := (if ref.isEmpty then strip label else ref).toLower
        if ix.defs.any (fun p => p.1.toLower == key) then
          used := key :: used
          let style := if k == j then "shortcut" else if ref.isEmpty then "collapsed" else "full"
          out := out ++ (styleIssue d l i style).toArray
          pos := k+1
          if img && (strip label).isEmpty then
            out := out.push (warn 45 l (i+1)
              altMsg
              none "error")
          continue
        if k != j && !key.isEmpty then
          let idStr := if ref.isEmpty then label else ref
          out := out.push (warn 52 l (i+1) ("Reference '" ++ idStr ++ "' not found"))
          pos := k+1
          continue
    if c.isAlphanum && (i == 0 || !localChar (atC a (i-1))) then
      if "hHfFwW".contains c && urlHead (part a i (i+8)) then
        let k := urlEnd a i
        let s := part a i k
        if !s.endsWith "://" && s.length > 4 then
          out := out.push (bareIssue l i s false)
          pos := k
          continue
      let k := emailEnd a i
      if k > i then
        out := out.push (bareIssue l i (part a i k) true)
        pos := k
  return ⟨out,used⟩

def refIssues (d : Doc) (ix : Index) (st : Scan) : List Issue := Id.run do
  let ignored := (csv (get d.opts "MD053.ignored-definitions" "//")).map String.toLower
  let mut out := #[]
  let mut seen := []
  for (name,l) in ix.defs do
    let key := name.toLower
    if !ignored.contains key then
      if seen.contains key then
        out := out.push (warn 53 l (l.indent+1) ("Duplicate link or image reference definition: [" ++ name ++ "]"))
      else if !st.used.contains key then
        out := out.push (warn 53 l (l.indent+1) ("Unused link/image reference: [" ++ name ++ "]"))
    seen := key :: seen
  return out.toList

def check (d : Doc) : List Issue := Id.run do
  let ix := indexDoc d
  let allowed := (csv (get d.opts "MD033.allowed-elements")).map String.toLower
  let mut st : Scan := {}
  for l in d.lines do
    if l.skip || l.blank || l.indent >= 4 || (refDef (strip l.text)).isSome then continue
    st := scanLine d ix allowed st l
  return st.issues.toList ++ refIssues d ix st

end Rum.Links
