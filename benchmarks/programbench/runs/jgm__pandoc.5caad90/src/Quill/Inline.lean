import Quill.Types
namespace Quill.Inline
open Quill.Types

private abbrev Cs := List Char
private abbrev Hit := Option (J × Cs)
private abbrev ReadBody := Cs → List J
private def first (xs : Cs) := xs.headD ' '
private def has (s : String) (c : Char) := s.toList.contains c
private def pack := String.ofList
private def ws (xs : Cs) := xs.dropWhile Char.isWhitespace
private def word (c : Char) := c.isAlphanum || (c.toNat ≥ 192 && (c.toNat < 8192 || c.toNat ≥ 12288))
private def key (s : String) := (String.intercalate " " (words s)).toLower

private def cut (p : Char → Bool) (xs : Cs) : Cs × Cs :=
  (xs.takeWhile p, xs.dropWhile p)

private def named : KV :=
  [("amp","&"),("quot","\""),("apos","'"),("gt",">"),("lt","<"),("nbsp","\u00a0"),
   ("copy","©"),("reg","®"),("trade","™"),("cent","¢"),("pound","£"),("euro","€"),
   ("yen","¥"),("times","×"),("divide","÷"),("plusmn","±"),("minus","−"),
   ("ndash","–"),("mdash","—"),("hellip","…"),("middot","·"),("bull","•"),
   ("ldquo","“"),("rdquo","”"),("lsquo","‘"),("rsquo","’"),("laquo","«"),("raquo","»"),
   ("thinsp"," "),("ensp"," "),("emsp"," "),("shy","­"),("deg","°"),("sect","\u00a7"),
   ("para","¶"),("larr","←"),("rarr","→"),("harr","↔"),("uarr","↑"),("darr","↓"),
   ("le","≤"),("ge","≥"),("ne","≠"),("infin","∞"),("hearts","♥"),("check","✓"),
   ("alpha","α"),("beta","β"),("gamma","γ"),("pi","π"),("Delta","Δ"),("lambda","λ"),
   ("frac12","½"),("frac14","¼"),("frac34","¾"),("sup2","²"),("sup3","³"),
   ("auml","ä"),("ouml","ö"),("uuml","ü"),("szlig","ß"),("eacute","é"),("agrave","à"),
   ("aacute","á"),("ntilde","ñ"),("ccedil","ç"),("aring","å"),("egrave","è"),
   ("AMP","&"),("LT","<"),("GT",">"),("QUOT","\"")]

private def entity (xs : Cs) : Option (String × Cs) := do
  let (a, ';' :: rest) := cut (fun c => c.isAlphanum || c == '#') xs | none
  if first a != '#' then return (← named.lookup (pack a), rest)
  let hex := (first a.tail).toLower == 'x'
  let digits := if hex then a.drop 2 else a.tail
  guard (!digits.isEmpty)
  let mut n := 0
  for c in digits do
    if c.isDigit then n := n * (if hex then 16 else 10) + (c.toNat - 48)
    else if hex && has "abcdef" c.toLower then n := n * 16 + (c.toLower.toNat - 87)
    else failure
    guard (n ≤ 0x10ffff)
  return (String.singleton (if n == 0 || (n ≥ 0xd800 && n ≤ 0xdfff) then '�' else Char.ofNat n), rest)

private def decode (xs : Cs) : String := Id.run do
  let mut r := xs
  let mut s := ""
  for _ in xs do
    match r with
    | [] => break
    | '\\' :: c :: t =>
      if c.isAlphanum then s := s.push '\\'
      s := s.push c
      r := t
    | '&' :: t =>
      if let some (a,b) := entity t then
        s := s ++ a
        r := b
      else
        s := s.push '&'
        r := t
    | c :: t =>
      s := s.push c
      r := t
  return s

-- Delimiter scanning returns a slice and the unconsumed tail, never a byte offset.
private def through (xs close : Cs) (bal : Option Char := none)
    (esc := true) (quotes := false) (ticks := false) : Option (Cs × Cs) := Id.run do
  let mut r := xs
  let mut depth := 0
  let mut n := 0
  let mut q := none
  let mut run := 0
  for _ in xs do
    let c :: t := r | break
    if ticks && c == '`' && q.isNone then
      let k := (r.takeWhile (· == '`')).length
      if run == 0 then run := k
      else if k == run then run := 0
      r := r.drop k
      n := n+k
      continue
    if run == 0 then
      if esc && c == '\\' && !t.isEmpty && !close.isPrefixOf r then
        r := t.tail
        n := n+2
        continue
      if q.isSome then
        if q == some c then q := none
      else if close.isPrefixOf r then
        if depth == 0 then return some (xs.take n, r.drop close.length)
        depth := depth-1
      else if bal == some c then depth := depth+1
      else if quotes && (c == '"' || c == '\'') then q := some c
    r := t
    n := n+1
  return none

private def attributes (xs : Cs) (stop : Char) : Option (J × Cs) := do
  let mut r := ws xs
  let mut ident := ""
  let mut classes := []
  let mut pairs := []
  for _ in xs do
    let c :: t := r | failure
    if c == stop then return (attr ident classes.reverse pairs.reverse, t)
    if c == '#' || c == '.' then
      let (a,b) := cut (fun x => word x || has "-_:." x) t
      guard (!a.isEmpty)
      if c == '#' then ident := pack a else classes := pack a :: classes
      r := ws b
    else if c == '-' && ((first t).isWhitespace || first t == stop) then
      classes := "unnumbered" :: classes
      r := ws t
    else
      let (k,v) := cut (fun x => word x || has "-_:." x) r
      guard (!k.isEmpty)
      let '=' :: tail := ws v | failure
      let a := ws tail
      let (val,rest) ← if first a == '"' || first a == '\'' then
          through a.tail [first a]
        else some (cut (fun x => !x.isWhitespace && x != stop) a)
      let name := pack k
      let data := decode val
      if stop == '>' && name == "id" then ident := data
      else if stop == '>' && name == "class" then classes := (words data).reverse ++ classes
      else pairs := (name,data) :: pairs
      r := ws rest
  failure

private def braces (xs : Cs) : Hit := do
  let '{' :: tail := xs | none
  attributes tail '}'

def parseAttr (s : String) : J :=
  ((braces (trim s).toList).map Prod.fst).getD noAttr

private def spanOf (a : J) (js : List J) :=
  if a.ident == "" && a.kvs.isEmpty && a.classes == ["smallcaps"] then node "SmallCaps" js
  else if a.ident == "" && a.kvs.isEmpty && a.classes == ["underline"] then node "Underline" js
  else node "Span" [a, .arr js]

private def square (xs : Cs) := through xs [']'] (some '[') true false true

private def citKey (xs : Cs) : Option (String × Cs) := do
  if first xs == '{' then
    let (s,r) ← through xs.tail ['}']
    guard (!s.isEmpty)
    return (pack s,r)
  let good := fun c => word c || c == '_'
  guard (good (first xs))
  let mut r := xs
  let mut k := ""
  for c in xs do
    if !good c && !(has ":.#$%&-+?<>~/" c && good (first r.tail)) then break
    k := k.push c
    r := r.tail
  return (k,r)

private def citation (name mode : String) (pre post : List J) : J :=
  .obj [("citationId",.str name),("citationPrefix",.arr pre),("citationSuffix",.arr (match post.reverse with
          | n::sp::p::rest => if n.t == "Str" && sp.t == "Space" && ["p.","pp.","chap.","sec."].contains p.c.s then
              (str (p.c.s ++ "\u00a0" ++ n.c.s)::rest).reverse else post
          | _ => post)),
        ("citationMode",tag mode),("citationNoteNum",.num 1),("citationHash",.num 0)]

private def findCitation (go : ReadBody) (xs : Cs) : Option J := do
  let mut prev := ' '
  let mut r := xs
  let mut rev := []
  for c in xs do
    let suppress := c == '-' && first r.tail == '@'
    if (c == '@' || suppress) && !word prev && prev != '\\' then
      if let some (name,b) := citKey (if suppress then r.drop 2 else r.tail) then
        let m := if suppress then "SuppressAuthor" else "NormalCitation"
        let post := if (first b).isWhitespace && !(ws b).isEmpty then tag "Space" :: go b else go b
        return citation name m (go rev.reverse) post
    rev := c :: rev
    prev := c
    r := r.tail
  failure

private def citeNode (cs : List J) (s : String) :=
  node "Cite" [.arr cs,.arr ((words s).map str |>.intersperse (tag "Space"))]

private def groupCite (go : ReadBody) (xs r : Cs) : Hit := do
  guard (xs.contains '@')
  let s := pack xs
  let cs ← (s.splitOn ";").mapM (fun a => findCitation go a.toList)
  return (citeNode cs ("[" ++ s ++ "]"),r)

private def author (go : ReadBody) (neg : Bool) (xs : Cs) : Hit := do
  let (name,r) ← citKey xs
  let label := (if neg then "-@" else "@") ++ name
  let mode := if neg then "SuppressAuthor" else "AuthorInText"
  if let '[' :: tail := ws r then
    if let some (b,rest) := square tail then
      let (one,others) := splitOnce ";" (pack b)
      if let some extra := (others.splitOn ";" |>.filter (· != "")).mapM (fun s => findCitation go s.toList) then
        let more := if one.contains '@' then findCitation go one.toList else none
        let cs := citation name mode [] (if more.isSome then [] else go one.toList) :: (more.toList ++ extra)
        return (citeNode cs (label ++ " [" ++ pack b ++ "]"),rest)
  return (citeNode [citation name mode [] []] label,r)

private def url (s : String) :=
  (((((s.replace " " "%20").replace "\n" "%20").replace "\t" "%09").replace "\"" "%22").replace "<" "%3C").replace ">" "%3E"

private def title (xs : Cs) : Option (String × Cs) := do
  let c :: t := xs | none
  guard (has "\"'(" c)
  let (s,r) ← through t [if c == '(' then ')' else c]
  let ')' :: rest := ws r | none
  return (decode s,rest)

private abbrev Dest := String × String × J
private def destination (xs : Cs) : Option (Dest × Cs) := do
  let '(' :: t := xs | none
  let input := ws t
  if first input == '<' then
    let (u,r) ← through input.tail ['>']
    if first (ws r) == ')' then return ((url (decode u),"",noAttr),(ws r).tail)
    let (ti,rest) ← title (ws r)
    return ((url (decode u),ti,noAttr),rest)
  let mut depth := 0
  let mut r := input
  let mut n := 0
  for _ in input do
    let c :: tail := r | failure
    if c == '\\' then
      n := n+2
      r := tail.tail
      continue
    if c == '(' then depth := depth+1
    if c == ')' then
      if depth == 0 then return ((url (rtrim (decode (input.take n))),"",noAttr),tail)
      depth := depth-1
    if c.isWhitespace && depth == 0 then
      if let some (ti,rest) := title (ws r) then
        return ((url (decode (input.take n)),ti,noAttr),rest)
    n := n+1
    r := tail
  failure

private def refLink (o : Opt) (refs : Refs) (label r : Cs) : Option (Dest × Cs) := do
  let find := fun (s : String) =>
    let norm := key s
    refs.links.lookup norm <|> (refs.links.find? (fun p => key p.1 == norm)).map Prod.snd
  let rest := if o.ext "spaced_reference_links" then ws r else r
  if let '[' :: tail := rest then
    if let some (id',b) := square tail then
      if let some d := find (pack (if id'.isEmpty then label else id')) then return (d,b)
  return (← find (pack label),r)

private def link (image : Bool) (a : J) (body : List J) (dest ti : String) :=
  node (if image then "Image" else "Link") [a,.arr body,.arr [.str dest,.str ti]]

private def wiki (o : Opt) (go : ReadBody) (image : Bool) (xs : Cs) : Hit := do
  let '[' :: tail := xs | failure
  let after := o.ext "wikilinks_title_after_pipe"
  guard (after || o.ext "wikilinks_title_before_pipe")
  let (body,rest) ← through tail [']',']']
  let (a,b) := splitOnce "|" (pack body)
  let dest := trim (if after || b == "" then a else b)
  let name := trim (if after && b != "" then b else a)
  guard (!dest.isEmpty)
  return (link image (attr "" ["wikilink"]) (go name.toList) (url dest) "",rest)

private def bracket (o : Opt) (refs : Refs) (go : ReadBody) (image : Bool) (xs : Cs) : Hit := do
  if let some hit := wiki o go image xs then return hit
  let (label,r) ← square xs
  if !image && first label == '^' && o.ext "footnotes" then
    let k := pack label.tail
    if let some bs := refs.notes.lookup (key k) <|> refs.notes.lookup k <|>
        (refs.notes.find? (fun p => key p.1 == key k)).map Prod.snd then
      return (node "Note" bs,r)
  if !image && o.ext "bracketed_spans" then
    if let some (a,b) := braces r then return (spanOf a (go label),b)
  if let some ((dest,ti,base),tail) := destination r <|> refLink o refs label r then
    let (a,b) := if o.ext "link_attributes" then (braces tail).getD (base,tail) else (base,tail)
    return (link image a (go label) dest ti,b)
  guard (!image && o.ext "citations")
  groupCite go label r

private def raw (fmt s : String) := node "RawInline" [.str fmt,.str s]

private def codeBody (xs : Cs) : Option (Cs × Cs) := do
  let size := (xs.takeWhile (· == '`')).length
  let input := xs.drop size
  let mut r := input
  let mut n := 0
  for _ in input do
    let c :: t := r | failure
    if c == '`' then
      let k := (r.takeWhile (· == '`')).length
      if k == size then return (input.take n,r.drop k)
      r := r.drop k
      n := n+k
    else
      r := t
      n := n+1
  failure

private def code (o : Opt) (xs : Cs) : Hit := do
  let (s,r) ← codeBody xs
  let txt := (pack s).replace "\n" " "
  let txt := if txt.startsWith " " && txt.endsWith " " && trim txt != "" then
    take (txt.length-2) (drop 1 txt) else txt
  if o.ext "raw_attribute" then
    if let '{' :: '=' :: tail := r then
      if let (fmt,'}' :: b) := cut (fun c => word c || has "_+-" c) tail then
        if !fmt.isEmpty then return (raw (pack fmt) txt,b)
  let (a,b) := if o.ext "inline_code_attributes" then (braces r).getD (noAttr,r) else (noAttr,r)
  return (node "Code" [a,.str txt],b)

private def mathBody (disp : Bool) (s : Cs) :=
  node "Math" [tag (if disp then "DisplayMath" else "InlineMath"),.str (pack s)]

private def dollar (o : Opt) (xs : Cs) : Hit := do
  guard (o.ext "tex_math_dollars")
  let disp := first xs == '$'
  let input := if disp then xs.tail else xs
  guard (disp || !(first input).isWhitespace)
  let (s,r) ← through input (if disp then ['$','$'] else ['$'])
  guard (!s.isEmpty && (disp || (!(s.getLastD ' ').isWhitespace && !(first r).isDigit)))
  let body := if o.reader == "gfm" && first s == '`' && s.getLastD ' ' == '`' then
      s.tail.dropLast else s
  return (mathBody disp body,r)

private def backMath (o : Opt) (xs : Cs) : Hit := do
  let two := first xs == '\\' && o.ext "tex_math_double_backslash"
  guard (two || o.ext "tex_math_single_backslash")
  let c :: t := (if two then xs.tail else xs) | failure
  guard (c == '(' || c == '[')
  let close := ['\\', if c == '(' then ')' else ']']
  let (s,b) ← through t (if two then '\\' :: close else close)
  return (mathBody (c == '[') s,b)

private def tex (o : Opt) (xs : Cs) : Hit := do
  guard (o.ext "raw_tex")
  let (cmd,r) := cut Char.isAlpha xs
  guard (!cmd.isEmpty)
  let star := first r == '*'
  let mut data := "\\" ++ pack cmd ++ (if star then "*" else "")
  let mut rest := if star then r.tail else r
  for _ in r do
    let c :: t := rest | break
    if c != '[' && c != '{' then break
    let close := if c == '[' then ']' else '}'
    let some (v,b) := through t [close] (some c) | break
    data := (data.push c ++ pack v).push close
    rest := b
  return (raw "tex" data,rest)

private def escape (o : Opt) (xs : Cs) : Hit := do
  let c :: t := xs | none
  if c == '\n' && (o.ext "escaped_line_breaks" || o.reader == "gfm" || o.reader == "commonmark") then
    return (tag "LineBreak",ws t)
  if c == ' ' && o.ext "all_symbols_escapable" then return (str "\u00a0",t)
  if has "\\`*_{}[]()#+-.!>" c ||
      (!word c && !c.isWhitespace && (o.ext "all_symbols_escapable" || o.reader == "gfm" || o.reader == "commonmark")) then
    return (str (String.singleton c),t)
  tex o xs

private def isMail (s : String) : Bool :=
  match s.splitOn "@" with
  | [a,b] => a != "" && b.contains '.' && !b.startsWith "." && !b.endsWith "." &&
    a.toList.all (fun c => word c || has ".!#$%&'*+/=?^_`{|}~-" c) &&
    b.toList.all (fun c => word c || has ".-" c)
  | _ => false

private def auto (o : Opt) (xs : Cs) (bare : Bool) : Option J := do
  guard (!xs.isEmpty && !xs.any Char.isWhitespace)
  let s := decode xs
  let (scheme,part) := splitOnce ":" s
  let www := bare && s.startsWith "www." && (drop 4 s).contains '.'
  let uri := !part.isEmpty && (first scheme.toList).isAlpha &&
    scheme.toList.all (fun c => c.isAlphanum || has ".+-" c) &&
    (!bare || ["http","https","ftp","mailto","file"].contains scheme.toLower)
  guard (uri || www || isMail s)
  let dest := if uri then s else (if www then "http://" else "mailto:") ++ s
  let a := if ["gfm","commonmark","commonmark_x"].contains o.reader then noAttr else attr "" [if dest.startsWith "mailto:" then "email" else "uri"]
  return link false a [str s] (url dest) ""

private def bareLink (o : Opt) (xs : Cs) : Hit := do
  let (a,r) := cut (fun c => !c.isWhitespace && !has "<>\"" c) xs
  let mut rev := a.reverse
  let mut tail := r
  for c in a.reverse do
    if !(has ".,;:!?'" c || (c == ')' && a.count ')' > a.count '(') ||
        (c == ']' && a.count ']' > a.count '[')) then break
    rev := rev.tail
    tail := c :: tail
  return (← auto o rev.reverse true,tail)

private def angle (o : Opt) (go : ReadBody) (xs : Cs) : Hit := do
  if ['!','-','-'].isPrefixOf xs then
    guard (o.ext "raw_html")
    let (body,rest) ← through (xs.drop 3) ['-','-','>'] none false
    return (raw "html" ("<!--" ++ pack body ++ "-->"),rest)
  if let (a,'>' :: b) := cut (fun c => !c.isWhitespace && c != '>' && c != '<') xs then
    if let some j := auto o a false then return (j,b)
  let (name,r) := cut (fun c => c.isAlphanum || has "-:" c) xs
  let nm := (pack name).toLower
  if o.ext "native_spans" && nm == "span" then
    if let some (a,t) := attributes r '>' then
      if let some (s,b) := through t "</span>".toList then return (spanOf a (go s),b)
  guard (o.ext "raw_html" && ((first xs).isAlpha || has "/!?" (first xs)))
  guard (name.isEmpty || (first r).isWhitespace || has "/>" (first r))
  let (s,b) ← through xs ['>'] none false true
  return (raw "html" ("<" ++ pack s ++ ">"),b)

-- A backslash protects one character even in the lookahead for a closing marker.
-- Count nested delimiter runs so e.g. *a **b** c* has only one outer match.
private def emph (o : Opt) (go : ReadBody) (prev c : Char) (xs : Cs) : Hit := do
  let (marks,input) := cut (· == c) xs
  let count := marks.length
  let intra := c == '_' && o.ext "intraword_underscores"
  guard (count ≤ 3 && !(first input).isWhitespace && !(intra && word prev))
  let mut left := count
  let mut outer := count
  let mut p := c
  let mut r := input
  let mut n := 0
  for _ in input do
    let a :: b := r | failure
    if a == '\\' && !b.isEmpty then
      p := first b
      r := b.tail
      n := n+2
    else if a == '`' then
      if let some (s,t) := codeBody r then
        n := n + s.length + 2 * (r.takeWhile (· == a)).length
        p := a
        r := t
      else
        p := a
        r := b
        n := n+1
    else if a == c then
      let (m,t) := cut (· == c) r
      let k := m.length
      if !p.isWhitespace && !(intra && word (first t)) then
        if k ≥ left then
          let width := min outer 2
          let inner := (xs.drop width).take (count-width + n + (left-width))
          return (node (if width == 2 then "Strong" else "Emph") (go inner),r.drop left)
        left := left-k
        outer := min outer left
      else if !(first t).isWhitespace && !(intra && word p) then
        left := left+k
      r := t
      p := a
      n := n+k
    else
      r := b
      p := a
      n := n+1
  failure

private def scriptText (xs : Cs) : Bool := Id.run do
  let mut esc := false
  for c in xs do
    if c.isWhitespace && !esc then return false
    esc := !esc && c == '\\'
  return true

private def script (o : Opt) (go : ReadBody) (c : Char) (xs : Cs) : Hit := do
  if c == '^' && first xs == '[' && o.ext "inline_notes" then
    let (s,b) ← square xs.tail
    return (node "Note" [node "Para" (go s)],b)
  let dbl := c == '~' && first xs == '~'
  let strike := dbl || (c == '~' && !o.ext "subscript" && o.reader == "gfm")
  guard (o.ext (if strike then "strikeout" else if c == '^' then "superscript" else "subscript"))
  let r := if dbl then xs.tail else xs
  guard (!(first r).isWhitespace)
  let (s,b) ← through r (if dbl then [c,c] else [c])
  guard (!s.isEmpty && !(s.getLastD ' ').isWhitespace && (strike || scriptText s))
  return (node (if strike then "Strikeout" else if c == '^' then "Superscript" else "Subscript") (go s),b)

private def quoteText (go : ReadBody) (prev c : Char) (xs : Cs) : Hit := do
  let single := c == '\'' || c == '‘'
  let close := if c == '‘' then '’' else if c == '“' then '”' else c
  let q := if single then "SingleQuote" else "DoubleQuote"
  let canOpen := !(first xs).isWhitespace && (!single || !word prev)
  if canOpen then
    let mut p := c
    let mut r := xs
    let mut escaped := false
    let mut n := 0
    for a in xs do
      if a == close && !p.isWhitespace && !(single && word (first r.tail)) && !escaped then
        return (node "Quoted" [tag q,.arr (go (xs.take n))],r.tail)
      escaped := a == '\\' && !escaped
      p := a
      r := r.tail
      n := n+1
  let s := if single then (if c == '‘' then "‘" else "’")
    else if canOpen && !word prev then "“" else "”"
  return (str s,xs)

private def dashes (o : Opt) (xs : Cs) : Hit := do
  let (run,r) := cut (· == '-') xs
  let n := run.length
  if o.ext "old_dashes" then
    if n == 1 && (first r).isDigit then return (str "–",r)
    guard (n ≥ 2)
    return (str (rep (n/2) '—' ++ rep (n%2) '-'),r)
  guard (n ≥ 2)
  if n % 3 == 0 then return (str (rep (n/3) '—'),r)
  if n % 2 == 0 then return (str (rep (n/2) '–'),r)
  let em := (n-2)/3
  return (str (rep em '—' ++ rep ((n-3*em)/2) '–'),r)

private def emojis : KV :=
  [("smile","😄"),("grin","😁"),("grinning","😀"),("smiley","😃"),("laughing","😆"),
   ("joy","😂"),("rofl","🤣"),("sweat_smile","😅"),("blush","😊"),("wink","😉"),
   ("heart_eyes","😍"),("kissing_heart","😘"),("thinking","🤔"),("thinking_face","🤔"),
   ("slightly_smiling_face","🙂"),("upside_down_face","🙃"),("sunglasses","😎"),
   ("stuck_out_tongue","😛"),("sob","😭"),("cry","😢"),("confused","😕"),
   ("angry","😠"),("scream","😱"),("poop","💩"),("skull","💀"),("ghost","👻"),
   ("heart","❤️"),("red_heart","❤️"),("blue_heart","💙"),("green_heart","💚"),
   ("purple_heart","💜"),("yellow_heart","💛"),("broken_heart","💔"),("two_hearts","💕"),
   ("thumbsup","👍"),("+1","👍"),("-1","👎"),("thumbsdown","👎"),("wave","👋"),
   ("tada","🎉"),("party_popper","🎉"),("pray","🙏"),("clap","👏"),("ok_hand","👌"),
   ("v","✌️"),("muscle","💪"),("point_right","👉"),("point_left","👈"),("eyes","👀"),
   ("rocket","🚀"),("fire","🔥"),("sparkles","✨"),("sunny","☀️"),("star","⭐"),
   ("rainbow","🌈"),("earth_americas","🌎"),("globe_with_meridians","🌐"),("bulb","💡"),
   ("zap","⚡"),("boom","💥"),("warning","⚠️"),("x","❌"),("heavy_check_mark","✔️"),
   ("white_check_mark","✅"),("100","💯"),("question","❓"),("exclamation","❗"),
   ("dog","🐶"),("cat","🐱"),("unicorn","🦄"),("turtle","🐢"),("snake","🐍"),
   ("bug","🐛"),("penguin","🐧"),("whale","🐳"),("bee","🐝"),("panda_face","🐼"),
   ("coffee","☕"),("beer","🍺"),("pizza","🍕"),("apple","🍎"),("cake","🍰"),
   ("birthday","🎂"),("gift","🎁"),("books","📚"),("book","📖"),("memo","📝"),
   ("computer","💻"),("robot","🤖"),("hammer","🔨"),("key","🔑"),("lock","🔒")]

private def emoji (xs : Cs) : Hit := do
  let (a,':' :: t) := cut (fun c => c.isAlphanum || has "_+-" c) xs | failure
  let name := pack a
  let s ← emojis.lookup name
  return (spanOf (attr "" ["emoji"] [("data-emoji",name)]) [str s],t)

private def cjk (c : Char) :=
  (c.toNat ≥ 0x2e80 && c.toNat ≤ 0x9fff) || (c.toNat ≥ 0xac00 && c.toNat ≤ 0xd7af) ||
  (c.toNat ≥ 0xf900 && c.toNat ≤ 0xfaff) || (c.toNat ≥ 0x20000 && c.toNat ≤ 0x2ffff)

private def space (o : Opt) (prev : Char) (xs : Cs) : J × Cs := Id.run do
  let (a,b) := cut Char.isWhitespace xs
  if b.isEmpty then return (str "",b)
  if !a.contains '\n' then return (tag "Space",b)
  if (pack a).contains "  \n" || o.ext "hard_line_breaks" then return (tag "LineBreak",b)
  if o.ext "ignore_line_breaks" ||
      (o.ext "east_asian_line_breaks" && cjk prev && cjk (first b)) then return (str "",b)
  return (tag "SoftBreak",b)

private def special (o : Opt) (refs : Refs) (go : ReadBody) (prev : Char) (xs : Cs) : Hit := do
  let c :: t := xs | failure
  match c with
  | '\\' => backMath o t <|> escape o t
  | '`' => code o xs
  | '$' => dollar o t
  | '&' =>
    let (s,r) ← entity t
    return (str s,r)
  | '<' => angle o go t
  | '!' =>
    let '[' :: tail := t | failure
    bracket o refs go true tail
  | '[' => bracket o refs go false t
  | '*' | '_' => emph o go prev c xs
  | '^' | '~' => script o go c t
  | ':' => if o.ext "emoji" then emoji t else none
  | '@' => if o.ext "citations" && !word prev then author go false t else none
  | '-' =>
    if o.ext "citations" && !word prev && first t == '@' then author go true t.tail
    else if o.ext "smart" then dashes o xs else none
  | '.' =>
    guard (o.ext "smart")
    let '.' :: '.' :: tail := t | failure
    return (str "…",tail)
  | '"' | '\'' =>
    guard (o.ext "smart")
    quoteText go prev c t
  | _ =>
    guard (word c && !word prev && o.ext "autolink_bare_uris")
    bareLink o xs

private def scan (o : Opt) (refs : Refs) (go : ReadBody) (xs : Cs) : List J := Id.run do
  let mut prev := ' '
  let mut rest := ws xs
  let mut out := []
  let mut noteNum := 0
  let mut buf := ""
  for _ in xs do
    let c :: tail := rest | break
    let found := if c.isWhitespace then some (space o prev rest) else special o refs go prev rest
    if let some (j,r) := found then
      if j.t == "Str" then buf := buf ++ j.c.s
      else
        if !buf.isEmpty then
          out := str buf :: out
          buf := ""
        if j.t == "Cite" then
          noteNum := noteNum + 1
          let cites := (j.arg 0).list.map fun cite =>
            J.obj (cite.fields.map fun (k,v) => (k, if k == "citationNoteNum" then J.num noteNum else v))
          out := node "Cite" [.arr cites, j.arg 1] :: out
        else
          if j.t == "Note" then noteNum := noteNum + 1
          out := j :: out
      prev := if c.isWhitespace then ' ' else if j.t == "Str" then j.c.s.toList.getLastD c
              else if j.t == "LineBreak" then ' ' else c
      rest := r
    else if c == '`' || c == '$' then
      let (a,b) := cut (· == c) rest
      buf := buf ++ pack a
      prev := c
      rest := b
    else
      buf := buf.push c
      prev := c
      rest := tail
  if !buf.isEmpty then out := str buf :: out
  return out.reverse

-- Bound only syntactic nesting, not paragraph length. Each scan iteration
-- consumes at least one source character; the output buffer coalesces Strs.
private def parseDepth (o : Opt) (refs : Refs) : Nat → Cs → List J
  | 0, xs => [str (pack xs)]
  | k+1, xs => scan o refs (parseDepth o refs k) xs

def parse : InlineParser := fun o refs s =>
  parseDepth o refs 96 (((s.replace "\r\n" "\n").replace "\r" "\n").toList)

end Quill.Inline
