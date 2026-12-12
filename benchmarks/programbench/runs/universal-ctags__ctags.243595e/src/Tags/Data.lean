import Tags.Types
namespace Tags.Data
open Tags.Types


def letters (x : String) (p : Char → Bool) := String.ofList (x.toList.takeWhile p)

def closeAt (a : Array Tag) (i n : Nat) :=
  a.modify i (fun t => { t with endLine := n })

-- Record positions, so setext underlines can close the previous section
-- retroactively without changing the tag order.
def headings (s : Src) (rst : Bool) : List Tag := Id.run do
  let mut out : Array Tag := #[]
  let mut stack : List (Nat × Nat) := []
  let mut marks : List String := []
  let mut fence := ""
  let mut prev := ""
  let mut over := ""
  for raw in s.lines, n in [1:s.lines.size+1] do
    let x := trim raw
    let c := take x 1
    let run := letters x (fun ch => String.singleton ch == c)
    if !rst then
      if fence != "" then
        if x.startsWith fence && run == x then fence := ""
        continue
      if (c == "~" || c == "\x60") && run.length >= 3 then
        fence := run
        prev := ""
        continue
    let mut d := 0
    let mut line := n
    let mut name := ""
    if !rst && c == "#" && run.length <= 6 && (unlead raw).length + 3 >= raw.length then
      let body := drop x run.length
      if body != unlead body then
        d := run.length
        name := trim body
        let hashes := (name.toList.reverse.takeWhile (· == '#')).length
        let base := take name (name.length - hashes)
        if base == "" || base != untrail base then name := trim base
    else if x != "" && run == x &&
        (if rst then "!\"#$%&'()*+,-./:;<=>?@[\\]^_\x60{|}~".contains c && x.length >= 2
         else c == "=" || c == "-") then
      if prev != "" then
        line := n-1
        name := prev
        if rst then
          let key := if over == c then c ++ c else c
          if !marks.contains key then marks := marks ++ [key]
          d := marks.idxOf key + 1
        else d := if c == "=" then 1 else 2
      else
        over := c
        continue
    else if rst && x.startsWith ".. _" && x.endsWith ":" then
      out := out.push (tag (take (drop x 4) (x.length-5)) n "T")
    if d == 0 || name == "" then
      if prev != "" || x == "" then over := ""
      prev := x
      continue
    prev := ""
    over := ""
    for (lvl, i) in stack do
      if lvl < d then break
      out := closeAt out i (line-1)
      stack := stack.drop 1
    let p := (stack.head?.bind fun e => out[e.2]?).getD (default : Tag)
    let kinds := if rst then
        [("H","title"),("h","subtitle"),("c","chapter"),("s","section"),("S","subsection"),("t","subsubsection")]
      else [("c","chapter"),("s","section"),("S","subsection"),("t","subsubsection"),
            ("T","l4subsection"),("u","l5subsection")]
    let some (k,kind) := kinds[d-1]? | continue
    stack := (d, out.size) :: stack
    out := out.push { tag name line k with
      kind, scopeKind := p.kind, fields := [("sectionMarker",c)],
      scope := joinScope p.scope p.name (if rst then "." else "\"\""), qual := some "" }
  for (_,i) in stack do out := closeAt out i s.lines.size
  return out.toList

-- Delay containers until the closing delimiter for postorder emission.
structure Frame where
  item : Tag := default
  path : String := ""
  idx : Nat := 0
  deriving Inhabited

def json (s : Src) : List Tag := Id.run do
  let mut stack : List Frame := []
  let mut out : Array Tag := #[]
  let mut key := ""
  let mut line := 0
  let mut value := false
  for raw in s.lines, n in [1:s.lines.size+1] do
    let mut quoted := false
    let mut esc := false
    let mut word := false
    let mut buf := ""
    let mut hex := ""
    for c in raw.toList do
      if quoted then
        if hex != "" then
          hex := hex.push c
          if hex.length == 5 then
            let code := (hex.toList.drop 1).foldl (fun a h =>
              a*16 + (if h.isDigit then h.toNat-48 else h.toLower.toNat-87)) 0
            buf := buf.push (Char.ofNat code)
            hex := ""
          continue
        if esc then
          esc := false
          if c == 'u' then hex := "u"
          else buf := buf.push (match c with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | _ => c)
          continue
        if c == '\\' then esc := true; continue
        if c != '"' then buf := buf.push c; continue
        quoted := false
      else
        if c == '"' then quoted := true; buf := ""; word := false; continue
        if c == ':' then value := true; word := false; continue
        if c == ',' || c.isWhitespace then word := false; continue
        if c == '}' || c == ']' then
          if let f :: tail := stack then
            if !tail.isEmpty then out := out.push { f.item with endLine := n }
            stack := tail
          word := false
          value := false
          continue
        if c != '[' && c != '{' then
          if word then continue
          word := true
          if !(c.isDigit || "-tfn".toList.contains c) then continue
      let f := stack.headD default
      let array := f.item.k == "a"
      if c == '"' && !array && !value then
        key := buf
        line := n
        continue
      let (k,kind) := match c with
        | '{' => ("o","object") | '[' => ("a","array") | '"' => ("s","string")
        | 't' | 'f' => ("b","boolean") | 'n' => ("z","null") | _ => ("n","number")
      let name := if array then toString f.idx else key
      let t := { tag name (if array || line == 0 then n else line) k with
        kind, scope := f.path, scopeKind := if f.path == "" then "" else f.item.kind,
        nth := if array then some f.idx else none, endLine := n }
      if array then stack := { f with idx := f.idx+1 } :: stack.drop 1
      if k == "a" || k == "o" then
        stack := { item := t, path := joinScope f.path name } :: stack
      else if !stack.isEmpty then out := out.push t
      value := false
      key := ""
      line := 0
  return out.toList

def config (s : Src) (toml : Bool) : List Tag := Id.run do
  let mut out : Array Tag := #[]
  let mut sec := ""
  let mut pos := 0
  for raw in s.lines, n in [1:s.lines.size+1] do
    let x := trim raw
    if x.startsWith "#" || x.startsWith ";" then continue
    if x.startsWith "[" && x.contains "]" then
      if sec != "" then out := closeAt out pos (n-1)
      sec := trim (left (drop x (if x.startsWith "[[" then 2 else 1)) "]")
      pos := out.size
      out := out.push { tag sec n (if toml then "t" else "s") with
        kind := if toml then "table" else "section" }
    else if x.contains "=" || (!toml && x.contains ":") then
      let name := trim (left x (if x.contains "=" then "=" else ":"))
      if name != "" then
        out := out.push { tag name n "k" with
          kind := "key", scope := sec, qual := some "",
          scopeKind := if sec == "" then "" else if toml then "table" else "section" }
  if sec != "" then out := closeAt out pos s.lines.size
  return out.toList

def makeTags (s : Src) : List Tag := Id.run do
  let mut a : Array Tag := #[]
  let mut targets : List Nat := []
  let mut macroPos := none
  let mut cont := false
  for raw in s.lines, n in [1:s.lines.size+1] do
    let x := trim (left raw "#")
    let skip := cont || raw.startsWith "\t" || x == ""
    cont := raw.endsWith "\\"
    if skip then continue
    if let some p := macroPos then
      if x == "endef" then
        a := closeAt a p n
        macroPos := none
      continue
    for i in targets do a := closeAt a i (n-1)
    targets := []
    let ws := (words x).dropWhile (["export","override","private"].contains ·)
    let h := ws.headD ""
    if ["include","-include","sinclude"].contains h then
      for f in ws.drop 1 do
        if f != "\\" then
          a := a.push { tag f n "I" with role := if h == "include" then "included" else "optional" }
    else if h == "define" && ws.length > 1 then
      macroPos := some a.size
      a := a.push (tag (ws[1]?.getD "") n "m")
    else
      let lhs := trim (left x "=")
      if x.contains "=" && (!lhs.contains ":" || lhs.endsWith ":") then
        let name := letters h (fun c => !":+=?!".toList.contains c)
        if name != "" && !lhs.endsWith "+" then a := a.push (tag name n "m")
      else if x.contains ":" then
        for name in words (left x ":") do
          if [".PHONY",".SUFFIXES",".DEFAULT",".PRECIOUS",".INTERMEDIATE",".SECONDARY",
              ".DELETE_ON_ERROR",".IGNORE",".LOW_RESOLUTION_TIME",".SILENT",
              ".EXPORT_ALL_VARIABLES",".NOTPARALLEL",".ONESHELL",".POSIX","&"].contains name then continue
          targets := a.size :: targets
          a := a.push (tag name n "t")
  for i in targets do a := closeAt a i s.lines.size
  return a.toList

def yaml (s : Src) : List Tag := Id.run do
  let mut a : Array Tag := #[]
  let mut plays : List (Nat × Nat) := []
  -- Ansible play names are keys of mappings in the document's root sequence.
  let mut atStart := true
  let mut seqIndent : Option Nat := none
  let mut keyIndent : Option Nat := none
  for raw in s.lines, n in [1:s.lines.size+1] do
    let x := trim (left raw " #")
    if x == "" || x.startsWith "#" then continue
    let indent := raw.length - (unlead raw).length
    let item := x == "-" || x.startsWith "- "
    if x == "---" || x == "..." then
      atStart := true
      seqIndent := none
      keyIndent := none
    else if atStart && !x.startsWith "%" then
      atStart := false
      if item then seqIndent := some indent
    let rootItem := item && seqIndent == some indent
    if rootItem then keyIndent := none
    for (d,i) in plays do
      if indent >= d && !(indent == d && (x.startsWith "name:" || x.startsWith "---" || x.startsWith "...")) then break
      a := closeAt a i n
      plays := plays.drop 1
    let y := if x.startsWith "- " then unlead (drop x 1) else x
    for w in words y do
      if w.startsWith "&" || w.startsWith "*" then
        let key := letters (drop w 1) (fun c => !",[]{}".toList.contains c)
        if key != "" then
          a := a.push { tag key n "a" with
            kind := "anchor", role := if w.startsWith "*" then "alias" else "" }
    let keyColumn := indent + (x.length - y.length)
    if seqIndent.isSome && keyIndent.isNone && x != "-" then keyIndent := some keyColumn
    if keyIndent == some keyColumn && (!item || rootItem) && y.startsWith "name:" then
      let name := trim (right y ":")
      let q := take name 1
      let v := if (q == "\"" || q == "'") && name.endsWith q then
          take (drop name 1) (name.length-2) else name
      if v != "" then
        plays := (indent + (x.length - y.length),a.size) :: plays
        a := a.push { tag v n "p" with lang := "AnsiblePlaybook", kind := "play", extra := "subparser" }
  for (_,i) in plays do a := closeAt a i (s.lines.size+1)
  return a.toList

def css (s : Src) : List Tag := Id.run do
  let mut a : Array Tag := #[]
  let mut buf := ""
  let mut start := 1
  let mut quote := ' '
  let mut comment := false
  let mut esc := false
  let mut last := ' '
  let mut depth := 0
  let mut pending : Array Tag := #[]
  for raw in s.lines, n in [1:s.lines.size+1] do
    for c in (raw.push ' ').toList do
      let prev := last
      last := c
      if comment then
        if prev == '*' && c == '/' then comment := false; last := ' '
        continue
      if esc then esc := false
      else if c == '\\' then esc := true
      else if quote != ' ' then
        if c == quote then quote := ' '
      else if c == '\'' || c == '"' then quote := c
      else if prev == '/' && c == '*' then
        comment := true
        buf := take buf (buf.length-1)
        continue
      else if c == '(' || c == '[' then depth := depth + 1
      else if c == ')' || c == ']' then depth := depth - 1
      else if depth == 0 then
        if c == ';' || c == '}' then buf := ""; pending := #[]; continue
        if c == '{' || c == ',' then
          let name := compact buf
          if name.startsWith "@" && c == ',' then continue
          if name != "" && !name.startsWith "@" then
            let k := if name.startsWith "." then "c" else if name.startsWith "#" then "i" else "s"
            pending := pending.push (tag name start k)
          if c == '{' then
            a := a ++ pending
            pending := #[]
          buf := ""
          continue
      if buf == "" then
        if c.isWhitespace then continue
        start := n
      buf := buf.push c
  return a.toList

def attrs (x : String) : List (String × String) := Id.run do
  let mut a : Array (String × String) := #[]
  let mut rest := unlead x
  for _ in [:x.length] do
    if rest == "" then break
    let key := letters rest (fun c => !c.isWhitespace && c != '=')
    rest := unlead (drop rest key.length)
    if !rest.startsWith "=" then continue
    rest := unlead (drop rest 1)
    let q := take rest 1
    if q == "'" || q == "\"" then
      let val := letters (drop rest 1) (fun c => String.singleton c != q)
      a := a.push (key,val)
      rest := unlead (drop rest (val.length+2))
    else
      let val := letters rest (!·.isWhitespace)
      a := a.push (key,val)
      rest := unlead (drop rest val.length)
  return a.toList

private def hex (n size : Nat) : String := Id.run do
  let mut s := ""
  let mut x := n
  for _ in [:size] do
    s := String.singleton ("0123456789abcdef".toList[x%16]!) ++ s
    x := x / 16
  return s

def markup (s : Src) (xml : Bool) : List Tag := Id.run do
  let mut a : Array Tag := #[]
  let mut path : List String := []
  let mut anon := 0
  let mut defaultNS := 0
  let mut inside := false
  let mut quote := ' '
  let mut comment := false
  let mut start := 1
  let mut buf := ""
  let mut head := ""
  let mut title := ""
  let mut atLine := 0
  let mut guest := ""
  let mut style := ""
  let mut base := 0
  for raw in s.lines, n in [1:s.lines.size+1] do
    for c in (raw.push '\n').toList do
      if !inside then
        if c == '<' then
          inside := true
          start := n
          buf := ""
        else if guest == "style" then style := style.push c
        else if head != "" then title := title.push c
        continue
      if comment then
        if c == '>' && buf.endsWith "--" then
          inside := false
          comment := false
        else buf := (if buf.endsWith "-" then "-" else "").push c
        continue
      if quote != ' ' then
        if c == quote then quote := ' '
        buf := buf.push c
        continue
      if c == '<' && guest != "" then buf := ""; continue
      if c != '>' then
        if guest == "" && (c == '"' || c == '\'') then quote := c
        buf := buf.push c
        if buf == "!--" && guest == "" then comment := true
        continue
      inside := false
      let x := trim buf
      if guest != "" then
        if x.toLower == "/" ++ guest then
          if guest == "style" then
            for t in css { s with lines := (style.splitOn "\n").toArray } do
              a := a.push { t with lang := "CSS", extra := "guest", line := base+t.line-1 }
            style := ""
          guest := ""
        continue
      if x.startsWith "!" || x.startsWith "?" then continue
      if x.startsWith "/" then
        if xml then path := path.drop 1
        else if head != "" && (drop x 1).toLower == head then
          let (k,kind) := if head == "h1" then ("h","heading1")
            else if head == "h2" then ("j","heading2") else ("k","heading3")
          if compact title != "" then a := a.push { tag (compact title) atLine k with kind }
          head := ""
        continue
      let el := letters x (fun ch => !ch.isWhitespace && ch != '/')
      if el == "" then continue
      let nm := el.toLower
      if xml then path := el :: path
      let kv := attrs (drop x el.length)
      if xml then
        if defaultNS > path.length then defaultNS := 0
        if (kv.lookup "xmlns").isSome then defaultNS := path.length
        if defaultNS > 0 && !el.contains ":" then path := "*" :: path.drop 1
      for (attr,v) in kv do
        if v == "" then continue
        if xml then
          if attr == "id" || attr == "xml:id" then
            a := a.push { tag v start "i" with
              kind := "id", xpath := "/" ++ String.intercalate "/" path.reverse ++ "/@" ++ attr }
          else if attr.startsWith "xmlns:" then
            a := a.push { tag (drop attr 6) start "n" with kind := "nsprefix", fields := [("uri",v)] }
          else if attr == "xmlns" then
            anon := anon+1
            let hash := s.path.toUTF8.data.foldl (fun (x : UInt32) i => x * 33 + i.toUInt32) 5381
            let nm := "ns" ++ hex hash.toNat 8 ++ hex anon 2 ++ "01"
            a := a.push { tag nm start "n" with kind := "nsprefix", fields := [("uri",v)], extra := "anonymous" }
        else
          match attr.toLower with
          | "id" => a := a.push { tag v start "i" with kind := "id" }
          | "name" => if nm == "a" then a := a.push { tag v start "a" with kind := "anchor" }
          | "class" =>
            for cl in words v do
              a := a.push { tag cl start "c" with kind := "class", role := "attribute" }
          | "src" =>
            if nm == "script" then a := a.push { tag v start "J" with kind := "script", role := "external" }
          | "href" =>
            if nm == "link" && kv.contains ("rel","stylesheet") then
              a := a.push { tag v start "s" with kind := "stylesheet", role := "external" }
          | _ => pure ()
      if x.endsWith "/" then
        if xml then path := path.drop 1
      else if !xml then
        if nm == "script" || nm == "style" then
          guest := nm
          base := start
        else if ["title","h1","h2","h3"].contains nm then
          head := nm
          title := ""
          atLine := start
  return a.toList

def parse (s : Src) : List Tag :=
  match s.lang with
  | "Markdown" => headings s false
  | "HTML" => markup s false
  | "CSS" => css s
  | "JSON" => json s
  | "Yaml" | "YAML" => yaml s
  | "Make" => makeTags s
  | "INI" | "Iniconf" => config s false
  | "XML" => markup s true
  | "Rst" => headings s true
  | "TOML" => config s true
  | _ => []

def optlib (s : Src) : List Tag := Id.run do
  let mut out : Array Tag := #[]
  let mut parent := ""
  let mut start := 0
  for l in s.lines, n in [1:s.lines.size+1] do
    let x := trim l
    if x.startsWith "--langdef=" then
      if parent != "" then out := closeAt out start (n-1)
      parent := left (right x "=") "{"
      start := out.size
      out := out.push (tag parent n "l")
    else if x.startsWith "--kinddef-" || x.startsWith "--regex-" then
      let v := right x "="
      let opts := v.splitOn (take v 1)
      let name := if x.startsWith "--kinddef-" then left (right v ",") "," else right (opts[3]?.getD "") ","
      if name != "" then
        out := out.push { tag name n "k" with scope := parent, scopeKind := "langdef", qual := some "" }
  if parent != "" then out := closeAt out start s.lines.size
  return out.toList

end Tags.Data
