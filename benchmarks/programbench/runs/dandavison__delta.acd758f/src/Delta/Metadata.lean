import Delta.Types
import Delta.Style
import Delta.Swatches
namespace Delta.Metadata
open Delta.Types

private def cut (s sep : String) : Option (String × String) :=
  match s.splitOn sep with
  | x :: y :: ys => some (x, String.intercalate sep (y :: ys))
  | _ => none

private def hex (cs : List Char) : Option Nat :=
  cs.foldlM (fun n ch => do
    let k := ch.toLower.toNat
    if ch.isDigit then return n * 16 + (k - 48)
    if 97 ≤ k && k ≤ 102 then return n * 16 + (k - 87)
    none) 0

private def noTheme (c : Cfg) :=
  (c.get "syntax-theme" c.theme).toLower == "none"

private def fg (c : Cfg) :=
  if noTheme c then "" else Swatches.sgr c.rgb (Swatches.palette c.theme).fg

private def paint (p s : String) :=
  if p.isEmpty then s else esc ++ p ++ "m" ++ s ++ reset

private def joinStyle (a b : String) :=
  if a.isEmpty || b.isEmpty then a ++ b else a ++ ";" ++ b

private structure Blame where
  commit : String
  author : String
  date : String
  time : String
  zone : String
  number : String
  code : String

private def blame? (line : String) : Option Blame := do
  let (pre, rest) ← cut line " ("
  let commit ← (words pre).head?
  let hash := if commit.startsWith "^" then drop commit 1 else commit
  guard (hash.length ≥ 7 && hash.length ≤ 40 && (hex hash.toList).isSome)
  let (info, code) ← cut rest ")"
  let number :: zone :: time :: date :: names := (words info).reverse | none
  guard (!names.isEmpty && number.toNat?.isSome && zone.length == 5 &&
    (drop zone 1).toNat?.isSome && time.length == 8 && date.length == 10 &&
    (date.splitOn "-").length == 3 && (time.splitOn ":").length == 3)
  let author := String.intercalate " " names.reverse
  return { commit, author, date, time, zone, number, code }

private def epochDays (y m d : Nat) :=
  let y := if m < 3 then y-1 else y
  let m := if m < 3 then m+9 else m-3
  y*365 + y/4 - y/100 + y/400 + (153*m+2)/5 + d - 719469

private def humanTime (now date : Nat) : String :=
  let dur := (now-date) + (date-now)
  let days := dur / 86400
  let units := fun (n : Nat) (unit : String) =>
    if n == 1 then (if unit == "hour" then "an " else "a ") ++ unit else toString n ++ " " ++ unit ++ "s"
  let x := if days >= 548 then units (max 2 (days/365)) "year"
    else if days >= 365 then "a year"
    else if days >= 45 then units (max 2 (days/30)) "month"
    else if days >= 29 then "a month"
    else if days >= 11 then units (max 2 (days/7)) "week"
    else if days >= 7 then "a week"
    else if days > 0 then units days "day"
    else if dur >= 3600 then units (dur/3600) "hour"
    else if dur >= 60 then units (dur/60) "minute"
    else units dur "second"
  if dur < 11 then "now" else if date > now then "in " ++ x else x ++ " ago"

private def timestamp (c : Cfg) (b : Blame) : String := Id.run do
  let [year, month, day] := b.date.splitOn "-" | return b.date
  let [hour, minute, second] := b.time.splitOn ":" | return b.time
  let format := c.get "blame-timestamp-output-format"
  if format.isEmpty then
    let days := epochDays (year.toNat?.getD 0) (month.toNat?.getD 1) (day.toNat?.getD 1)
    let date := days*86400 + 3600 * hour.toNat?.getD 0 + 60 * minute.toNat?.getD 0 + second.toNat?.getD 0
    return humanTime (c.num "clock-ns" 0 / 1000000000) date
  return [("%F", b.date), ("%T", b.time), ("%Y", year), ("%y", drop year 2),
    ("%m", month), ("%d", day), ("%H", hour), ("%M", minute), ("%S", second),
    ("%R", take b.time 5), ("%z", b.zone), ("%:z", take b.zone 3 ++ ":" ++ drop b.zone 3),
    ("%%", "%")].foldl (fun s (k, v) => s.replace k v) format

private def field (arg : String) (d : Nat) (s : String) : String :=
  let parts := arg.splitOn "."
  let arg := parts.headD ""
  let s := if let some precision := (parts[1]?.getD "").toNat? then take s precision else s
  let w := ((arg.replace "<" "" |>.replace ">" "" |>.replace "^" "").toNat?).getD d
  let pad := min 10000 (w - s.length)
  let left := if arg.startsWith ">" then pad else if arg.startsWith "^" then (pad+1) / 2 else 0
  spaces left ++ s ++ spaces (pad - left)

private def label (c : Cfg) (b : Blame) :=
  let fmt := c.get "blame-format" "{timestamp:<15} {author:<15.14} {commit:<8}"
  let parts := fmt.splitOn "{"
  (parts.headD "") ++ String.join (parts.tail.map fun part => Id.run do
    let some (spec, rest) := cut part "}" | return "{" ++ part
    let (k, arg) := (cut spec ":").getD (spec, "")
    let val ← match k with
      | "author" => pure b.author
      | "timestamp" => pure (timestamp c b)
      | "commit" => pure b.commit
      | _ => return "{" ++ part
    return field arg 15 val ++ rest)

private def separator (fmt n : String) (repeated : Bool) : String × String × String := Id.run do
  if fmt == "none" then return ("", "", "│")
  if fmt == "" then return ("│", field "^4" 4 n, "│")
  let some (l, rest) := cut fmt "{n" | return (fmt, "", "")
  let some (arg, r) := cut rest "}" | return (fmt, "", "")
  let spec := (drop arg 1).splitOn "_"
  let typ := spec[1]?.getD ""
  let period := (drop typ 6).toNat?.getD 0
  let hide := repeated && (typ == "block" || (period > 0 && (n.toNat?.getD 0-1)%period != 0))
  let f := spec.headD ""
  return (l, field (if f == "" then "^4" else f) 4 (if hide then "" else n), r)

private def background (color : String) : String := Id.run do
  if color.startsWith "#" && color.length == 7 then
    let some n := hex (drop color 1).toList | return ""
    return s!"48;2;{n / 65536};{n / 256 % 256};{n % 256}"
  if color.toNat?.isSome then return "48;5;" ++ color
  return (Style.color true true color.toLower).getD ""

private def renderBlame (c : Cfg) (colorize : String → String → String)
    (input : List String) : String := Id.run do
  let palette := words (c.get "blame-palette"
    (if c.light then "#ffffff #dddddd #bbbbbb" else "#000000 #222222 #444444"))
  let mut prev := ""
  let mut idx := 0
  let mut assigned : List (String × Nat) := []
  let mut last := ""
  let mut out := ""
  for line in input do
    let some b := blame? line | out := out ++ line ++ "\n"; continue
    let repeated := prev == b.commit
    if !repeated && prev != "" then idx := idx + 1
    prev := b.commit
    let assignedIndex := (assigned.find? (·.1 == b.commit)).map Prod.snd
    idx := assignedIndex.getD (idx % palette.length)
    if assignedIndex.isNone then assigned := (b.commit,idx) :: assigned
    let color := palette[idx]?.getD "normal"
    let bg := background color
    let band := fun s => if bg.isEmpty then colorize ("normal " ++ color) s else paint bg s
    let value := label c b
    let caption := if last == value then spaces value.length else value
    last := value
    let (l, n, r) := separator (c.get "blame-separator-format") b.number repeated
    let style := c.get "blame-code-style" "auto"
    let border := if c.has "blame-separator-style" then colorize (c.get "blame-separator-style")
      else if style == "auto" then band else fun s => s
    let code := if style == "auto" then
        paint (joinStyle bg (fg c)) b.code ++
          (if c.variableWidth then "" else band (esc ++ "0K"))
      else if style == "syntax" then paint (fg c) b.code else colorize style b.code
    let metadata := if c.get "blame-style" "auto" == "auto" then band caption
      else colorize (c.get "blame-style") caption
    out := out ++ metadata ++ border l ++ band n ++ border r ++ code ++ "\n"
  return out

-- A ripgrep document is a stream of independent, shallow JSON records.
private def quoted : List Char → String → Option (String × List Char)
  | [], _ => none
  | '"' :: cs, s => some (s, cs)
  | '\\' :: 'u' :: a :: b :: c :: d :: cs, s => do
    let n ← hex [a,b,c,d]
    if 0xd800 ≤ n && n < 0xdc00 then
      let '\\' :: 'u' :: e :: f :: g :: h :: tail := cs | none
      let m ← hex [e,f,g,h]
      guard (0xdc00 ≤ m && m < 0xe000)
      quoted tail (s.push (Char.ofNat (65536 + (n - 0xd800) * 1024 + (m - 0xdc00))))
    else quoted cs (s.push (Char.ofNat n))
  | '\\' :: c :: cs, s =>
    let ch := match c with
      | 'n' => '\n' | 't' => '\t' | 'r' => '\r'
      | 'b' => '\x08' | 'f' => '\x0c' | _ => c
    quoted cs (s.push ch)
  | c :: cs, s => quoted cs (s.push c)

private inductive J where
  | atom (s : String)
  | group (kv : List (String × J))

private def J.get? (j : J) (k : String) : Option J := do
  let .group kv := j | none
  return (← kv.find? (·.1 == k)).2

private def J.val? (j : J) (k : String) : Option String := do
  let .atom s ← j.get? k | none
  return s

private def ws (cs : List Char) := cs.dropWhile Char.isWhitespace

private def parseJ : Nat → List Char → Option (J × List Char)
  | 0, _ => none
  | depth+1, input => do
    let x :: xs := ws input | none
    if x == '"' then
      let (v, rem) ← quoted xs ""
      return (.atom v, rem)
    if x != '{' && x != '[' then
      let cs := (x :: xs).takeWhile fun c =>
        !c.isWhitespace && ![',','}',']'].contains c
      guard (!cs.isEmpty)
      return (.atom (String.ofList cs), (x :: xs).drop cs.length)
    let stop := if x == '{' then '}' else ']'
    let mut rest := ws xs
    let mut kv := []
    for _ in [:xs.length] do
      if rest.head? == some stop then return (.group kv.reverse, rest.tail)
      let mut key := ""
      if x == '{' then
        let '"' :: chars := rest | none
        let (k, rem) ← quoted chars ""
        let ':' :: tail := ws rem | none
        key := k
        rest := tail
      let (j, rem) ← parseJ depth rest
      kv := (key, j) :: kv
      rest := ws rem
      if rest.head? == some ',' then rest := ws rest.tail
      else guard (rest.head? == some stop)
    none

private def event? (line : String) : Option (String × J) := do
  let (j, tail) ← parseJ 12 line.toList
  guard (ws tail).isEmpty
  let kind ← j.val? "type"
  guard (["begin","end","match","context","summary"].contains kind)
  let data ← j.get? "data"
  guard (kind == "summary" || (data.get? "path").isSome)
  return (kind, data)

private def ranges (data : J) : List (Nat × Nat) := Id.run do
  let some (.group subs) := data.get? "submatches" | return []
  return subs.filterMap fun (_, sub) => do
    let a ← (← sub.val? "start").toNat?
    let b ← (← sub.val? "end").toNat?
    return (a, b)

-- Keep the syntax lexer on the full line. Ripgrep positions count UTF-8
-- bytes, excluding all the SGRs inserted by the lexer.
private def overlay (c : Cfg) (colorize : String → String → String)
    (styled : String) (spans : List (Nat × Nat)) : String := Id.run do
  if spans.isEmpty then return styled
  let word := c.get "grep-match-word-style" "auto"
  let bg := if c.light then "48;5;120" else "48;5;28"
  let parts := styled.splitOn esc
  let mut out := ""
  let mut pos := 0
  let mut todo := spans
  let mut firstPart := true
  for part in parts do
    let (style, raw) := if firstPart then ("", part) else (cut part "m").getD ("", part)
    firstPart := false
    let base := if style == "0" then "" else style
    let mut active := false
    let mut buf := ""
    let mut started := false
    for ch in raw.toList do
      todo := todo.dropWhile (fun p => p.2 ≤ pos)
      let hit := match todo with
        | [] => false
        | (a, _) :: _ => decide (a ≤ pos)
      if active != hit then
        if active then
          out := out ++ (if word == "auto" then reset else colorize word buf)
          buf := ""
          started := false
        else if word == "auto" then
          out := out ++ esc ++ (if started then bg else joinStyle bg base) ++ "m"
        else if started && base != "" then out := out ++ reset
        active := hit
      if active && word != "auto" then buf := buf.push ch
      else
        if !active && !started && base != "" then out := out ++ esc ++ base ++ "m"
        out := out.push ch
        started := true
      pos := pos + ch.utf8Size
    if active && word != "auto" then out := out ++ colorize word buf
    else if started && (active || base != "") then out := out ++ reset
  return out

private def renderRg (c : Cfg) (colorize syntaxCode : String → String → String)
    (input : List String) : String := Id.run do
  let classic := c.get "grep-output-type" == "classic"
  let mut prev := none
  let mut out := ""
  for line in input do
    let some (kind, data) := event? line | out := out ++ line ++ "\n"; continue
    if kind != "match" && kind != "context" then continue
    let some path := (data.get? "path").bind (·.val? "text") | continue
    let some body := (data.get? "lines").bind (·.val? "text") | continue
    let num := (data.val? "line_number").getD ""
    let context := kind == "context"
    let sep := if context then "-" else ":"
    let file := colorize (c.get "grep-file-style" "magenta") path
    if !classic && prev != some path then
      if prev.isSome then out := out ++ "\n"
      out := out ++ file ++ " \n"
    prev := some path
    let style := c.get (if context then "grep-context-line-style" else "grep-match-line-style") "syntax"
    let n := if num == "" || num == "null" then ""
      else colorize (c.get "grep-line-number-style" "green") num ++ sep
    let raw := if body.endsWith "\r\n" then take body (body.length - 2)
      else if body.endsWith "\n" then take body (body.length - 1) else body
    let styled := if style == "syntax" || style == "auto" then
        if noTheme c then raw else syntaxCode path raw
      else colorize style raw
    let code := overlay c colorize styled (ranges data)
    out := out ++ (if classic then file ++ sep ++ n ++ "  " else n) ++ code ++ "\n"
  return out

def renderMeta (c : Cfg) (colorize : String → String → String)
    (syntaxCode : String → String → String) (input : List String) : Option String := do
  let first ← input.head?
  if (trim first).startsWith "{" && (event? first).isSome then
    return renderRg c colorize syntaxCode input
  if (blame? first).isSome then return renderBlame c colorize input
  none

end Delta.Metadata
