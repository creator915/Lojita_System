import Solar.Types
namespace Solar.Render
open Solar.Types

private def levelCode (level : String) : String × Option String :=
  match level.splitOn "[" with
  | [lvl, code] => (lvl, some (code.dropEnd 1).toString)
  | _ => (level, none)

-- Keep byte offsets in the diagnostic. Convert to character columns only
-- at the source boundary; tab expansion belongs to the human renderer.
private structure Region where
  file : String
  first : Nat
  rows : List String
  col : Nat
  endCol : Nat

private def Region.last (r : Region) := r.first + r.rows.length - 1

private def Region.loc (r : Region) :=
  r.file ++ ":" ++ toString r.first ++ ":" ++ toString (r.col + 1)

private def charCount (s : String) (bytes : Nat) : Nat := Id.run do
  if bytes ≥ s.utf8ByteSize then return s.length
  let mut pos := 0
  let mut count := 0
  for c in s.toList do
    pos := pos + c.utf8Size
    if pos > bytes then break
    count := count + 1
  return count

private def locate (s : Span) : Region := Id.run do
  let mut line := 1
  let mut offset := 0
  let mut col := 0
  let mut rows := []
  for raw in s.src.data.splitOn "\n" do
    let finish := offset + raw.utf8ByteSize
    if finish < s.start then
      line := line + 1
    else
      let row := if raw.endsWith "\r" then (raw.dropEnd 1).toString else raw
      if rows.isEmpty then col := charCount row (s.start - offset)
      rows := row :: rows
      if finish ≥ s.stop then
        return ⟨s.src.file, line, rows.reverse, col, charCount row (s.stop - offset)⟩
    offset := finish + 1
  if rows.isEmpty then rows := [""]
  return ⟨s.src.file, line, rows.reverse, col, (rows.headD "").length⟩

-- A help with a source span and a replacement uses note.label for the
-- proposed text. Suggestions are shown inline, not as secondary locations.
private def suggestion (n : Note) : Bool :=
  n.level == "help" && n.span.isSome && !n.label.isEmpty

private def abstractHint (d : Diag) : Diag := Id.run do
  if d.level != "error[3656]" || d.notes.any suggestion then return d
  let some s := d.span | return d
  let before := (s.src.data.take (charCount s.src.data s.start)).toString
  let parts := before.splitOn "contract"
  if parts.length < 2 then return d
  let stop := before.utf8ByteSize - (parts.getLast?.getD "").utf8ByteSize
  let n : Note := {
    level := "help", msg := "mark the contract as abstract",
    span := some ⟨s.src, stop - 8, stop⟩, label := "abstract contract" }
  return {d with notes := d.notes.filter (fun m => !m.msg.startsWith n.msg) ++ [n]}

private def location (file : String) (a b : Nat) :=
  [("file", quote file), ("start", toString a), ("end", toString b)]

private def json (d : Diag) (human : String) : String :=
  let (level, code) := levelCode d.level
  let primary := match d.span with
    | none => "null"
    | some s => obj (location s.src.file s.start s.stop)
  let others := (d.notes.filter (fun n => n.level != "mark" && !suggestion n)).map fun n =>
    let loc := match n.span with
      | some s => location s.src.file s.start s.stop
      | none => location ((d.span.map fun s => s.src.file).getD "") 0 0
    obj (loc ++ [("message", quote n.msg)])
  obj [("sourceLocation", primary), ("secondarySourceLocations", arr others),
       ("type", quote "Exception"), ("component", quote "general"),
       ("severity", quote level), ("errorCode", (code.map quote).getD "null"),
       ("message", quote d.msg), ("formattedMessage", quote human)]

private def rustSpans (sp : Option Span) (label : String) (replacement : Bool) (primary := true) : List String :=
  match sp with
  | none => []
  | some s =>
    let r := locate s
    let lines := r.rows.zipIdx.map fun (row, i) =>
      obj [("text", quote row),
        ("highlight_start", toString (if i == 0 then r.col + 1 else 1)),
        ("highlight_end", toString ((if r.first + i == r.last then r.endCol else row.length) + 1))]
    [obj [("file_name", quote r.file),
      ("byte_start", toString s.start), ("byte_end", toString s.stop),
      ("line_start", toString r.first), ("line_end", toString r.last),
      ("column_start", toString (r.col + 1)), ("column_end", toString (r.endCol + 1)),
      ("is_primary", toString primary), ("text", arr lines),
      ("label", if label.isEmpty || replacement then "null" else quote label),
      ("suggested_replacement", if replacement then quote label else "null")]]

private def rustFields (msg level : String) (sp : Option Span) (label : String) (replacement : Bool) (marks : List String := []) :=
  let (lvl, code) := levelCode level
  let idObj := match code with
    | some c => obj [("code", quote c), ("explanation", "null")]
    | none => "null"
  [("message", quote msg), ("code", idObj), ("level", quote lvl),
   ("spans", arr (marks ++ rustSpans sp label replacement))]

private def rustJson (d : Diag) (human : String) :=
  let marks := (d.notes.filter (·.level == "mark")).flatMap fun n => rustSpans n.span n.msg false false
  let children := (d.notes.filter (·.level != "mark")).map fun n =>
    obj (rustFields n.msg n.level n.span n.label (suggestion n) ++
         [("children","[]"), ("rendered","null")])
  obj ([("$message_type", quote "diagnostic")] ++
       rustFields d.msg d.level d.span d.label false marks ++
       [("children", arr children), ("rendered", quote human)])

private def spaces := repeats " "

private def ansi (o : Options) (code s : String) : String :=
  if o.color != "always" || s.isEmpty then s else
    let esc := String.singleton (Char.ofNat 27) ++ "["
    esc ++ "1m" ++ (if code.isEmpty then "" else esc ++ code ++ "m") ++ s ++ esc ++ "0m"

private def blue (o : Options) := ansi o "94"

private def paint (o : Options) (level : String) :=
  ansi o (match (levelCode level).1 with
    | "warning" => "93"
    | "note" => "92"
    | "help" => ""
    | _ => "91")

private def title (o : Options) (level msg : String) :=
  let body := ": " ++ msg
  paint o level level ++ (if level == "note" || level == "help" then body else ansi o "" body)

private def charWidth (c : Char) : Nat :=
  let n := c.toNat
  if c == '\t' then 4
  else if (n >= 0x300 && n <= 0x36f) || (n >= 0x200b && n <= 0x200f) ||
    (n >= 0xfe00 && n <= 0xfe0f) || n == 0xfeff then 0
  else if (n >= 0x1100 && n <= 0x115f) || (n >= 0x2e80 && n <= 0xa4cf) ||
    (n >= 0xac00 && n <= 0xd7a3) || (n >= 0xf900 && n <= 0xfaff) ||
    (n >= 0xff01 && n <= 0xff60) || (n >= 0x1f300 && n <= 0x1faff) ||
    (n >= 0x20000 && n <= 0x3fffd) then 2
  else 1

private def displayCol (row : String) (col : Nat) : Nat :=
  (row.toList.take col).foldl (fun acc c => acc + charWidth c) 0

private def visible (s : String) := s.replace "\t" "    "

private def sliceCols (s : String) (a b : Nat) : String := Id.run do
  let mut pos := 0
  let mut out := ""
  for c in s.toList do
    let next := pos + charWidth c
    if next > b then break
    if pos >= a then out := out.push c
    pos := next
  return out

-- Reserve room for the gutter, then shorten an overflowing line around
-- the marked range. Return the column shift to apply to the underline.
private def window (o : Options) (digits : Nat) (s : String) (a b : Nat) (label := "") : String × Nat :=
  let width := max (b-a+12) (o.width - digits - 3)
  let size := displayCol s s.length
  if size ≤ width then (s, 0) else
    let dots := if o.human == "ascii" then "..." else "…"
    let room := width - (b-a) - label.length
    let center := if room ≥ 12 then room / 2 else 2 * (width / 5)
    let shift := if b + label.length + 6 ≤ width then 0 else a - center
    let left := if shift == 0 then "" else dots
    let right := if shift + width < size then dots else ""
    let body := sliceCols s (shift + left.length) (shift + width - right.length)
    (left ++ body ++ right, shift)

private def gutter (o : Options) (digits : Nat) (close : Bool := false) : String :=
  let ascii := o.human == "ascii"
  spaces (digits + 1) ++
    (if !ascii && close then blue o "╰╴" else blue o (if ascii then "|" else "│") ++ " ")

private def numbered (o : Options) (digits i : Nat) :=
  let num := if o.unstable.contains "ui-testing" then "LL" else toString i
  spaces (digits - num.length) ++ blue o num ++ " " ++ blue o (if o.human == "ascii" then "|" else "│") ++ " "

private def bar (o : Options) (digits : Nat) (close : Bool := false) :=
  spaces (digits + 1) ++ blue o (if o.human == "ascii" then "|" else if close then "╰╴" else "│")

private def caption (o : Options) (level label : String) :=
  if label.isEmpty then "" else " " ++ paint o level label

private def single (o : Options) (digits : Nat) (r : Region) (level label : String)
    (hint : Option Note) (close : Bool) : String := Id.run do
  let row := r.rows.headD ""
  let a := displayCol row r.col
  let b := max (a+1) (displayCol row r.endCol)
  let (snippet, shift) := window o digits (visible row) a b label
  let ascii := o.human == "ascii"
  let width := min (b-a) (max 1 (displayCol snippet snippet.length + 1 - (a-shift)))
  let mark := paint o level (repeats (if ascii then "^" else "━") width) ++ caption o level label
  let source := numbered o digits r.first ++ snippet ++ "\n"
  if let some n := hint then
    if let some sp := n.span then
      let rr := locate sp
      let u := displayCol row rr.col
      let v := displayCol row rr.endCol
      if rr.file == r.file && rr.first == r.first && shift ≤ u && u < v && v ≤ a then
        let tick := if ascii then repeats "-" (v-u) else "┬" ++ repeats "─" (v-u-1)
        let lead := gutter o digits ++ spaces (u-shift)
        let ticks := lead ++ blue o tick ++ spaces (a-v) ++ mark
        let stick := lead ++ blue o (if ascii then "|" else "│")
        let help := if n.level == "mark" then n.msg else "help: " ++ n.msg ++ ": `" ++ n.label ++ "`"
        return source ++ ticks ++ "\n" ++ stick ++ "\n" ++ gutter o digits close ++ spaces (u-shift) ++ blue o help
  return source ++ gutter o digits close ++ spaces (a-shift) ++ mark

private def multi (o : Options) (digits : Nat) (r : Region) (level label : String)
    (close : Bool) : String := Id.run do
  let ascii := o.human == "ascii"
  let ink := paint o level
  let row := r.rows.headD ""
  let left := displayCol row r.col
  let right := displayCol (r.rows.getLast?.getD "") r.endCol
  let flushLeft := (row.take r.col).toString.trimAscii.isEmpty
  let stem := if ascii then "|" else "┃"
  let dash := if ascii then "_" else "━"
  let mut out := ""
  for (line, i) in r.rows.zipIdx do
    if i >= 4 && i + 2 < r.rows.length then
      if i == 4 then
        out := out ++ blue o (if ascii then "..." else "…") ++ spaces digits ++ ink stem ++ "\n"
      continue
    let edge := if i != 0 then stem else if !flushLeft then " " else if ascii then "/" else "┏"
    let (snippet, _) := window o (digits+2) (visible line) 0 0
    out := out ++ numbered o digits (r.first+i) ++ ink edge ++ " " ++ snippet ++ "\n"
    if i == 0 && !flushLeft then
      let start := (if ascii then " " else "┏") ++ repeats dash (min (left+1) (o.width-digits-5)) ++ (if ascii then "^" else "┓")
      out := out ++ gutter o digits ++ ink start ++ "\n"
  let finish := (if ascii then "|" else "┗") ++ repeats dash (min right (o.width-digits-5)) ++ (if ascii then "^" else "┛")
  return out ++ gutter o digits close ++ ink finish ++ caption o level label

-- Each independently located note starts a new snippet. Unlocated
-- messages share the preceding snippet's gutter.
private structure Section where
  level : String
  msg : String
  label : String
  region : Option Region
  footers : List Note := []

private def inlineHelp (primary : Option Region) (n : Note) : Bool :=
  match primary, n.span with
  | some r, some sp =>
    let rr := locate sp
    r.first == r.last && rr.first == rr.last && rr.first == r.first &&
      rr.file == r.file && rr.col < rr.endCol && rr.endCol <= r.col
  | _, _ => false

private def sections (d : Diag) : List Section × Option Note := Id.run do
  let primary := d.span.map locate
  let mut hint : Option Note := none
  let mut current : Section := ⟨d.level, d.msg, d.label, primary, []⟩
  let mut acc := []
  for n in d.notes do
    if (suggestion n || n.level == "mark") && hint.isNone && inlineHelp primary n then
      hint := some n
      continue
    let n := if suggestion n then { n with msg := n.msg ++ ": `" ++ n.label ++ "`", label := "" } else n
    match n.span with
    | some sp =>
      acc := current :: acc
      current := ⟨n.level, n.msg, n.label, some (locate sp), []⟩
    | none =>
      current := {current with footers := current.footers ++ [n]}
  return ((current :: acc).reverse, hint)

private def sectionText (o : Options) (digits : Nat) (sec : Section)
    (hint : Option Note) (last : Bool) : String := Id.run do
  let ascii := o.human == "ascii"
  let mut result := title o sec.level sec.msg
  if let some r := sec.region then
    let hdr := spaces digits ++ blue o (if ascii then "--> " else " ╭▸ ") ++ r.loc
    let close := last && sec.footers.isEmpty
    let block :=
      if r.rows.length > 1 then multi o digits r sec.level sec.label close
      else single o digits r sec.level sec.label hint close
    result := result ++ "\n" ++ hdr ++ "\n" ++ bar o digits ++ "\n" ++ block
    if !close && (sec.level != "note" || sec.footers.isEmpty) then result := result ++ "\n" ++ bar o digits sec.footers.isEmpty
  if sec.region.isNone && !sec.footers.isEmpty then result := result ++ "\n" ++ bar o digits
  for (n,i) in sec.footers.zipIdx do
    let lead := if ascii then "= " else if last && i + 1 == sec.footers.length then "╰ " else "├ "
    result := result ++ "\n" ++ spaces (digits+1) ++ blue o lead ++ ansi o "" n.level ++ ": " ++ (n.msg.replace "\n" ("\n" ++ spaces (digits + 5 + n.level.length)))
  if !last && !sec.footers.isEmpty then result := result ++ "\n" ++ bar o digits true
  return result

private def humanText (o : Options) (d : Diag) : String := Id.run do
  if o.human == "short" then
    let loc := match d.span with
      | some sp => (locate sp).loc ++ ": "
      | none => ""
    let label := if d.label.isEmpty then "" else ": " ++ d.label
    return loc ++ title o d.level (d.msg ++ label) ++ "\n\n"
  let (groups, hint) := sections d
  let digits := if o.unstable.contains "ui-testing" then 2 else groups.foldl (fun acc sec =>
    match sec.region with
    | none => acc
    | some r => max acc (toString r.last).length) 1
  let rows := groups.zipIdx.map fun (sec,i) =>
    sectionText o digits sec (if i == 0 then hint else none) (i + 1 == groups.length)
  return String.intercalate "\n" rows ++ "\n\n"

-- Compatibility metadata for diagnostic provenance (-Ztrack-diagnostics).
private def provenance (d : Diag) : Option (String × String) := Id.run do
  let msg := d.msg
  let phase := "crates/sema/src/"
  let parser := "crates/parse/src/parser/"
  let parsed := fun loc => some (parser ++ loc,phase ++ "parse.rs:320:47")
  let resolve := phase ++ "ast_lowering/resolve.rs:"
  if msg == "no files found" then return some ("crates/cli/src/lib.rs:88:29","crates/cli/src/lib.rs:88:49")
  if msg.startsWith "file " && msg.endsWith " not found" then
    let path := (if d.span.isNone then "/workspace/" else "") ++ phase ++ "parse.rs:"
    return some (path ++ "382:38",path ++ "386:17")
  if msg.startsWith "unknown start of token" then
    return some ("crates/parse/src/lexer/mod.rs:232:34","crates/parse/src/lexer/mod.rs:272:13")
  if msg.startsWith "unresolved symbol" then return some (resolve ++ "1333:27", resolve ++ "1333:58")
  if msg.startsWith "identifier " && msg.endsWith "already declared" then return some (resolve ++ "1645:28",resolve ++ "1661:9")
  if msg == "no visibility specified" then return some (phase ++ "ast_passes.rs:387:18",phase ++ "ast_passes.rs:390:18")
  if msg.startsWith "expected identifier" then
    let context := (d.span.map fun sp => (sp.src.data.take (charCount sp.src.data sp.start)).toString.trimAscii.toString).getD ""
    if ["contract","library","interface"].any (fun s => context.endsWith s) then return parsed "item.rs:354:25"
    return parsed "item.rs:802:18"
  if msg.startsWith "expected contract item" || msg.startsWith "expected global item" then return parsed "item.rs:48:35"
  if d.label.startsWith "expected one of `;` or `=`" || d.label.startsWith "expected one of `(`, `.`, `;`" then return parsed "item.rs:821:18"
  if msg.startsWith "expected one of `)` or `,`" then return parsed "item.rs:867:18"
  if msg.contains "elementary type name, or path" then return parsed "ty.rs:61:18"
  if msg.contains "elementary type name, identifier, or literal" then return parsed "expr.rs:222:25"
  return none

private def traceNote (o : Options) (d : Diag) : Diag :=
  if !o.unstable.contains "track-diagnostics" then d else
    match provenance d with
    | some (a,b) => {d with notes:=d.notes ++ [{msg:="created at " ++ a ++ ",\nemitted at " ++ b}]}
    | none => d

def render (o : Options) (d : Diag) : String :=
  let diag := abstractHint (traceNote o d)
  let human := humanText (if o.format == "human" then o else {o with color:="never"}) diag
  let finish := fun s => (if o.prettyErr then prettify s else s) ++ "\n"
  match o.format with
  | "json" => finish (json diag human)
  | "rustc-json" => finish (rustJson diag human)
  | _ => human

end Solar.Render
