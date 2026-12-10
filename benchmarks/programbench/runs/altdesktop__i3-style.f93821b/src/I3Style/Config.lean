import I3Style.Types
import I3Style.ConfigSyntax
namespace I3Style.Config

open I3Style.Types I3Style.ConfigSyntax

private abbrev Table := List (String × String)

-- Last declaration wins, but overwriting doesn't change serialization order.
private def put (k v : String) : Table → Table
  | [] => [(k, v)]
  | p :: ps => if p.1 == k then (k, v) :: ps else p :: put k v ps

private def lookup (rows : Table) (k : String) : Option String :=
  (rows.find? (fun p => p.1 == k)).map Prod.snd

private def remaining (rows : Table) (k : String) : Table :=
  rows.filter (fun p => p.1 != k)

private def bom : String := String.singleton (Char.ofNat 0xfeff)

private def unmarked (s : String) : String :=
  if s.startsWith bom then (s.drop 1).toString else s

private def validRows (ok : String → Bool) (rows : Table) : Table :=
  rows.foldl (fun acc (name, v) =>
    let k := name.toLower
    if ok k && !v.trimAscii.isEmpty && !v.contains '\n' && !v.contains '\r' &&
        !v.endsWith "\\" then put k v.trimAsciiStart.toString acc else acc) []

private def renderRows (rows : Table) (indent nl : String) : String :=
  String.join (rows.map fun (k, v) => indent ++ k ++ " " ++ v ++ nl)

private def colorsBlock (rows : Table) (base nl : String) : String :=
  base ++ "  colors {" ++ nl ++ renderRows rows (base ++ "    ") nl ++ base ++ "  }" ++ nl

private def edited (rows : Table) (f : Args) (e : Entry) (inlineClose : Bool) : String :=
  match lookup rows f.key with
  | none => e.line.whole
  | some v =>
    -- A gap before an inline note or structural close belongs to that suffix.
    let val := if f.comment.isEmpty && !inlineClose then v else v.trimAsciiEnd.toString
    if val == f.value then e.line.whole
    else f.lead ++ val ++ f.comment ++ e.line.eol

private def atClose (e : Entry) (addition indent nl : String) : String :=
  if addition.isEmpty then e.line.whole
  else if e.midLine then
    nl ++ addition ++ indent ++ e.line.code.trimAsciiStart.toString ++ e.line.eol
  else addition ++ e.line.whole

private def atEol (s nl : String) : String :=
  if s.isEmpty || s.endsWith "\n" then s else s ++ nl

private def render (config : String) (clients bars : Table) : String := Id.run do
  let p := parse config
  -- A truncated block has no safe insertion point for root directives.
  if p.scope != .root then return config
  let nl := (p.entries.find? (fun e => !e.line.eol.isEmpty)).map (fun e => e.line.eol) |>.getD "\n"
  let mut out : Array String := #[]
  let mut missingClients := clients
  let mut sawBar := false
  let mut barIndent := ""
  let mut sawColors := false
  let mut colorsIndent := ""
  let mut fieldIndent : Option String := none
  let mut missingColors := bars
  for e in p.entries do
    let nearNL := if e.line.eol.isEmpty then nl else e.line.eol
    let mut s := e.line.whole
    match e.tag with
    | .enterBar =>
      sawBar := true
      barIndent := e.indent
      sawColors := false
    | .enterColors =>
      sawColors := true
      colorsIndent := if e.midLine then barIndent ++ "  " else e.indent
      fieldIndent := none
      missingColors := bars
    | .client f =>
      missingClients := remaining missingClients f.key
      s := edited clients f e false
    | .color f =>
      if fieldIndent.isNone && !e.midLine then fieldIndent := some e.indent
      missingColors := remaining missingColors f.key
      s := edited bars f e (e.moreOnLine && missingColors.isEmpty)
    | .leaveColors =>
      let extra := renderRows missingColors (fieldIndent.getD (colorsIndent ++ "  ")) nearNL
      s := atClose e extra colorsIndent nearNL
    | .leaveBar =>
      if !sawColors && !bars.isEmpty then
        s := atClose e (colorsBlock bars barIndent nearNL) barIndent nearNL
    | _ => pure ()
    out := out.push s
  let mut result := String.join out.toList
  let last := p.entries.back?.map (fun e => e.line.code) |>.getD ""
  if !sawBar && !bars.isEmpty then
    let sep := if last.trimAscii.isEmpty then "" else nl
    result := atEol result nl ++ sep ++ "bar {" ++ nl ++ colorsBlock bars "" nl ++ "}" ++ nl
  else if !missingClients.isEmpty && last.endsWith "\\" && !last.trimAsciiStart.startsWith "#" then
    result := atEol result nl ++ nl
  if !missingClients.isEmpty then result := atEol result nl ++ renderRows missingClients "" nl
  return result

/-- Merge the supplied window and bar colors into the config. Existing directives
    stay at their original sites; only missing directives/blocks are inserted. -/
def applyTheme (t : I3Style.Types.Theme) (config : String) : String :=
  let clients := validRows clientKey t.client
  let bars := validRows barKey t.bar
  if clients.isEmpty && bars.isEmpty then config
  else if config.startsWith bom then bom ++ render (unmarked config) clients bars
  else render config clients bars

private def substitute (vars : Table) (w : String) : String :=
  if w.startsWith ("$" ++ "{") then
    match (w.drop 2).toString.splitOn "}" with
    | name :: s :: ss => match lookup vars ("$" ++ name) with
      | some v => v ++ "}".intercalate (s :: ss)
      | none => w
    | _ => w
  else (lookup vars w).getD w

private def expand (vars : Table) (v : String) : String :=
  if vars.isEmpty || !v.contains '$' then v else
    let (ts, ws) := lex v
    let chunks := ts.map fun t =>
      let w := t.word
      let q := if w.startsWith "\"" then "\"" else if w.startsWith "'" then "'" else ""
      if !q.isEmpty && w.length ≥ 2 && w.endsWith q then
        t.gap ++ q ++ substitute vars ((w.drop 1).dropEnd 1).toString ++ q
      else t.gap ++ substitute vars w
    String.join chunks ++ ws

/-- Extract active, configured color arguments (not defaults or commented examples).
    The theme has one bar palette: later occurrences override earlier ones per key.
    Expand known set variables once, using the fallback for X-resource definitions. -/
def extract (config : String) : I3Style.Types.Theme := Id.run do
  let p := parse (unmarked config)
  let vars := p.entries.foldl (fun m e => match e.tag with
    | .varDef k v => put k v m
    | _ => m) []
  let mut theme : Theme := {}
  for e in p.entries do
    match e.tag with
    | .client f =>
      if !f.value.isEmpty then theme := { theme with client := put f.key (expand vars f.value) theme.client }
    | .color f =>
      if !f.value.isEmpty then theme := { theme with bar := put f.key (expand vars f.value) theme.bar }
    | _ => pure ()
  return theme

end I3Style.Config
