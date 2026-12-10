import Std.Data.TreeMap.Basic
namespace I3Style.ConfigSyntax

/-- A logical line, with its original (possibly continued) spelling and terminator. -/
structure Line where
  raw : String
  code : String
  eol : String
  deriving Inhabited

def Line.whole (l : Line) : String := l.raw ++ l.eol

private def physical : List String → List Line
  | [] => []
  | [s] => if s.isEmpty then [] else [⟨s, s, ""⟩]
  | s :: p :: ps =>
    let cr := s.endsWith "\r"
    let body := if cr then (s.dropEnd 1).toString else s
    ⟨body, body, if cr then "\r\n" else "\n"⟩ :: physical (p :: ps)

private def logical (raw code : String) : List Line → List Line
  | [] => []
  | l :: ls =>
    let r := raw ++ l.raw
    let c := code ++ l.code
    if !ls.isEmpty && c.endsWith "\\" && !c.trimAsciiStart.startsWith "#" then
      logical (r ++ l.eol) (c.dropEnd 1).toString ls
    else ⟨r, c, l.eol⟩ :: logical "" "" ls

/-- Keep the whitespace before each word. A quoted or escaped brace is not syntax. -/
structure Token where
  gap : String
  word : String
  deriving Inhabited

private def white (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

private def scan (gap word : String) (quote : Option Char) (esc : Bool) (acc : List Token) :
    List Char → List Token × String
  | [] =>
    if word.isEmpty then (acc.reverse, gap) else ((⟨gap, word⟩ :: acc).reverse, "")
  | c :: cs =>
    if esc then scan gap (word.push c) quote false acc cs
    else if c == '\\' then scan gap (word.push c) quote true acc cs
    else if let some q := quote then
      scan gap (word.push c) (if c == q then none else quote) false acc cs
    else if c == '"' || c == '\'' then scan gap (word.push c) (some c) false acc cs
    else if c == '{' && word.endsWith "$" then scan gap (word.push c) (some '}') false acc cs
    else if white c then
      if word.isEmpty then scan (gap.push c) "" none false acc cs
      else scan (String.singleton c) "" none false (⟨gap, word⟩ :: acc) cs
    else if c == '{' || c == '}' then
      let acc' := if word.isEmpty then acc else ⟨gap, word⟩ :: acc
      let before := if word.isEmpty then gap else ""
      scan "" "" none false (⟨before, String.singleton c⟩ :: acc') cs
    else scan gap (word.push c) none false acc cs

def lex (s : String) : List Token × String := scan "" "" none false [] s.toList

def spell (ts : List Token) : String := String.join (ts.map fun t => t.gap ++ t.word)

private def hex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def note (t : Token) : Bool :=
  if !t.word.startsWith "#" then false else
    let digits := (t.word.drop 1).toString
    !([3, 4, 6, 8].contains digits.length && digits.toList.all hex)

/-- Full-line hashes always start comments. On argument lines, also retain a
    non-color hash token and the rest of the line as an opaque comment suffix. -/
private def parts (l : Line) : List Token × String × String :=
  let (ts, ws) := lex l.code
  if ts.head?.any (fun t => t.word.startsWith "#") then ([], "", l.code) else
    let core := ts.takeWhile (fun t => !note t)
    let rest := ts.drop core.length
    if rest.isEmpty then (core, ws, "") else (core, "", spell rest ++ ws)

structure Args where
  key : String
  lead : String
  value : String
  comment : String
  deriving Inhabited

private def args (name : Token) (rest : List Token) (ws comment : String) : Args :=
  match rest with
  | [] => ⟨name.word.toLower, name.gap ++ name.word ++ " ", "", comment⟩
  | a :: as => ⟨name.word.toLower, name.gap ++ name.word ++ a.gap,
                 a.word ++ spell as ++ ws, comment⟩

def clientKey (s : String) : Bool :=
  s.startsWith "client." && s.length > 7 &&
    (s.drop 7).toString.toList.all (fun c => c.isAlphanum || c == '_')

def barKey (s : String) : Bool :=
  ["separator", "background", "statusline", "focused_separator", "focused_background",
   "focused_statusline", "focused_workspace", "active_workspace", "inactive_workspace",
   "urgent_workspace", "binding_mode"].contains s

inductive Tag where
  | other | enterBar | leaveBar | enterColors | leaveColors
  | client (field : Args) | color (field : Args)
  | varDef (name value : String)
  deriving Inhabited

inductive Scope where
  | root | mode | bar | colors
  deriving Inhabited, BEq

structure Entry where
  line : Line
  tag : Tag
  indent : String
  midLine : Bool
  moreOnLine : Bool
  deriving Inhabited

private def classify (sc : Scope) (ts : List Token) (ws comment : String) : Scope × Tag :=
  match ts with
  | [] => (sc, .other)
  | k :: rest => Id.run do
    let key := k.word.toLower
    if key == "}" then
      return match sc with
        | .colors => (.bar, .leaveColors)
        | .bar => (.root, .leaveBar)
        | .mode | .root => (.root, .other)
    if rest.head?.any (fun t => t.word == "{") then
      if sc == .root && key == "bar" then return (.bar, .enterBar)
      if sc == .bar && key == "colors" then return (.colors, .enterColors)
    if sc == .root then
      if key == "mode" && rest.any (fun t => t.word == "{") then return (.mode, .other)
      if clientKey key then return (sc, .client (args k rest ws comment))
      if let name :: vals := rest then
        if name.word.startsWith "$" then
          let vals := if key == "set_from_resource" then vals.drop 1 else vals
          if (key == "set" || key == "set_from_resource") && !vals.isEmpty then
            return (sc, .varDef name.word (args name vals "" "").value.trimAsciiEnd.toString)
    if sc == .colors && barKey key then return (sc, .color (args k rest ws comment))
    return (sc, .other)

/-- Split off only structural closes: do not count punctuation in exec,
    bindsym or status_command payloads on ordinary directive lines. -/
private def closingPieces (ts : List Token) : List (List Token) :=
  let closes := ts.reverse.takeWhile (fun t => t.word == "}")
  let body := ts.take (ts.length - closes.length)
  (if body.isEmpty then [] else [body]) ++ closes.reverse.map (fun t => [t])

private def groups (sc : Scope) (inside : Bool) : List Token → List (List Token)
  | [] => []
  | a :: b :: rest =>
    if ((sc == .root && a.word.toLower == "bar") || (sc == .bar && a.word.toLower == "colors"))
        && b.word == "{" && !rest.head?.any (fun t => t.word.startsWith "#") then
      let next := if sc == .root then Scope.bar else Scope.colors
      [a, b] :: groups next true rest
    else if inside || a.word == "}" || (sc == .colors && barKey a.word.toLower) ||
            (sc == .root && a.word.toLower == "mode" && rest.any (fun t => t.word == "{")) then
      closingPieces (a :: b :: rest)
    else [a :: b :: rest]
  | [a] => [[a]]

-- Count logical characters but keep the physical continuation bytes in the slice.
private def cutRaw (n : Nat) (rev : List Char) (cs : List Char) : String × List Char :=
  match n with
  | 0 => (String.ofList rev.reverse, cs)
  | k + 1 => match cs with
    | [] => (String.ofList rev.reverse, [])
    | '\\' :: '\r' :: '\n' :: rest => cutRaw (k + 1) ('\n' :: '\r' :: '\\' :: rev) rest
    | '\\' :: '\n' :: rest => cutRaw (k + 1) ('\n' :: '\\' :: rev) rest
    | c :: rest => cutRaw k (c :: rev) rest
termination_by structural cs

private def segmented (l : Line) (sc : Scope) : List Line :=
  let (ts, ws, comment) := parts l
  let rec pack (raw : List Char) : List (List Token) → List Line
    | [] => []
    | [g] => [⟨String.ofList raw, spell g ++ ws ++ comment, l.eol⟩]
    | g :: h :: gs =>
      let s := spell g
      let (r, left) := cutRaw s.length [] raw
      ⟨r, s, ""⟩ :: pack left (h :: gs)
  match groups sc false ts with
  | g :: h :: gs => pack l.raw.toList (g :: h :: gs)
  | _ => [l]

structure Parsed where
  scope : Scope := .root
  entries : Array Entry := #[]

private def record (p : Parsed) (mid : Bool) : List Line → Parsed
  | [] => p
  | l :: rest =>
    let (ts, ws, comment) := parts l
    let (next, tag) := classify p.scope ts ws comment
    let entry : Entry := ⟨l, tag, ts.head?.map Token.gap |>.getD "", mid, !rest.isEmpty⟩
    record ⟨next, p.entries.push entry⟩ true rest

def parse (s : String) : Parsed :=
  (logical "" "" (physical (s.splitOn "\n"))).foldl
    (fun p l => record p false (segmented l p.scope)) {}

end I3Style.ConfigSyntax
