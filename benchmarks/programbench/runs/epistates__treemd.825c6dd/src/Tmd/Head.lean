import Std
import Tmd.Types
import Tmd.Unicode
namespace Tmd.Head
open Tmd.Types

private abbrev Chars := List Char

private def sp (c : Char) : Bool := c == ' ' || c == '\t'

private def white (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 || n == 0x1680 ||
  (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 || n == 0x202f ||
  n == 0x205f || n == 0x3000

private def trimText (s : String) : String :=
  String.ofList (((s.toList.dropWhile white).reverse.dropWhile white).reverse)

private def asciiPunct (c : Char) : Bool :=
  let n := c.toNat
  (33 ≤ n && n ≤ 47) || (58 ≤ n && n ≤ 64) || (91 ≤ n && n ≤ 96) || (123 ≤ n && n ≤ 126)

private def inRange (n a b : Nat) : Bool := a ≤ n && n ≤ b

private def punct (c : Char) : Bool :=
  let n := c.toNat
  asciiPunct c || inRange n 0x200b 0x206f || inRange n 0x3001 0x303f ||
  inRange n 0xff01 0xff0f || inRange n 0xff1a 0xff20 || inRange n 0xff3b 0xff40 ||
  inRange n 0xff5b 0xff65

private abbrev lowerText := Unicode.lower
def slug := Unicode.slug

private def keyOf (s : String) : String :=
  lowerText (String.intercalate " " ((s.splitToList white).filter (· != "")))

private def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat) else
  let n := c.toLower.toNat
  if inRange n 97 102 then some (n - 87) else none

private def numericEntity (digits : Chars) (hex : Bool) : Option String := do
  if digits.isEmpty then none else
  let n ← digits.foldlM (init := 0) fun val c => do
    let x ← hexDigit c
    if !hex && x ≥ 10 then none else some (val * (if hex then 16 else 10) + x)
  let c := if n == 0 || n > 0x10ffff || inRange n 0xd800 0xdfff then '�' else Char.ofNat n
  return String.singleton c

private def namedEntity (s : String) : Option String :=
  match s with
  | "amp" | "AMP" => some "&"
  | "lt" | "LT" => some "<"
  | "gt" | "GT" => some ">"
  | "quot" | "QUOT" => some "\""
  | "apos" => some "'"
  | "nbsp" => some (String.singleton (Char.ofNat 160))
  | "ensp" => some (String.singleton (Char.ofNat 0x2002))
  | "emsp" => some (String.singleton (Char.ofNat 0x2003))
  | "copy" | "COPY" => some "©"
  | "reg" | "REG" => some "®"
  | "trade" => some "™"
  | "ndash" => some "–"
  | "mdash" => some "—"
  | "hellip" => some "…"
  | "laquo" => some "«"
  | "raquo" => some "»"
  | "ldquo" => some "“"
  | "rdquo" => some "”"
  | "lsquo" => some "‘"
  | "rsquo" => some "’"
  | "middot" => some "·"
  | "bull" => some "•"
  | "eacute" => some "é"
  | "Eacute" => some "É"
  | "ouml" => some "ö"
  | "auml" => some "ä"
  | "uuml" => some "ü"
  | "szlig" => some "ß"
  | "times" => some "×"
  | "plusmn" => some "±"
  | "cent" => some "¢"
  | "pound" => some "£"
  | "euro" => some "€"
  | _ => none

private def entity (cs : Chars) : Option (String × Chars) := do
  let key := (cs.take 32).takeWhile (fun c => c.isAlphanum || c == '#')
  let ';' :: tail := cs.drop key.length | none
  let val ← match key with
    | '#' :: 'x' :: ds | '#' :: 'X' :: ds => numericEntity ds true
    | '#' :: ds => numericEntity ds false
    | _ => namedEntity (String.ofList key)
  return (val, tail)

private def groupAux (l r : Char) : Chars → Nat → Chars → Option (Chars × Chars)
  | [], _, _ => none
  | '\\' :: c :: cs, d, acc => groupAux l r cs d (c :: '\\' :: acc)
  | c :: cs, d, acc =>
    if c == r then
      if d == 0 then some (acc.reverse, cs) else groupAux l r cs (d-1) (c :: acc)
    else groupAux l r cs (if c == l then d+1 else d) (c :: acc)

private def group (l r : Char) (cs : Chars) := groupAux l r cs 0 []

private def afterRun (c : Char) (len : Nat) : Chars → Nat → Option Chars
  | [], k => if k == len then some [] else none
  | a :: as, k =>
    if a == c then afterRun c len as (k+1)
    else if k == len then some (a :: as) else afterRun c len as 0

private def link (refs : List String) (cs : Chars) : Option (Chars × Chars) := do
  let (label, tail) ← group '[' ']' cs
  let key := keyOf (String.ofList label)
  let shortcut := if refs.contains key then some (label, tail) else none
  match tail with
  | '(' :: args =>
    match group '(' ')' args with
    | some (_, rest) => return (label, rest)
    | none => shortcut
  | '[' :: ids =>
    match group '[' ']' ids with
    | some (i, rest) =>
      if refs.contains (if i.isEmpty then key else keyOf (String.ofList i)) then return (label, rest)
      else shortcut
    | _ => shortcut
  | _ => shortcut

private def angle (cs : Chars) : Option (String × Chars) := do
  let chunk := cs.takeWhile (· != '>')
  let '>' :: rest := cs.drop chunk.length | none
  let s := String.ofList chunk
  let tag := if s.startsWith "/" then (s.drop 1).toString else s
  let name := tag.toList.takeWhile (fun c => c.isAlphanum || c == '-')
  let nameRest := tag.toList.drop name.length
  if s.startsWith "!" || s.startsWith "?" then return ("", rest)
  if (name.head?.any Char.isAlpha) &&
      (nameRest.isEmpty || nameRest.head?.any white || nameRest == ['/']) then
    return ("", rest)
  if !(chunk.any (fun c => white c || c == '<')) &&
      ((name.head?.any Char.isAlpha && s.contains ':') || s.contains '@') then
    return (s, rest)
  none

private inductive Piece where
  | lit (s : String)
  | delim (c : Char) (len : Nat) (canOpen canClose : Bool)

private def Piece.asText : Piece → String
  | .lit s => s
  | .delim c n .. => rep n c

-- Match closing delimiter runs to eligible openers. Crossing a matched pair
-- seals its interior: delimiters inside it can no longer open an outer pair.
private def matchOpen (c : Char) (k : Nat) (openToo : Bool) :
    List Piece → Option (List Piece × Nat)
  | [] => none
  | t :: ts => Id.run do
    if let .delim a n true cl := t then
      if a == c && (if c == '~' then n == k && k ≤ 2 else
        !( (cl || openToo) && (n+k)%3 == 0 && (n%3 != 0 || k%3 != 0))) then
        let used := min n k
        return some ((if n == used then ts else Piece.delim a (n-used) true cl :: ts), used)
    return (matchOpen c k openToo ts).map fun (rest, used) => (.lit t.asText :: rest, used)

private def closeRun (c : Char) (canOpen : Bool) : Nat → Nat → List Piece → List Piece
  | 0, k, acc => if k == 0 then acc else .delim c k canOpen true :: acc
  | n+1, k, acc => if k == 0 then acc else
    match matchOpen c k canOpen acc with
    | none => .delim c k canOpen true :: acc
    | some (ts, used) => closeRun c canOpen n (k-used) ts

private def renderPieces (xs : List Piece) : String :=
  let donePieces := xs.foldl (init := []) fun acc t =>
    match t with
    | .delim c k op true => closeRun c op k k acc
    | _ => t :: acc
  String.join (donePieces.reverse.map Piece.asText)

private def inlineSpecial (c : Char) : Bool :=
  c == '\\' || c == '`' || c == '*' || c == '_' || c == '~' || c == '&' ||
  c == '<' || c == '!' || c == '[' || c == '\n'

private def inlinePieces (refs : List String) : Nat → Char → Chars → List Piece
  | 0, _, cs => [.lit (String.ofList cs)]
  | _+1, _, [] => []
  | n+1, prev, c :: cs => Id.run do
    let more := inlinePieces refs n
    if c == '\\' then
      if let d :: tail := cs then
        if asciiPunct d then return .lit (String.singleton d) :: more d tail
        if d == '\n' then return more d tail
    if c == '`' then
      let k := 1 + (cs.takeWhile (· == c)).length
      let tail := cs.drop (k-1)
      if let some rest := afterRun c k tail 0 then return more c rest
      return .lit (rep k c) :: more c tail
    if c == '*' || c == '_' || c == '~' then
      let k := 1 + (cs.takeWhile (· == c)).length
      let tail := cs.drop (k-1)
      let nxt := tail.head?.getD ' '
      let lf := !white nxt && (!punct nxt || white prev || punct prev)
      let rt := !white prev && (!punct prev || white nxt || punct nxt)
      let op := lf && (c != '_' || !rt || punct prev)
      let cl := rt && (c != '_' || !lf || punct nxt)
      return .delim c k op cl :: more c tail
    if c == '&' then
      if let some (s, tail) := entity cs then return .lit s :: more ';' tail
    if c == '<' then
      if let some (s, tail) := angle cs then return .lit s :: more '>' tail
    if c == '[' || (c == '!' && cs.head? == some '[') then
      let labelStart := if c == '[' then cs else cs.drop 1
      if let some (label, tail) := link refs labelStart then
        let footnote := c == '[' && label.head? == some '^' && refs.contains (keyOf (String.ofList label))
        let s := if footnote then "" else renderPieces (more '[' label)
        return .lit s :: more ']' tail
    if c == '\n' then return more c cs
    let run := cs.takeWhile (fun d => !inlineSpecial d)
    return .lit (String.ofList (c :: run)) :: more (run.getLast?.getD c) (cs.drop run.length)

private def inlineTitle (refs : List String) (s : String) : String :=
  let cs := s.toList
  trimText (renderPieces (inlinePieces refs (cs.length + 1) ' ' cs))

private structure Line where
  text : String
  exact : String
  stop : Nat
  deriving Inhabited

-- Retain *both* the parseable line and its physical terminator. In particular
-- an unterminated last line does not gain a newline when a section is sliced.
private def linesOf (s : String) : Array Line := Id.run do
  let sz := s.utf8ByteSize
  let mut a := #[]
  let mut pos := 0
  for ln in s.splitOn "\n" do
    let e := pos + ln.utf8ByteSize
    let nl := e < sz
    let exact := if nl then ln ++ "\n" else ln
    let line := if ln.endsWith "\r" then (ln.dropEnd 1).toString else ln
    pos := if nl then e+1 else e
    a := a.push ⟨line, exact, pos⟩
  return a

private def pieceOf (ls : Array Line) (a b : Nat) : String :=
  String.join ((ls.extract a b).toList.map Line.exact)

private def indentCols (cs : Chars) : Nat :=
  cs.foldl (init := 0) fun n c => if c == '\t' then n + (4 - n % 4) else n+1

-- Width of an explicit list marker (not including following whitespace).
private def markerWidth (cs : Chars) : Nat :=
  match cs with
  | ('-' :: c :: _) | ('+' :: c :: _) | ('*' :: c :: _) => if sp c then 1 else 0
  | _ =>
    let k := (cs.takeWhile Char.isDigit).length
    if k == 0 || k > 9 then 0 else
    match cs.drop k with
    | '.' :: c :: _ | ')' :: c :: _ => if sp c then k+1 else 0
    | _ => 0

private structure View where
  core : String
  indent : Nat := 0
  quotes : Nat := 0
  pad : Nat := 0
  item : Bool := false
  shifted : Bool := false
  deriving Inhabited

-- Consume container prefixes before checking for a heading or fence. The
-- carried list padding lets continuation lines remain in the same list item.
private def viewAux (qCarry padCarry : Nat) :
    Nat → Chars → Nat → Nat → Bool → Bool → View
  | 0, cs, q, pad, item, shifted => ⟨String.ofList cs, 0, q, pad, item, shifted⟩
  | n+1, cs, q, pad, item, shifted =>
    let ws := cs.takeWhile sp
    let rest := cs.drop ws.length
    let width := indentCols ws
    let credit := if !item && pad == 0 && q == qCarry && width ≥ padCarry then padCarry else 0
    let extra := width-credit
    let pad := pad+credit
    let shifted := shifted || !ws.isEmpty
    let v := fun _ : Unit => (⟨String.ofList rest, extra, q, pad, item, shifted⟩ : View)
    if extra > 3 then v () else
    match rest with
    | '>' :: tail =>
      let body := if tail.head?.any sp then tail.drop 1 else tail
      viewAux qCarry padCarry n body (q+1) pad item true
    | _ =>
      let k := markerWidth rest
      if k == 0 then v () else
      let tail := rest.drop k
      let sep := tail.takeWhile sp
      let big := indentCols sep > 4
      let nSep := if big then 1 else sep.length
      let wSep := if big then 1 else indentCols sep
      viewAux qCarry padCarry n (tail.drop nSep) q (pad+extra+k+wSep) true true

private def mkView (line : String) (qCarry padCarry : Nat) : View :=
  let cs := line.toList
  viewAux qCarry padCarry (cs.length+1) cs 0 0 false false

private def dropAttrs (s : String) : String := Id.run do
  if !s.endsWith "}" then return s
  let attr :: rest := (s.splitOn "{").reverse | return s
  if rest.isEmpty then return s
  if attr.dropEnd 1 |>.contains '}' then return s
  return trimText (String.intercalate "{" rest.reverse)

private def atx (s : String) : Option (Nat × String) := do
  if !s.startsWith "#" then none else
  let cs := s.toList
  let k := (cs.takeWhile (· == '#')).length
  if k == 0 || k > 6 then none else
  let tail := cs.drop k
  if !(tail.isEmpty || tail.head?.any sp) then none else
  let rev := (dropAttrs (String.ofList tail |>.trimAsciiEnd.toString)).toList.reverse.dropWhile sp
  let stem := rev.dropWhile (· == '#')
  let closed := rev.head? == some '#' && stem.head?.any sp
  return (k, trimText (String.ofList (if closed then stem.reverse else rev.reverse)))

private def underline (s : String) : Option Nat :=
  let cs := (s.trimAsciiEnd.toString).toList
  match cs with
  | '=' :: xs => if xs.all (· == '=') then some 1 else none
  | '-' :: xs => if xs.all (· == '-') then some 2 else none
  | _ => none

private def thematic (s : String) : Bool :=
  let cs := s.toList.filter (fun c => !sp c)
  match cs with
  | c :: _ => (c == '*' || c == '-' || c == '_') && cs.length ≥ 3 && cs.all (· == c)
  | _ => false

private def tableBar (s : String) : Bool :=
  let cs := s.toList
  cs.contains '|' && cs.contains '-' && cs.all (fun c => sp c || c == '|' || c == '-' || c == ':')

private def refKey (s : String) : Option String := do
  let '[' :: cs := s.toList | none
  let (label, ':' :: _) ← group '[' ']' cs | none
  if label.isEmpty then none else return keyOf (String.ofList label)

private inductive Hide where
  | fence (c : Char) (len : Nat)
  | untilText (term : String)
  | untilBlank

private structure Block where
  why : Hide
  quotes : Nat
  pad : Nat

private def startFence (v : View) : Option Hide := do
  if v.indent > 3 then none else
  let c :: cs := v.core.toList | none
  if c != '`' && c != '~' then none else
  let rest := cs.dropWhile (· == c)
  let k := 1 + cs.length - rest.length
  if k < 3 || (c == '`' && rest.contains '`') then none else return .fence c k

private def closesFence (v : View) (c : Char) (len : Nat) : Bool :=
  let cs := (v.core.trimAsciiEnd.toString).toList
  v.indent ≤ 3 && !v.item && cs.length ≥ len && cs.all (· == c)

private def htmlBlock (v : View) (inPara : Bool) : Option Hide := Id.run do
  if v.indent > 3 || !v.core.startsWith "<" then return none
  let s := lowerText v.core
  if s.startsWith "<!--" then return some (.untilText "-->")
  if s.startsWith "<![cdata[" then return some (.untilText "]]>")
  if s.startsWith "<?" then return some (.untilText "?>")
  if s.startsWith "<!" then return some (.untilText ">")
  let endTag := s.startsWith "</"
  let cs := s.toList.drop (if endTag then 2 else 1)
  let name := cs.takeWhile (fun c => c.isAlphanum || c == '-')
  if name.isEmpty then return none
  let rest := cs.drop name.length
  if !(rest.isEmpty || rest.head?.any sp || rest.head? == some '>' || rest.take 2 == ['/', '>']) then
    return none
  let tag := String.ofList name
  if !endTag && ["script", "style", "pre", "textarea"].contains tag then
    return some (.untilText ("</" ++ tag ++ ">"))
  if ["div", "p", "blockquote", "hr", "h1", "h2", "h3", "h4", "h5", "h6", "table", "tr",
      "th", "td", "tbody", "thead", "ul", "ol", "li", "html", "body", "head", "script",
      "main", "header", "footer", "aside", "nav", "section", "article", "details", "summary",
      "figure", "form", "pre", "dl", "dt", "dd", "address", "fieldset"].contains tag then
    return some .untilBlank
  if !inPara then
    if let some ("", tail) := angle (s.toList.drop 1) then
      if tail.all sp then return some .untilBlank
  return none

private structure Mark where
  level : Nat
  markup : String
  first : Nat
  past : Nat
  shifted : Bool
  cutsOwn : Bool
  deriving Inhabited

private structure Paragraph where
  revLines : List String
  first : Nat
  quotes : Nat
  pad : Nat
  shifted : Bool

private def ownBoundary (s : String) : Bool :=
  let cs := s.toList.dropWhile sp
  let k := (cs.takeWhile (· == '#')).length
  0 < k && k ≤ 6 && (cs.drop k).head?.any sp

private def samePara (p : Paragraph) (v : View) : Bool :=
  !v.item && p.quotes == v.quotes && p.pad == v.pad

-- One pass over physical lines. Record mark ranges first so forward reference
-- definitions can still be used when extracting inline titles.
private def marksOf (ls : Array Line) : Array Mark × List String := Id.run do
  let mut marks := #[]
  let mut refs := []
  let mut para : Option Paragraph := none
  let mut hiddenBlock : Option Block := none
  let mut qCarry := 0
  let mut padCarry := 0
  let mut tableScope : Option (Nat × Nat) := none
  let mut lastMeta := 0
  for i in [:ls.size] do
    let t := ls[i]!.text.trimAsciiEnd.toString
    if t == "---" || t == "..." then lastMeta := i
  let mut metadata := ""
  for i in [:ls.size] do
    let ln := ls[i]!.text
    if metadata != "" then
      if strip ln == metadata || (metadata == "---" && strip ln == "...") then metadata := ""
      continue
    if hiddenBlock.isNone && para.isNone && ln.trimAsciiEnd == "---".toSlice then
      if i < lastMeta then
        metadata := "---"
        continue
    let v := mkView ln qCarry padCarry
    if let some block := hiddenBlock then
      let escaped := v.quotes < block.quotes || (block.pad > 0 && !v.core.isEmpty &&
        (v.pad < block.pad || (v.item && v.pad == block.pad)))
      if !escaped then
        match block.why with
        | .fence c k =>
          if block.quotes == v.quotes && block.pad == v.pad && closesFence v c k then hiddenBlock := none
        | .untilText term =>
          if (lowerText ln).contains term then hiddenBlock := none
        | .untilBlank => if ln.trimAscii.isEmpty || (v.quotes == block.quotes && v.core.isEmpty) then hiddenBlock := none
        continue
      hiddenBlock := none
    if !v.core.isEmpty || v.item then
      qCarry := v.quotes
      padCarry := v.pad
    if v.core.isEmpty then
      para := none
      tableScope := none
      continue
    if let some b := startFence v then
      hiddenBlock := some ⟨b, v.quotes, v.pad⟩
      para := none
      tableScope := none
      continue
    if let some b := htmlBlock v para.isSome then
      match b with
      | .untilText t => if !(lowerText ln).contains t then hiddenBlock := some ⟨b, v.quotes, v.pad⟩
      | _ => hiddenBlock := some ⟨b, v.quotes, v.pad⟩
      para := none
      tableScope := none
      continue
    if v.indent ≤ 3 then
      if let some (level, title) := atx v.core then
        marks := marks.push ⟨level, title, i, i+1, v.shifted, ownBoundary ln⟩
        para := none
        tableScope := none
        continue
      if let some level := underline v.core then
        if let some p := para then
          if samePara p v then
            let title := dropAttrs (trimText (String.intercalate "\n" p.revLines.reverse))
            marks := marks.push ⟨level, title, p.first, i+1, p.shifted, false⟩
            para := none
            continue
      if thematic v.core || v.core == "-" || v.core == "+" || v.core == "*" then
        para := none
        tableScope := none
        continue
      if let some k := refKey v.core then
        refs := k :: refs
        para := none
        tableScope := none
        continue
      if tableBar v.core && (para.any fun p => p.revLines.head?.any (·.contains '|')) then
        tableScope := some (v.quotes, v.pad)
        para := none
        continue
    if tableScope == some (v.quotes, v.pad) && !v.item && v.core.contains '|' then continue
    tableScope := none
    let core := v.core.trimAsciiEnd.toString
    if let some p := para then
      if samePara p v then
        para := some { p with revLines := core :: p.revLines }
        continue
    para := if v.indent > 3 then none else some ⟨[core], i, v.quotes, v.pad, v.shifted⟩
  return (marks, refs)

private structure Row where
  h : H
  jsonLine : Nat
  firstText : String
  deriving Inhabited

private def markerSkip (ls : Array Line) (m : Mark) : Nat :=
  let line := ls[m.first]!.text
  let core := (mkView line 0 0).core
  line.length - core.length

private def ownUntil (ls : Array Line) (start : Nat) : Nat := Id.run do
  let mut fenced := false
  for i in [start:ls.size] do
    let line := ls[i]!.text
    if line.trimAsciiStart.startsWith "```" then fenced := !fenced
    else if !fenced && ownBoundary line then return i
  return ls.size

private def rowsOf (src : String) (withSpan withOwn : Bool) : List Row := Id.run do
  let ls := linesOf src
  let (marks, refs) := marksOf ls
  let mut rows := []
  let mut later : List Mark := []
  for m in marks.toList.reverse do
    later := later.dropWhile (fun n => n.level > m.level)
    let last := (later.head?.map Mark.first).getD ls.size
    let pre := later.head?.map (fun next => (ls[next.first]!.text.take (markerSkip ls next)).toString) |>.getD ""
    let skip := markerSkip ls m
    let title := inlineTitle refs m.markup
    let line := ls[m.first]!
    let start := line.stop - line.exact.utf8ByteSize
    let qline := m.first+1+(if skip > 0 then 1 else 0)
    let h : H := {
      level := m.level, title, line := m.first+1,
      offset := if line.exact.endsWith "\n" then line.stop else start + (line.text.take skip).toString.utf8ByteSize,
      raw := if withSpan then ((pieceOf ls m.first last).drop skip).toString ++ pre else "",
      body := if !withSpan then "" else if !line.exact.endsWith "\n" then trimText ((line.exact.drop skip).toString) else trimText (pieceOf ls (m.first+1) last ++ pre),
      ownBody := if withOwn then trimText (pieceOf ls (m.first+1) (ownUntil ls (m.first+1))) else "",
      byteStart := start + (line.text.take skip).toString.utf8ByteSize,
      queryLine := qline }
    -- The document JSON reports the line after the heading, counting any
    -- prefix of a source line before the marker as a line of its own.
    rows := ⟨h, m.first+2+(if m.shifted then 1 else 0), line.text⟩ :: rows
    later := m :: later
  return rows

/-- The query projection keeps exact subtree slices, not document-JSON block bodies. -/
def scan (src : String) : List H := (rowsOf src true false).map Row.h

def outlineHeads (src : String) : List H := (rowsOf src false false).map Row.h

-- The heading levels are ranks, not depths: a level-4 heading immediately
-- after a level-1 heading is its child, without two synthetic ancestors.
private inductive Branch where
  | node (row : Row) (children : List Branch)

private def Branch.level : Branch → Nat
  | .node r _ => r.h.level

private def forest (rs : List Row) : List Branch :=
  rs.foldr (init := []) fun r trees =>
    let deeper := fun t : Branch => t.level > r.h.level
    .node r (trees.takeWhile deeper) :: trees.dropWhile deeper

private def label (h : H) := rep h.level '#' ++ " " ++ h.title

private def outline : Nat → String → List Branch → String
  | 0, _, _ => ""
  | n+1, indent, trees =>
    let size := trees.length
    String.join (trees.zipIdx.map fun (t, i) =>
      match t with
      | .node r kids =>
        let last := i+1 == size
        indent ++ (if last then "└──" else "├──") ++ label r.h ++ "\n" ++
        outline n (indent ++ (if last then "   " else "│  ")) kids)

private def depth : Nat → List Branch → Nat
  | 0, _ => 0
  | n+1, ts => ts.foldl (init := 0) fun d (.node _ kids) => max d (1 + depth n kids)

private def sectionJson (blocks : String → Nat → List J) : Nat → Branch → J
  | 0, _ => .null
  | n+1, .node r kids =>
    let h := r.h
    let anchor := slug h.title
    .obj [("id", .str anchor), ("level", .nat h.level), ("title", .str h.title),
          ("slug", .str anchor), ("position", .obj [("line", .nat r.jsonLine), ("offset", .nat h.offset)]),
          ("content", .obj [("raw", .str h.ownBody), ("blocks", .arr (blocks h.ownBody r.jsonLine))]),
          ("children", .arr (kids.map (sectionJson blocks n)))]

private def docJson (blocks : String → Nat → List J) (src : String) (rs : List Row) : J :=
  let ts := forest rs
  let words := ((src.splitToList white).filter (· != "")).length
  let metadataObj := J.obj [("source", .null), ("headingCount", .nat rs.length),
      ("maxDepth", .nat (depth 6 ts)), ("wordCount", .nat words)]
  .obj [("document", .obj [("metadata", metadataObj), ("sections", .arr (ts.map (sectionJson blocks 6)))])]

private def flatJson (rs : List Row) : J :=
  .arr (rs.map fun r => .obj [("level", .nat r.h.level), ("text", .str r.h.title)])

private def counts (rs : List Row) : String := Id.run do
  let mut out := "Heading counts:\n"
  for lv in [1:7] do
    let n := rs.countP (fun r => r.h.level == lv)
    if n != 0 then out := out ++ "  " ++ rep lv '#' ++ ": " ++ toString n ++ "\n"
  return out ++ "\nTotal: " ++ toString rs.length ++ "\n"

private def failure (s : String) : Out := { stderr := s ++ "\n", code := 1 }

private def sectionOut (src : String) (rs : List Row) (name : String) : Out :=
  let rows := rs.dropWhile (fun r => lowerText r.h.title != lowerText name)
  match rows with
  | [] => failure ("Section '" ++ name ++ "' not found")
  | r :: rest =>
    let key := label r.h
    match src.splitOn key with
    | _ :: afterFirst :: more =>
      let fromHere := key ++ String.intercalate key (afterFirst::more)
      let next := rest.find? (fun s => s.h.level <= r.h.level)
      let frag := next.map (fun s => ((fromHere.splitOn (label s.h)).head?).getD fromHere) |>.getD fromHere
      {stdout := trimText frag ++ "\n"}
    | _ => {}

private def matchesOpts (o : Opts) (h : H) : Bool :=
  if let some lv := o.level then lv == h.level
  else o.filter.all fun needle => (lowerText h.title).contains (lowerText needle)

/-- Noninteractive heading commands. The JSON block parser receives the
    section's own trimmed Markdown and the document-JSON line base. The
    filename is deliberately not projected into document metadata. -/
def run (blocks : String → Nat → List J) (o : Opts) (src : String) (source : Option String) : Out :=
  let _ := source
  let rs := rowsOf src false (!o.tree && !o.count && o.sect.isNone && o.output == "json")
  if o.count then { stdout := counts rs }
  else if o.tree then
    if o.output == "json" then { stdout := (flatJson rs).render true ++ "\n" }
    else { stdout := outline 6 "" (forest rs) }
  else if let some name := o.sect then sectionOut src rs name
  else if o.output == "tree" then failure "Use --tree for tree output"
  else if o.output == "json" then { stdout := (docJson blocks src rs).render true ++ "\n" }
  else { stdout := String.join (rs.filterMap fun r =>
    if matchesOpts o r.h then some (label r.h ++ "\n") else none) }

end Tmd.Head




