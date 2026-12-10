import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Io.BufferState
import LojitaCtx.Io.FsLib
import Richgo.Types
namespace Richgo.Config
open LojitaCtx.Posix LojitaCtx.Io Richgo.Types

private def trim (s : String) : String := s.trimAscii.toString

private inductive Cut where
  | comment | comma | colon
  deriving BEq

/-- Split only at an unquoted delimiter. When splitting a flow map/list on
commas, brackets belonging to an inner collection shield its separators. The
scanner leaves quotes and escapes intact until a *scalar* is decoded. -/
private def scan (kind : Cut) (cs : List Char) (quote : Option Char)
    (blank tokenStart : Bool) (depth : Nat) (rev : List Char) (out : List String) :
    List String :=
  match cs, quote with
  | [], _ => (String.ofList rev.reverse :: out).reverse
  | '\\' :: d :: tail, some '"' => scan kind tail quote false false depth (d :: '\\' :: rev) out
  | '\'' :: '\'' :: tail, some '\'' => scan kind tail quote false false depth ('\'' :: '\'' :: rev) out
  | c :: rest, some q =>
    scan kind rest (if c == q then none else quote) false false depth (c :: rev) out
  | c :: rest, none =>
    if kind == .comment && c == '#' && blank then [String.ofList rev.reverse]
    else if kind == .colon && c == ':' && depth == 0 then
      [String.ofList rev.reverse, String.ofList rest]
    else if kind == .comma && c == ',' && depth == 0 then
      scan kind rest none false true 0 [] (String.ofList rev.reverse :: out)
    else
      let q := if tokenStart && (c == '"' || c == '\'') then some c else none
      let flow := kind == .comma || depth != 0
      let opener := c == '[' || c == '{'
      let d := if opener && (flow || tokenStart) then depth + 1
               else if c == ']' || c == '}' then depth - 1 else depth
      let spaced := rest.head?.all Char.isWhitespace
      let start := (c == ':' && (flow || spaced)) || (c == ',' && flow) ||
        (tokenStart && (c.isWhitespace || opener || (c == '-' && spaced)))
      scan kind rest q c.isWhitespace start d (c :: rev) out
termination_by structural cs

private def pieces (kind : Cut) (s : String) : List String :=
  scan kind s.toList none true true 0 [] []

private def interior? (left right : Char) (s : String) : Option String := do
  let l :: rest := s.toList | none
  let r :: body := rest.reverse | none
  if l == left && r == right then some (String.ofList body.reverse) else none

private def hex? (c : Char) : Option Nat :=
  let n := c.toLower.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 97 + 10)
  else none

private def escapedHex (kind : Char) (digits : List Char) : List Char :=
  match digits.foldlM (fun n d => (hex? d).map (fun k => n * 16 + k)) 0 with
  | some n => [Char.ofNat n]
  | none => '\\' :: kind :: digits

private def unescapeDouble : List Char → List Char
  | '\\' :: 'x' :: a :: b :: rest =>
    escapedHex 'x' [a,b] ++ unescapeDouble rest
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    escapedHex 'u' [a,b,c,d] ++ unescapeDouble rest
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: h :: rest =>
    escapedHex 'U' [a,b,c,d,e,f,g,h] ++ unescapeDouble rest
  | '\\' :: c :: rest =>
    let replacement := match c with
      | '\\' | '"' | '/' | ' ' => [c]
      | 'n' => ['\n']
      | 't' => ['\t']
      | 'r' => ['\r']
      | '0' => [Char.ofNat 0]
      | 'a' => [Char.ofNat 7]
      | 'b' => [Char.ofNat 8]
      | 'v' => [Char.ofNat 11]
      | 'f' => [Char.ofNat 12]
      | 'e' => [Char.ofNat 27]
      | _ => ['\\', c]
    replacement ++ unescapeDouble rest
  | c :: rest => c :: unescapeDouble rest
  | [] => []

private def scalar (raw : String) : String :=
  let s := trim raw
  if let some body := interior? '\'' '\'' s then body.replace "''" "'"
  else if let some body := interior? '"' '"' s then String.ofList (unescapeDouble body.toList)
  else s

-- An absent/null property is not the same as an explicitly quoted empty string.
private def scalarValue? (rhs : String) : Option String :=
  if rhs.isEmpty || rhs == "~" || rhs.toLower == "null" ||
      rhs.startsWith "{" || rhs.startsWith "[" then none
  else some (scalar rhs)

private structure Line where
  indent : Nat
  body : String

private def line? (s : String) : Option Line :=
  let raw := (pieces .comment s).headD ""
  let body := trim raw
  if body.isEmpty || body == "---" || body == "..." then none
  else some ⟨(raw.toList.takeWhile Char.isWhitespace).length, body⟩

private structure Field where
  key : String
  rhs : String
  children : List Line := []

private def field? (s : String) : Option Field :=
  match pieces .colon s with
  | [key,rhs] => some {key := scalar key, rhs := trim rhs}
  | _ => none

private def item? (s : String) : Option String :=
  match s.toList with
  | ['-'] => some ""
  | '-' :: c :: rest => if c.isWhitespace then some (trim (String.ofList rest)) else none
  | _ => none

/-- Group one level of block mapping. A dash aligned with the mapping key
belongs to its value (YAML's indentationless block-sequence form). -/
private def blockMap (lines : List Line) : List Field := Id.run do
  let some first := lines.head? | return []
  let mut fields : List Field := []
  for line in lines do
    if line.indent == first.indent && (item? line.body).isNone then
      fields := ((field? line.body).getD ⟨"", "", []⟩) :: fields
    else if line.indent >= first.indent then
      if let f :: tail := fields then
        fields := {f with children := line :: f.children} :: tail
  return fields.reverse.map (fun f => {f with children := f.children.reverse})

private def flowMap? (rhs : String) : Option (List Field) := do
  let body ← interior? '{' '}' rhs
  return (pieces .comma body).filterMap field?

private def asMap (f : Field) : List Field :=
  if f.rhs.isEmpty then blockMap f.children else (flowMap? f.rhs).getD []

private def asList? (f : Field) : Option (List String) := do
  if f.rhs.isEmpty then
    let first :: _ := f.children | none
    let _ ← item? first.body
    return f.children.filterMap fun l =>
      if l.indent == first.indent then (item? l.body).map scalar else none
  else
    let body ← interior? '[' ']' f.rhs
    return ((pieces .comma body).filter (fun x => !(trim x).isEmpty)).map scalar

private def boolean? (s : String) : Option Bool :=
  match s.toLower with
  | "true" | "yes" | "on" | "y" => some true
  | "false" | "no" | "off" | "n" => some false
  | _ => none

private def signed (s : String) : Bool × String :=
  match s.toList with
  | '-' :: tail => (true, String.ofList tail)
  | '+' :: tail => (false, String.ofList tail)
  | _ => (false, s)

private def decimal? (s : String) : Option Float := do
  let (negative, unsigned) := signed s.toLower
  let (mant, power) ← match unsigned.splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m,e] => do
      let (neg, digits) := signed e
      let n ← digits.toNat?
      some (m, if neg then -(n : Int) else (n : Int))
    | _ => none
  let (digits, places) ← match mant.splitOn "." with
    | [w] => some (w, 0)
    | [w,f] => some (w ++ f, f.length)
    | _ => none
  let n ← digits.toNat?
  let exponent := power - (places : Int)
  let magnitude : Float := OfScientific.ofScientific n (exponent < 0) exponent.natAbs
  return if negative then -magnitude else magnitude

private def attributeKeys : List String :=
  ["bold", "faint", "italic", "underline", "blinkSlow", "blinkRapid",
   "inverse", "conceal", "crossOut", "frame", "encircle", "overline"]

private def applyStyleField (st : Style) (f : Field) : Style :=
  let val := scalarValue? f.rhs
  match f.key with
  | "hide" => {st with hide := (val.bind boolean?).getD st.hide}
  | "foreground" => {st with foreground := val.getD st.foreground}
  | "background" => {st with background := val.getD st.background}
  | "attrs" | "attributes" => {st with attrs := (asList? f).getD st.attrs}
  | key =>
    if !attributeKeys.contains key then st
    else match val.bind boolean? with
      | none => st
      | some false => {st with attrs := st.attrs.filter (· != key)}
      | some true =>
        if st.attrs.contains key then st else
          -- Boolean mapping keys have no semantic source order. Insert the
          -- flag in SGR order without permuting an explicit attribute list.
          let earlier := attributeKeys.takeWhile (· != key)
          let before := st.attrs.takeWhile earlier.contains
          let after := st.attrs.dropWhile earlier.contains
          {st with attrs := before ++ key :: after}

private def applyField (s : Settings) (f : Field) : Settings :=
  let val := scalarValue? f.rhs
  match f.key with
  | "labelType" => {s with labelType := val.getD s.labelType}
  | "leaveTestPrefix" => {s with leaveTestPrefix := (val.bind boolean?).getD s.leaveTestPrefix}
  | "coverThreshold" => {s with coverThreshold := (val.bind decimal?).getD s.coverThreshold}
  | "removals" => {s with removals := (asList? f).getD s.removals}
  | key =>
    if key.endsWith "Style" then
      let st := (asMap f).foldl applyStyleField (s.style key)
      {s with styles := (key, st) :: s.styles.filter (fun p => p.1 != key)}
    else s

/-- Decode the richstyle mapping, starting with the shared defaults. Style
fields patch only the named property. Regex scalars stay strings in YAML order. -/
def parse (source : String) : Settings :=
  let source := (source.dropPrefix "\uFEFF").toString
  let lines := (source.splitOn "\n").filterMap line?
  let fields := match lines with
    | [l] => (flowMap? l.body).getD (blockMap lines)
    | _ => blockMap lines
  fields.foldl applyField {}

private def fileNames : List Bytes :=
  [bytes ".richstyle", bytes ".richstyle.yaml", bytes ".richstyle.yml"]

private def inDir (dir name : Bytes) : Bytes :=
  if dir.getLast? == some 47 then dir ++ name else dir ++ [47] ++ name

/-- Cwd is represented by relative names: looking elsewhere never changes it.
Keep pathnames as POSIX bytes, including individual colon-separated GOPATHs. -/
def candidates (env : Environment) : List Bytes :=
  if value env "RICHGO_LOCAL" == bytes "1" then fileNames
  else
    let roots := (value env "GOPATH").splitOn 58 ++ [value env "GOROOT", value env "HOME"]
    fileNames ++ (roots.filter (!·.isEmpty)).flatMap (fun dir => fileNames.map (inDir dir))

structure SearchState where
  remaining : List Bytes
  reader : Option (Fd × ReadProgress) := none

/-- Read the first available configuration. The read machine owns the current
descriptor through EOF or failure (and close) before we return or try a sibling. -/
def load (env : Environment) : PosixMachine CoreCaps SearchState Settings :=
  ⟨{remaining := candidates env}, fun state =>
    match state.remaining with
    | [] => pure (.inr {})
    | path :: rest => do
      match ← (FsLib.readFileAll hIo hFs path).step state.reader with
      | .inl next => return .inl {state with reader := next}
      | .inr (.ok contents) => return .inr (parse (string contents))
      | .inr (.err .EINTR) => return .inl {remaining := state.remaining}
      | .inr _ => return .inl {remaining := rest}⟩

end Richgo.Config
