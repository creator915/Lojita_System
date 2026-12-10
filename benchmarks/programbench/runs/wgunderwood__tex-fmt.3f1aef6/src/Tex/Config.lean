import Tex.Types
namespace Tex.Config

open Tex.Types

private structure Pos where
  line : Nat := 1
  col : Nat := 1

private structure Span where
  start : Pos
  width : Nat := 1

private structure Problem where
  span : Span
  msg : String

private abbrev Read (α : Type) := Except Problem α

private structure Cursor where
  cs : List Char
  pos : Pos := {}

private def newlineNorm : List Char → List Char → List Char
  | [], acc => acc.reverse
  | '\r' :: '\n' :: cs, acc => newlineNorm cs ('\n' :: acc)
  | c :: cs, acc => newlineNorm cs (c :: acc)

private def Pos.advance (p : Pos) (c : Char) : Pos :=
  if c == '\n' then ⟨p.line + 1, 1⟩ else { p with col := p.col + 1 }

private def Cursor.pop (s : Cursor) : Cursor :=
  match s.cs with
  | [] => s
  | c :: cs => ⟨cs, s.pos.advance c⟩

private def Cursor.nextIs (s : Cursor) (c : Char) : Bool :=
  s.cs.head? == some c

private def spanTo (a b : Cursor) : Span :=
  ⟨a.pos, if a.pos.line == b.pos.line then max 1 (b.pos.col - a.pos.col) else 1⟩

private def bad (s : Cursor) (msg : String) : Read α :=
  .error ⟨⟨s.pos, 1⟩, msg⟩

private def atSpan (p : Span) (msg : String) : Read α :=
  .error ⟨p, msg⟩

private def horizontal (c : Char) : Bool := c == ' ' || c == '\t'

-- Only use flatRun for character runs which cannot contain a newline.
private def flatRun (s : Cursor) (f : Char → Bool) : List Char × Cursor :=
  let xs := s.cs.takeWhile f
  (xs, ⟨s.cs.dropWhile f, { s.pos with col := s.pos.col + xs.length }⟩)

private def hspace (s : Cursor) := (flatRun s horizontal).2

private def layoutAux (comments : Bool) : List Char → Pos → Bool → Cursor
  | [], p, _ => ⟨[], p⟩
  | c :: cs, p, inComment =>
    if c == '\n' then layoutAux comments cs (p.advance c) false
    else if inComment || (comments && c == '#') then
      layoutAux comments cs (p.advance c) true
    else if horizontal c then layoutAux comments cs (p.advance c) false
    else ⟨c :: cs, p⟩

private def layout (s : Cursor) := layoutAux true s.cs s.pos false

private def digitValue (c : Char) : Option Nat :=
  if c >= '0' && c <= '9' then some (c.toNat - '0'.toNat)
  else if c >= 'a' && c <= 'f' then some (c.toNat - 'a'.toNat + 10)
  else if c >= 'A' && c <= 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def hexEscape : Nat → Cursor → Nat → Read (Char × Cursor)
  | 0, s, v =>
    if v > 0x10ffff || (v >= 0xd800 && v <= 0xdfff) then bad s "invalid Unicode scalar value"
    else .ok (Char.ofNat v, s)
  | n+1, s, v => do
    let some c := s.cs.head? | bad s "incomplete Unicode escape"
    let some d := digitValue c | bad s "expected a hexadecimal digit"
    hexEscape n s.pop (v * 16 + d)

private def readEscape (s : Cursor) : Read (Char × Cursor) :=
  match s.cs with
  | 'b' :: _ => .ok (Char.ofNat 8, s.pop)
  | 't' :: _ => .ok ('\t', s.pop)
  | 'n' :: _ => .ok ('\n', s.pop)
  | 'f' :: _ => .ok (Char.ofNat 12, s.pop)
  | 'r' :: _ => .ok ('\r', s.pop)
  | '"' :: _ => .ok ('"', s.pop)
  | '\\' :: _ => .ok ('\\', s.pop)
  | 'u' :: _ => hexEscape 4 s.pop 0
  | 'U' :: _ => hexEscape 8 s.pop 0
  | _ => bad s "invalid escape sequence in basic string"

private def tripleAt (s : Cursor) (q : Char) : Bool :=
  match s.cs with
  | a :: b :: c :: _ => a == q && b == q && c == q
  | _ => false

private def textBody : Nat → Cursor → Char → Bool → List Char → Read (String × Cursor)
  | 0, s, _, _, _ => bad s "incomplete string"
  | n+1, s, q, multi, acc => do
    let some c := s.cs.head? | bad s "unterminated string"
    if c == q then
      if !multi then return (String.ofList acc.reverse, s.pop)
      let (qs, t) := flatRun s (· == q)
      if qs.length > 5 then bad s "too many consecutive quotes"
      else if qs.length >= 3 then
        return (String.ofList ((List.replicate (qs.length - 3) q ++ acc).reverse), t)
      else textBody n t q multi (qs ++ acc)
    else if c == '\\' && q == '"' then
      let t := hspace s.pop
      if multi && t.nextIs '\n' then
        textBody n (layoutAux false t.cs t.pos false) q multi acc
      else
        let (x, t) ← readEscape s.pop
        textBody n t q multi (x :: acc)
    else if c == '\n' && !multi then bad s "newline in single-line string"
    else if (c.toNat < 32 && c != '\t' && c != '\n') || c.toNat == 127 then
      bad s "invalid control character in string"
    else textBody n s.pop q multi (c :: acc)

private def readQuoted (n : Nat) (s : Cursor) (q : Char) (allowMulti : Bool) :
    Read (String × Cursor) :=
  if tripleAt s q then
    if !allowMulti then bad s "multiline strings are not allowed in keys"
    else
      let t := s.pop.pop.pop
      textBody n (if t.nextIs '\n' then t.pop else t) q true []
  else textBody n s.pop q false []

private def keyChar (c : Char) : Bool :=
  c.isAlpha || c.isDigit || c == '_' || c == '-'

private def readKeyPart (n : Nat) (s : Cursor) : Read (String × Cursor) :=
  match s.cs with
  | '"' :: _ => readQuoted n s '"' false
  | '\'' :: _ => readQuoted n s '\'' false
  | _ =>
    let (xs, t) := flatRun s keyChar
    if xs.isEmpty then bad s "expected a key" else .ok (String.ofList xs, t)

private def readKey : Nat → Cursor → List String → Read (List String × Cursor)
  | 0, s, _ => bad s "incomplete key"
  | n+1, s, acc => do
    let (k, t) ← readKeyPart n (hspace s)
    let u := hspace t
    if u.nextIs '.' then readKey n u.pop (k :: acc)
    else return ((k :: acc).reverse, u)

private inductive Val where
  | str (s : String)
  | flag (b : Bool)
  | num (i : Int)
  | other (kind : String)
  | seq (items : List (Span × Val))
  | table

-- Underscores separate digits; they are not erased before checking placement.
private def digitSeq (isD : Char → Bool) : List Char → Bool → Bool
  | [], wasDigit => wasDigit
  | c :: cs, wasDigit =>
    if isD c then digitSeq isD cs true
    else if c == '_' && wasDigit then digitSeq isD cs false
    else false

private def unsignedInt? (base : Nat) (cs : List Char) : Option Nat := do
  guard (base != 10 || cs == ['0'] || cs.head? != some '0')
  guard (digitSeq (fun c => (digitValue c).any (· < base)) cs false)
  cs.foldlM (fun v c => do
    if c == '_' then return v
    let d ← digitValue c
    let x := base * v + d
    guard (x <= 9223372036854775808)
    return x) 0

private def tomlInt? (cs : List Char) : Option Int := do
  let (neg, base, ds) := match cs with
    | '+' :: t => (false, 10, t)
    | '-' :: t => (true, 10, t)
    | '0' :: 'x' :: t => (false, 16, t)
    | '0' :: 'o' :: t => (false, 8, t)
    | '0' :: 'b' :: t => (false, 2, t)
    | t => (false, 10, t)
  let n ← unsignedInt? base ds
  guard (neg || n < 9223372036854775808)
  return if neg then -(n : Int) else (n : Int)

private def noSign : List Char → List Char
  | '+' :: cs | '-' :: cs => cs
  | cs => cs

private def floatWord (cs : List Char) : Bool := Id.run do
  let cs := noSign cs
  if cs == ['i','n','f'] || cs == ['n','a','n'] then return true
  let as := cs.takeWhile (fun c => c != 'e' && c != 'E')
  let tail := cs.dropWhile (fun c => c != 'e' && c != 'E')
  if (match tail with | [] => false | _ :: es => !digitSeq Char.isDigit (noSign es) false) then return false
  let ip := as.takeWhile (· != '.')
  if !digitSeq Char.isDigit ip false || (ip.head? == some '0' && ip != ['0']) then
    return false
  match as.dropWhile (· != '.') with
  | [] => return !tail.isEmpty
  | _ :: frac => return digitSeq Char.isDigit frac false

private def dec2 (a b : Char) := (a.toNat - 48) * 10 + (b.toNat - 48)

private def dateWord : List Char → Bool
  | [a,b,c,d,'-',m,n,'-',e,f] => Id.run do
    if ![a,b,c,d,m,n,e,f].all Char.isDigit then return false
    let year := dec2 a b * 100 + dec2 c d
    let mon := dec2 m n
    let day := dec2 e f
    let limit := if mon == 2 then
        if year % 4 == 0 && (year % 100 != 0 || year % 400 == 0) then 29 else 28
      else if [4,6,9,11].contains mon then 30 else 31
    return 1 <= mon && mon <= 12 && 1 <= day && day <= limit
  | _ => false

private def zoneWord : List Char → Bool
  | ['Z'] | ['z'] => true
  | [sg,a,b,':',c,d] => (sg == '+' || sg == '-') && [a,b,c,d].all Char.isDigit &&
      dec2 a b < 24 && dec2 c d < 60
  | _ => false

private def timeWord (allowZone : Bool) : List Char → Bool
  | a :: b :: ':' :: c :: d :: ':' :: e :: f :: cs => Id.run do
    if ![a,b,c,d,e,f].all Char.isDigit || dec2 a b >= 24 || dec2 c d >= 60 ||
        dec2 e f > 60 then return false
    match cs with
    | '.' :: ds =>
      let some first := ds.head? | return false
      if !first.isDigit then return false
      let tail := ds.dropWhile Char.isDigit
      return tail.isEmpty || (allowZone && zoneWord tail)
    | _ => return cs.isEmpty || (allowZone && zoneWord cs)
  | _ => false

private def dateTimeWord (cs : List Char) : Bool :=
  dateWord cs || timeWord false cs || (dateWord (cs.take 10) &&
    match cs.drop 10 with
    | c :: ds => (c == 'T' || c == 't' || c == ' ') && timeWord true ds
    | _ => false)

private def atomChar (c : Char) : Bool :=
  !(horizontal c || c == '\n' || c == '#' || c == ',' || c == ']' || c == '}')

private def readAtom (s : Cursor) : Read (Val × Cursor) := do
  let (xs, t) := flatRun s atomChar
  if xs.isEmpty then return ← bad s "expected a value"
  let (xs, t) := match t.cs with
    | ' ' :: a :: b :: ':' :: _ =>
      if dateWord xs && a.isDigit && b.isDigit then
        let (time, u) := flatRun t.pop atomChar
        (xs ++ (' ' :: time), u)
      else (xs, t)
    | _ => (xs, t)
  match String.ofList xs with
  | "true" => return (.flag true, t)
  | "false" => return (.flag false, t)
  | _ =>
    if let some i := tomlInt? xs then return (.num i, t)
    if floatWord xs then return (.other "floating point", t)
    if dateTimeWord xs then return (.other "datetime", t)
    atSpan (spanTo s t) "invalid TOML value"

-- Keep declarations separate from their values. This also prevents a key in an
-- ignored table (including the current element of a table array) escaping to root.
private inductive DeclKind where
  | field | implied | dotted | declared | group

private abbrev Book := List (List String × DeclKind)

private def reserve (kind : DeclKind) (site : Span) :
    List String → List String → Book → Read Book
  | [], _, book => .ok book
  | k :: ks, base, book => do
    let path := base ++ [k]
    let old := (book.find? (fun e => e.1 == path)).map Prod.snd
    if ks.isEmpty then
      match kind, old with
      | _, none => return (path, kind) :: book
      | .declared, some .implied =>
        return (path, kind) :: book.filter (fun e => e.1 != path)
      | .group, some .group =>
        return (path, kind) :: book.filter (fun e => e.1.take path.length != path)
      | _, _ => atSpan site ("duplicate key '" ++ k ++ "'")
    else
      match old, kind with
      | some .field, _ | some .declared, .field | some .group, .field =>
        atSpan site ("cannot extend key '" ++ k ++ "'")
      | none, .field => reserve kind site ks path ((path, .dotted) :: book)
      | some .implied, .field =>
        reserve kind site ks path ((path, .dotted) :: book.filter (fun e => e.1 != path))
      | none, _ => reserve kind site ks path ((path, .implied) :: book)
      | _, _ => reserve kind site ks path book

private def need (s : Cursor) (c : Char) : Read Cursor :=
  if s.nextIs c then .ok s.pop else bad s ("expected '" ++ String.singleton c ++ "'")

mutual
  private def readVal : Nat → Cursor → Read (Val × Cursor)
    | 0, s => bad s "incomplete value"
    | n+1, s =>
      match s.cs with
      | '"' :: _ => do
        let (x, t) ← readQuoted n s '"' true
        return (.str x, t)
      | '\'' :: _ => do
        let (x, t) ← readQuoted n s '\'' true
        return (.str x, t)
      | '[' :: _ => readArray n s.pop []
      | '{' :: _ =>
        let t := hspace s.pop
        if t.nextIs '}' then .ok (.table, t.pop) else readInline n t []
      | _ => readAtom s

  private def readArray : Nat → Cursor → List (Span × Val) → Read (Val × Cursor)
    | 0, s, _ => bad s "unterminated array"
    | n+1, s, acc => do
      let s := layout s
      if s.nextIs ']' then return (.seq acc.reverse, s.pop)
      let (v, u) ← readVal n s
      let acc := (spanTo s u, v) :: acc
      let t := layout u
      if t.nextIs ']' then return (.seq acc.reverse, t.pop)
      if t.nextIs ',' then readArray n t.pop acc else bad t "expected ',' or ']'"

  private def readInline : Nat → Cursor → Book → Read (Val × Cursor)
    | 0, s, _ => bad s "unterminated inline table"
    | n+1, s, book => do
      let s := hspace s
      let (key, t) ← readKey n s []
      let vStart ← need t '='
      let book ← reserve .field (spanTo s t) key [] book
      let (_, u) ← readVal n (hspace vStart)
      let t := hspace u
      if t.nextIs '}' then return (.table, t.pop)
      if t.nextIs ',' then readInline n t.pop book else bad t "expected ',' or '}'"
end

private structure Binding where
  key : String
  span : Span
  val : Val

private def lineEnd (s : Cursor) : Read Cursor :=
  let t := hspace s
  if t.cs.isEmpty || t.nextIs '\n' || t.nextIs '#' then .ok t
  else bad t "expected a newline or end of input"

private def readDoc : Nat → Cursor → List String → Book → List Binding → Read (List Binding)
  | 0, s, _, _, _ => bad s "incomplete document"
  | n+1, s, scopePath, book, acc => do
    let s := layout s
    if s.cs.isEmpty then return acc.reverse
    if s.nextIs '[' then
      let group := s.pop.nextIs '['
      let t := if group then s.pop.pop else s.pop
      let (key, t) ← readKey n t []
      let t ← need t ']'
      let t ← if group then need t ']' else pure t
      let site := spanTo s t
      let u ← lineEnd t
      let book ← reserve (if group then .group else .declared) site key [] book
      let val := if group && key.length == 1 then Val.seq [(site, .table)] else Val.table
      let acc := ⟨key.headD "", site, val⟩ :: acc
      readDoc n u key book acc
    else
      let (key, t) ← readKey n s []
      let site := spanTo s t
      let t ← need t '='
      let book ← reserve .field site key scopePath book
      let vStart := hspace t
      let (v, stop) ← readVal n vStart
      let u ← lineEnd stop
      let acc := if !scopePath.isEmpty then acc else
        match key with
        | [k] => ⟨k, spanTo vStart stop, v⟩ :: acc
        | k :: _ => ⟨k, site, .table⟩ :: acc
        | [] => acc
      readDoc n u scopePath book acc

private abbrev Table := List Binding

private def lookup (bs : Table) (key : String) : Option Val :=
  (bs.find? (fun v => v.key == key)).map (·.val)

private def optErr (loc : String) : String :=
  "src/config.rs:" ++ loc ++ "\ncalled `Option::unwrap()` on a `None` value"

private def boolValue (bs : Table) (key loc : String) (d : Bool) : Except String Bool :=
  match lookup bs key with
  | none => .ok d
  | some (.flag v) => .ok v
  | _ => .error (optErr loc)

private def strValue (bs : Table) (key loc d : String) : Except String String :=
  match lookup bs key with
  | none => .ok d
  | some (.str v) => .ok v
  | _ => .error (optErr loc)

private def number (bs : Table) (key line : String) (d limit : Nat) : Except String Nat :=
  match lookup bs key with
  | none => .ok d
  | some (.num v) =>
    if v < 0 || v.toNat > limit then .error ("src/config.rs:" ++ line ++ ":57\ncalled `Result::unwrap()` on an `Err` value: TryFromIntError(())")
    else .ok v.toNat
  | _ => .error (optErr (line ++ ":37"))

private def strings (bs : Table) (key : String) : List String :=
  match lookup bs key with
  | some (.seq items) => items.filterMap (fun (_, v) => match v with | .str s => some s | _ => none)
  | _ => []

private def adjacent (xs : List String) : List String :=
  (xs.foldl (fun acc s => if acc.head? == some s then acc else s :: acc) []).reverse

private def merge (cli : Opts) (t : Table) : Except String Opts := do
  let v ← strValue t "verbosity" "122:70" "warn"
  let verbosity := if (["verbose", "quiet", "trace"] : List String).any cli.seen.contains then cli.verbosity
    else if v == "verbose" || v == "info" then "info"
    else if v == "quiet" || v == "error" then "error"
    else if v == "trace" then "trace" else "warn"
  let tab ← strValue t "tabchar" "130:66" "space"
  let breaks := strings t "wrap-chars"
  for ch in breaks do
    if ch.isEmpty then throw "src/config.rs:99:26\nString is empty"
    if ch.length != 1 then throw "src/config.rs:100:5\nString contains more than one character"
  let chk ← boolValue t "check" "143:56" false
  let prn ← boolValue t "print" "144:56" false
  let fail ← boolValue t "fail-on-change" "147:34" false
  let wrap ← boolValue t "wrap" "148:54" true
  let unsignedMax := 18446744073709551615
  let len ← number t "wraplen" "151" cli.wraplen unsignedMax
  let len := if cli.seen.contains "wraplen" then cli.wraplen else len
  let small ← number t "wrapmin" "154" (if len >= 50 then len - 10 else len) unsignedMax
  let tabs ← number t "tabsize" "157" cli.tabsize 255
  let inp ← boolValue t "stdin" "159:56" false
  return {
    cli with
    verbosity := verbosity
    usetabs := cli.usetabs || tab == "tab"
    stdin := cli.stdin || inp
    print := cli.print || cli.stdin || inp || prn
    check := cli.check || chk
    fail := cli.fail || fail
    wrap := cli.wrap && wrap
    wraplen := len
    wrapmin := min small len
    tabsize := if cli.seen.contains "tabsize" then cli.tabsize else tabs
    lists := adjacent (strings t "lists" ++ cli.lists)
    verbatims := adjacent (strings t "verbatims" ++ cli.verbatims)
    noIndentEnvs := adjacent (strings t "no-indent-envs" ++ cli.noIndentEnvs)
    wrapChars := adjacent (breaks ++ cli.wrapChars)
  }

/-- Parse TOML before checking option types, so a bad assignment does not
    disappear just because its value would be overridden by an argument. -/
def apply (cli : Opts) (source : String) : Except String Opts :=
  let raw := source.toList
  let cs := newlineNorm (if raw.head? == some (Char.ofNat 0xfeff) then raw.drop 1 else raw) []
  if cs.any (fun c => (c.toNat < 32 && c != '\t' && c != '\n') || c.toNat == 127)
  then .error "invalid TOML control character" else
  match readDoc (4 * cs.length + 8) ⟨cs, {}⟩ [] [] [] with
  | .ok bs => merge cli bs
  | .error problem => .error problem.msg

end Tex.Config
