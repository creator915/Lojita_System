import Fblog.Types
namespace Fblog.Config
open Fblog.Types

-- A cursor is a suffix of the normalized input, not a line: newlines can
-- occur inside arrays and triple-quoted strings.
private abbrev Chars := List Char

private def horiz (c : Char) := c == ' ' || c == '\t'
private def white (c : Char) := horiz c || c == '\n'
private def validSourceChar (c : Char) :=
  white c || (c.toNat >= 32 && c.toNat != 127)

private def layout : Chars → Bool → Chars
  | [], _ => []
  | '\n' :: cs, _ => layout cs false
  | '#' :: cs, _ => layout cs true
  | c :: cs, inComment =>
    if inComment || horiz c then layout cs inComment else c :: cs

private def lineEnd (cs : Chars) : Option Chars :=
  match cs.dropWhile horiz with
  | [] => some []
  | '\n' :: rest => some rest
  | '#' :: rest => some (rest.dropWhile (· != '\n'))
  | _ => none

private def eat (want : Char) : Chars → Option Chars
  | c :: cs => if c == want then some cs else none
  | [] => none

private def digitVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - 48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55
  else 16

private def readDigits (base : Nat) : Nat → Nat → Chars → Option (Nat × Chars)
  | 0, acc, cs => some (acc, cs)
  | n+1, acc, c :: cs =>
    let d := digitVal c
    if d < base then readDigits base n (base * acc + d) cs else none
  | _+1, _, [] => none

private def unicodeEsc (n : Nat) (cs : Chars) : Option (Char × Chars) := do
  let (v, rest) ← readDigits 16 n 0 cs
  if v > 0x10ffff || (0xd800 ≤ v && v ≤ 0xdfff) then none
  else some (Char.ofNat v, rest)

private def escape : Chars → Option (Char × Chars)
  | 'b' :: cs => some (Char.ofNat 8, cs)
  | 't' :: cs => some ('\t', cs)
  | 'n' :: cs => some ('\n', cs)
  | 'f' :: cs => some (Char.ofNat 12, cs)
  | 'r' :: cs => some ('\r', cs)
  | '"' :: cs => some ('"', cs)
  | '\\' :: cs => some ('\\', cs)
  | 'u' :: cs => unicodeEsc 4 cs
  | 'U' :: cs => unicodeEsc 8 cs
  | _ => none

-- In a multiline string one or two quotes immediately preceding the
-- closing delimiter are content. A run of more than five leaves junk.
private def closeMulti (q : Char) (rev cs : Chars) : Option (String × Chars) :=
  let (rev, cs) := match eat q cs with
    | none => (rev, cs)
    | some rest => (q :: rev, rest)
  let (rev, cs) := match eat q cs with
    | none => (rev, cs)
    | some rest => (q :: rev, rest)
  some (String.ofList rev.reverse, cs)

private def stringBody (q : Char) (multi : Bool) : Nat → Chars → Chars → Option (String × Chars)
  | n+1, rev, c :: cs => do
    if c == q then
      if !multi then return (String.ofList rev.reverse, cs)
      if let some rest := (eat q cs).bind (eat q) then
        return ← closeMulti q rev rest
      stringBody q multi n (c :: rev) cs
    else if c == '\\' && q == '"' then
      if multi then
        if let '\n' :: rest := cs.dropWhile horiz then
          return ← stringBody q multi n rev (rest.dropWhile white)
      let (v, rest) ← escape cs
      stringBody q multi n (v :: rev) rest
    else if c == '\n' && !multi then none
    else stringBody q multi n (c :: rev) cs
  | _, _, _ => none

private def stringValue (fuel : Nat) (q : Char) (cs : Chars) : Option (String × Chars) :=
  match (eat q cs).bind (eat q) with
  | none => stringBody q false fuel [] cs
  | some rest => stringBody q true fuel [] ((eat '\n' rest).getD rest)

private def bareKey (c : Char) :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
  ('0' ≤ c && c ≤ '9') || c == '_' || c == '-'

private def key (fuel : Nat) (cs : Chars) : Option (String × Chars) :=
  match cs.dropWhile horiz with
  | '"' :: rest => stringBody '"' false fuel [] rest
  | '\'' :: rest => stringBody '\'' false fuel [] rest
  | rest =>
    let ks := rest.takeWhile bareKey
    if ks.isEmpty then none else some (String.ofList ks, rest.dropWhile bareKey)

private structure Path where
  parents : List String
  lastKey : String

private def keyPath : Nat → List String → Chars → Option (Path × Chars)
  | 0, _, _ => none
  | n+1, rev, cs => do
    let (k, cs) ← key (n+1) cs
    match cs.dropWhile horiz with
    | '.' :: rest => keyPath n (k :: rev) rest
    | rest => some (⟨rev.reverse, k⟩, rest)

-- Bare values are not strings. Validate them even for unrecognized options:
-- ignoring a deserialized field does not turn malformed TOML into a value.
private def digits (base : Nat) : Chars → Bool → Bool
  | [], prevDigit => prevDigit
  | '_' :: cs, prevDigit => prevDigit && digits base cs false
  | c :: cs, _ => digitVal c < base && digits base cs true

private def fits (base limit : Nat) : Chars → Nat → Bool
  | [], _ => true
  | '_' :: cs, acc => fits base limit cs acc
  | c :: cs, acc =>
    let v := acc * base + digitVal c
    v ≤ limit && fits base limit cs v

private def unSign : Chars → Chars
  | '+' :: cs | '-' :: cs => cs
  | cs => cs

private def exponentTail : Chars → Bool
  | [] => true
  | 'e' :: cs | 'E' :: cs => digits 10 (unSign cs) false
  | _ => false

private def number (cs : Chars) : Bool :=
  let maxInt := 0x7fffffffffffffff
  let prefixed := fun b ds => digits b ds false && fits b maxInt ds 0
  match cs with
  | '0' :: 'x' :: ds => prefixed 16 ds
  | '0' :: 'o' :: ds => prefixed 8 ds
  | '0' :: 'b' :: ds => prefixed 2 ds
  | _ =>
    let ds := unSign cs
    if ds == "nan".toList || ds == "inf".toList then true else
    let dec := fun c => digitVal c < 10 || c == '_'
    let whole := ds.takeWhile dec
    if !digits 10 whole false || (whole.head? == some '0' && whole != ['0']) then false
    else match ds.dropWhile dec with
      | [] => fits 10 (if cs.head? == some '-' then maxInt + 1 else maxInt) whole 0
      | '.' :: fs => digits 10 (fs.takeWhile dec) false && exponentTail (fs.dropWhile dec)
      | es => exponentTail es

private def datePart (cs : Chars) : Option Chars := do
  let (year, cs) ← readDigits 10 4 0 cs
  let (month, cs) ← readDigits 10 2 0 (← eat '-' cs)
  let (day, cs) ← readDigits 10 2 0 (← eat '-' cs)
  let leap := year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
  let lim := match month with
    | 2 => if leap then 29 else 28
    | 4 | 6 | 9 | 11 => 30
    | _ => 31
  guard (0 < month && month ≤ 12 && 0 < day && day ≤ lim)
  return cs

private def hourMinute (cs : Chars) : Option Chars := do
  let (h, cs) ← readDigits 10 2 0 cs
  let (m, cs) ← readDigits 10 2 0 (← eat ':' cs)
  guard (h < 24 && m < 60)
  return cs

private def timePart (cs : Chars) : Option Chars := do
  let cs ← hourMinute cs
  let (s, cs) ← readDigits 10 2 0 (← eat ':' cs)
  guard (s ≤ 60)
  match cs with
  | '.' :: c :: rest =>
    guard (digitVal c < 10)
    return rest.dropWhile (fun d => digitVal d < 10)
  | _ => return cs

private def zone : Chars → Bool
  | [] | ['Z'] | ['z'] => true
  | '+' :: rest | '-' :: rest => hourMinute rest == some []
  | _ => false

private def dateTime (cs : Chars) : Bool :=
  match datePart cs with
  | some [] => true
  | some ('T' :: rest) | some ('t' :: rest) | some (' ' :: rest) =>
    ((timePart rest).map zone).getD false
  | _ => timePart cs == some []

private def atom (cs : Chars) : Bool :=
  cs == "true".toList || cs == "false".toList || number cs || dateTime cs

-- Keep the origin of each table. A parent implicitly made by [x.y] can
-- later be declared as [x]; a dotted-key table cannot, and an inline
-- table is closed to all subsequent additions.
private inductive Origin where
  | implicitParent | dotted | header | sealedTable
  deriving BEq

private inductive Val where
  | str (s : String)
  | scalar
  | array (vs : List Val)
  | table (origin : Origin) (xs : List (String × Val))
  -- No option accepts arrays of tables. Only their most recent element
  -- can be addressed in the rest of the file; keep it to validate edits.
  | tableSeries (current : List (String × Val))

private abbrev Fields := List (String × Val)

private def change (k : String) (f : Option Val → Option Val) : Fields → Option Fields
  | [] => do return [(k, ← f none)]
  | (name, old) :: xs => do
    if name == k then return (name, ← f (some old)) :: xs
    return (name, old) :: (← change k f xs)

private def within (dotted : Bool) :
    List String → Fields → (Fields → Option Fields) → Option Fields
  | [], xs, f => f xs
  | k :: ks, xs, f => change k (fun old => do
      let created := if dotted then Origin.dotted else Origin.implicitParent
      match old with
      | none => return .table created (← within dotted ks [] f)
      | some (.table origin ys) =>
        guard (origin != .sealedTable && !(dotted && origin == .header))
        let origin := if dotted && origin == .implicitParent then Origin.dotted else origin
        return .table origin (← within dotted ks ys f)
      | some (.tableSeries ys) =>
        guard (!dotted)
        return .tableSeries (← within dotted ks ys f)
      | _ => none) xs

private def insert (p : Path) (v : Val) (xs : Fields) : Option Fields :=
  within true p.parents xs (change p.lastKey fun
    | none => some v
    | some _ => none)

private def declareTable (p : Path) (series : Bool) (xs : Fields) : Option Fields :=
  within false p.parents xs (change p.lastKey fun old =>
    match series, old with
    | false, none => some (.table .header [])
    | false, some (.table .implicitParent ys) => some (.table .header ys)
    | true, none | true, some (.tableSeries _) => some (.tableSeries [])
    | _, _ => none)

private def atomChar (c : Char) :=
  c != '#' && c != '\n' && c != ',' && c != ']' && c != '}'

mutual
  private def value : Nat → Chars → Option (Val × Chars)
    | 0, _ => none
    | n+1, cs =>
      match cs.dropWhile horiz with
      | '"' :: rest => (stringValue n '"' rest).map fun (s, r) => (.str s, r)
      | '\'' :: rest => (stringValue n '\'' rest).map fun (s, r) => (.str s, r)
      | '[' :: rest => arrayItems n [] rest
      | '{' :: rest =>
        match rest.dropWhile horiz with
        | '}' :: r => some (.table .sealedTable [], r)
        | r => inlineItems n [] r
      | rest =>
        let token := ((rest.takeWhile atomChar).reverse.dropWhile horiz).reverse
        if atom token then some (.scalar, rest.dropWhile atomChar) else none

  private def arrayItems : Nat → List Val → Chars → Option (Val × Chars)
    | 0, _, _ => none
    | n+1, rev, cs =>
      match layout cs false with
      | ']' :: rest => some (.array rev.reverse, rest)
      | rest => do
        let (v, rest) ← value n rest
        match layout rest false with
        | ']' :: r => return (.array (v :: rev).reverse, r)
        | ',' :: r => arrayItems n (v :: rev) r
        | _ => none

  private def inlineItems : Nat → Fields → Chars → Option (Val × Chars)
    | 0, _, _ => none
    | n+1, xs, cs => do
      let (p, rest) ← keyPath n [] cs
      let (v, rest) ← value n (← eat '=' rest)
      let xs ← insert p v xs
      match rest.dropWhile horiz with
      | '}' :: r => return (.table .sealedTable xs, r)
      | ',' :: r => inlineItems n xs r
      | _ => none
end

private def document : Nat → List String → Fields → Chars → Option Fields
  | 0, _, _, _ => none
  | n+1, scope, xs, cs => do
    match layout cs false with
    | [] => return xs
    | '[' :: rest =>
      let (series, rest) := match rest with
        | '[' :: r => (true, r)
        | r => (false, r)
      let (p, rest) ← keyPath n [] rest
      let rest ← eat ']' rest
      let rest ← if series then eat ']' rest else some rest
      let rest ← lineEnd rest
      let xs ← declareTable p series xs
      document n (p.parents ++ [p.lastKey]) xs rest
    | rest =>
      let (p, rest) ← keyPath n [] rest
      let (v, rest) ← value n (← eat '=' rest)
      let rest ← lineEnd rest
      let xs ← within false scope xs (insert p v)
      document n scope xs rest

private def readDocument (s : String) : Option Fields := do
  let all := (s.replace "\r\n" "\n").toList
  let cs := (eat (Char.ofNat 0xfeff) all).getD all
  guard (cs.all validSourceChar)
  -- Input-derived recursion bound: entering a container and dispatching its
  -- next item take at most two calls per consumed delimiter.
  document (2 * cs.length + 4) [] [] cs

private def textVal : Val → Option String
  | .str s => some s
  | _ => none

private def textList : Val → Option (List String)
  | .array vs => vs.mapM textVal
  | _ => none

private def textMap : Val → Option (List (String × String))
  | .table _ xs => xs.mapM fun (k, v) => do return (k, ← textVal v)
  | _ => none

private def applyField (o : Opts) (field : String × Val) : Option Opts := do
  let (k, v) := field
  match k with
  | "message_keys" => return { o with messageKeys := ← textList v }
  | "time_keys" => return { o with timeKeys := ← textList v }
  | "level_keys" => return { o with levelKeys := ← textList v }
  | "always_print_fields" => return { o with additional := ← textList v }
  | "dump_all_exclude" => return { o with excluded := ← textList v }
  | "main_line_format" => return { o with mainFmt := ← textVal v }
  | "additional_value_format" => return { o with additionalFmt := ← textVal v }
  | "level_map" => return { o with levelMap := ← textMap v }
  | _ => return o

/-- Apply a TOML document to the built-in options. Malformed TOML or a
    type mismatch in a recognized field fails the entire configuration. -/
def parse (s : String) : Option Opts := do
  let xs ← readDocument s
  xs.foldlM applyField ({} : Opts)

end Fblog.Config
