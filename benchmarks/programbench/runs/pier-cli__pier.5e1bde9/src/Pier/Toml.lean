import Pier.Types
namespace Pier.Toml
open Pier.Types

/- Cursor lines are one-based. The scanner consumes Unicode characters, with
   CRLF and an optional leading BOM normalized before parsing. -/
private structure Cursor where
  rest : List Char
  line : Nat
  deriving Inhabited

private def err (n : Nat) (msg : String) : String :=
  msg ++ " at line " ++ toString n

private def hspace (c : Char) := c == ' ' || c == '\t'

private def skip (p : Cursor) : Cursor :=
  {p with rest := p.rest.dropWhile hspace}

private def trivia (xs : List Char) (n : Nat) (comment := false) (comments := true) : Cursor :=
  match xs with
  | [] => ⟨[], n⟩
  | c :: cs =>
    if c == '\n' then trivia cs (n+1) false comments
    else if comment || (comments && c == '#') then trivia cs n true comments
    else if hspace c then trivia cs n false comments
    else ⟨xs, n⟩

private def bare (c : Char) := c.isAlphanum || c == '_' || c == '-'

private def expected (p : Cursor) (what : String) : String := Id.run do
  let found ← match p.rest with
    | [] => pure "eof"
    | '\n' :: _ => pure "a newline"
    | '[' :: _ => pure "a left bracket"
    | ']' :: _ => pure "a right bracket"
    | '{' :: _ => pure "a left brace"
    | '}' :: _ => pure "a right brace"
    | '=' :: _ => pure "an equals"
    | ',' :: _ => pure "a comma"
    | '.' :: _ => pure "a period"
    | '+' :: _ => pure "a plus"
    | '#' :: _ => pure "a comment"
    | '"' :: _ | '\'' :: _ => pure "a string"
    | c :: _ =>
      if bare c then pure "an identifier"
      else return err p.line s!"unexpected character found: `{c}`"
  return err p.line ("expected " ++ what ++ ", found " ++ found)

private def digit (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 16

private def unicodeEscape (n line : Nat) (cs : List Char) (val := 0) :
    Except String (Char × List Char) := do
  match n with
  | 0 =>
    if val > 0x10ffff || (val ≥ 0xd800 && val ≤ 0xdfff) then
      throw (err line "invalid escape value")
    return (Char.ofNat val, cs)
  | k+1 =>
    let c :: tail := cs | throw (err line "unterminated string")
    let d := digit c
    if d ≥ 16 then throw (err line s!"invalid hex escape character in string: `{c}`")
    unicodeEscape k line tail (16 * val + d)

private def escape (c : Char) (cs : List Char) (line : Nat) :
    Except String (Char × List Char) :=
  match c with
  | 'b' => .ok (Char.ofNat 8, cs)
  | 't' => .ok ('\t', cs)
  | 'n' => .ok ('\n', cs)
  | 'f' => .ok (Char.ofNat 12, cs)
  | 'r' => .ok ('\r', cs)
  | '"' | '\\' => .ok (c, cs)
  | 'u' => unicodeEscape 4 line cs
  | 'U' => unicodeEscape 8 line cs
  | _ => .error (err line s!"invalid escape character in string: `{c}`")

private def stringLoop (delim : Char) (multi : Bool) (start : Nat)
    (fuel : Nat) (p : Cursor) (acc : String) : Except String (String × Cursor) := do
  match fuel, p.rest with
  | 0, _ | _, [] => throw (err start "unterminated string")
  | k+1, c :: cs =>
    if c == delim then
      if !multi then return (acc, ⟨cs, p.line⟩)
      if let d :: e :: tail := cs then
        if d == delim && e == delim then
          let extra := (tail.take 2).takeWhile (· == delim)
          return (acc ++ String.ofList extra, ⟨tail.drop extra.length, p.line⟩)
    if c == '\n' then
      if !multi then throw (err p.line "newline in string found")
      return ← stringLoop delim multi start k ⟨cs, p.line+1⟩ (acc.push c)
    if delim == '"' && c == '\\' then
      if multi then
        if let '\n' :: tail := cs.dropWhile hspace then
          return ← stringLoop delim multi start k (trivia tail (p.line+1) false false) acc
      let d :: ds := cs | throw (err start "unterminated string")
      let (ch, rest) ← escape d ds p.line
      return ← stringLoop delim multi start k ⟨rest, p.line⟩ (acc.push ch)
    if (c.toNat < 32 && c != '\t') || c.toNat == 127 then
      throw (err p.line s!"unexpected character in string: `{c}`")
    stringLoop delim multi start k ⟨cs, p.line⟩ (acc.push c)

private def quoted (fuel line : Nat) (c : Char) (cs : List Char) (key := false) :
    Except String (String × Cursor) := do
  if let d :: e :: tail := cs then
    if d == c && e == c then
      if key then throw (err line "multiline strings are not allowed for key")
      let p := match tail with
        | '\n' :: rest => Cursor.mk rest (line+1)
        | _ => ⟨tail, line⟩
      return ← stringLoop c true line fuel p ""
  stringLoop c false line fuel ⟨cs, line⟩ ""

private def keyPart (fuel : Nat) (p : Cursor) : Except String (String × Cursor) := do
  if let c :: cs := p.rest then
    if c == '"' || c == '\'' then return ← quoted fuel p.line c cs true
    if bare c then
      let xs := p.rest.takeWhile bare
      return (String.ofList xs, ⟨p.rest.drop xs.length, p.line⟩)
  throw (expected p "a table key")

private def keyPath (budget fuel : Nat) (p : Cursor) (rev : List String := []) :
    Except String (List String × Cursor) := do
  match fuel with
  | 0 => throw (expected p "a table key")
  | k+1 =>
    let (name, q) ← keyPart budget (skip p)
    let r := skip q
    if let '.' :: cs := r.rest then
      return ← keyPath budget k ⟨cs, r.line⟩ (name :: rev)
    return ((name :: rev).reverse, r)

private def lhs (budget : Nat) (p : Cursor) : Except String (List String × Cursor) := do
  let (path, q) ← keyPath budget budget p
  let '=' :: cs := q.rest | throw (expected q "an equals")
  return (path, skip ⟨cs, q.line⟩)

/- Only retain the payload for types consumed by Config, and a Serde-style
   diagnostic for other scalars. Table members are stored newest first. -/
private inductive Val where
  | str (x : String)
  | int (x : Int)
  | other (desc : String)
  | seq (xs : List Val)
  | inlineMap (members : List (String × Val))
  | obj (explicit : Bool) (fields : List (String × Val))
  deriving Inhabited

private abbrev Fields := List (String × Val)

private def digits (base : Nat) (xs : List Char) : Option Nat := do
  let mut val := 0
  let mut need := true
  for c in xs do
    if c == '_' && !need then
      need := true
    else
      let d := digit c
      if d ≥ base then return ← none
      val := val * base + d
      if val > 9223372036854775808 then val := 9223372036854775809
      need := false
  if need then none else some val

private def unsigned (cs : List Char) : List Char :=
  match cs with
  | '+' :: xs | '-' :: xs => xs
  | xs => xs

private def numeric (xs : List Char) : Option Val := do
  let rest := unsigned xs
  let neg := xs.head? == some '-'
  if rest == ['i','n','f'] || rest == ['n','a','n'] then
    let v := if rest.head? == some 'n' then "NaN" else if neg then "-inf" else "inf"
    return .other s!"floating point `{v}`"
  let (base, body) := match xs with
    | '0' :: 'x' :: cs => (16, cs)
    | '0' :: 'o' :: cs => (8, cs)
    | '0' :: 'b' :: cs => (2, cs)
    | _ => (10, rest)
  let whole := body.takeWhile (fun c => digit c < base || c == '_')
  if base == 10 && whole.head? == some '0' && whole.length > 1 then return ← none
  let n ← digits base whole
  let suffix := body.drop whole.length
  if suffix.isEmpty then
    let z : Int := if neg then -Int.ofNat n else Int.ofNat n
    if z < -9223372036854775808 || z > 9223372036854775807 then return ← none
    return .int z
  if base != 10 then return ← none
  let mut rem := suffix
  if let '.' :: tail := suffix then
    let frac := tail.takeWhile (fun c => c.isDigit || c == '_')
    let _ ← digits 10 frac
    rem := tail.drop frac.length
  if let e :: tail := rem then
    if e != 'e' && e != 'E' then return ← none
    let _ ← digits 10 (unsigned tail)
  let v := String.ofList (xs.filter fun c => c != '_' && c != '+')
  let v := if v.endsWith ".0" then (v.dropEnd 2).toString else v
  return .other s!"floating point `{v}`"

private def dateShape (xs : List Char) : Bool :=
  match xs with
  | y :: y' :: y'' :: y''' :: '-' :: m :: m' :: '-' :: d :: d' :: _ =>
    [y,y',y'',y''',m,m',d,d'].all Char.isDigit
  | _ => false

private def timeShape (xs : List Char) : Bool :=
  match xs with
  | h :: h' :: ':' :: m :: m' :: ':' :: s :: s' :: _ =>
    [h,h',m,m',s,s'].all Char.isDigit
  | _ => false

private def atomChar (c : Char) := bare c || c == '.' || c == '+' || c == ':'

private def scalar (p : Cursor) : Except String (Val × Cursor) := do
  let raw := p.rest.takeWhile atomChar
  if raw.isEmpty then throw (expected p "a value")
  let tail := p.rest.drop raw.length
  let q : Cursor := ⟨tail, p.line⟩
  if dateShape raw || timeShape raw then
    if let ' ' :: rest := tail then
      if raw.length == 10 && timeShape rest then
        return (.other "map", ⟨rest.dropWhile atomChar, p.line⟩)
    return (.other "map", q)
  let s := String.ofList raw
  if s == "true" || s == "false" then return (.other ("boolean `" ++ s ++ "`"), q)
  let some v := numeric raw | throw (err p.line "invalid number")
  return (v, q)

private def forKey (msg : String) (path : List String) :=
  if path.isEmpty then msg else msg ++ " for key `" ++ String.intercalate "." path ++ "`"

/- Merge dotted prefixes and implicit parent tables. Keep repeated assignments:
   only schema fields, not ignored keys, are subject to Serde's duplicate check. -/
private def insertPath (line : Nat) (header : Bool) (path : List String)
    (ks : List String) (value : Val) (fields : Fields) : Except String Fields := do
  match ks with
  | [] => return fields
  | k :: more =>
    if more.isEmpty && !header then return (k, value) :: fields
    let compatible := fun (e : String × Val) => e.1 == k && (!header ||
      match e.2 with | .obj .. => true | _ => false)
    let old := fields.find? compatible
    let rest := if old.isSome then fields.filter (!compatible ·) else fields
    let (declared, sub) ← match old with
      | none => pure (false, [])
      | some (_, .obj b fs) => pure (b, fs)
      | some (_, .inlineMap fs) => pure (false,fs)
      | some _ => throw (err line "dotted key attempted to extend non-table type")
    if more.isEmpty then
      if declared then
        let name := String.intercalate "." path
        throw (err line (forKey s!"redefinition of table `{name}`" path))
      match value with
      | .obj _ fs => return (k, .obj true (fs ++ sub)) :: rest
      | _ => return (k, value) :: rest
    let next ← insertPath line header path more value sub
    return (k, if header then .obj declared next else .inlineMap next) :: rest

private def category : Val → String
  | .str _ => "string"
  | .int _ => "integer"
  | .seq _ => "array"
  | .obj .. | .inlineMap _ => "map"
  | .other desc => (desc.splitOn " ").headD ""

private def eofMsg (p : Cursor) := err p.line "unexpected eof encountered"

/- A descent into a container and a turn through its item loop cost at
   most two steps per input character. Siblings reuse the original bound. -/
mutual
  private def readValue (budget fuel : Nat) (p : Cursor) : Except String (Val × Cursor) := do
    match fuel, p.rest with
    | 0, _ | _, [] => throw (eofMsg p)
    | k+1, c :: cs =>
      if c == '"' || c == '\'' then
        let (s, q) ← quoted budget p.line c cs
        return (.str s, q)
      if c == '[' then return ← arrayItems budget k (trivia cs p.line) []
      if c == '{' then return ← inlineFields budget k (skip ⟨cs, p.line⟩) []
      scalar p

  private def arrayItems (budget fuel : Nat) (p : Cursor) (rev : List Val) :
      Except String (Val × Cursor) := do
    match fuel with
    | 0 => throw (eofMsg p)
    | k+1 =>
      if let ']' :: cs := p.rest then return (.seq rev.reverse, ⟨cs, p.line⟩)
      let (v, q) ← readValue budget k p
      if let prev :: _ := rev then
        if category prev != category v then throw (err p.line "mixed types in an array")
      let r := trivia q.rest q.line
      match r.rest with
      | ',' :: cs => arrayItems budget k (trivia cs r.line) (v :: rev)
      | ']' :: cs => return (.seq (v :: rev).reverse, ⟨cs, r.line⟩)
      | _ => throw (expected r "a right bracket")

  private def inlineFields (budget fuel : Nat) (p : Cursor) (fs : Fields) :
      Except String (Val × Cursor) := do
    match fuel with
    | 0 => throw (eofMsg p)
    | k+1 =>
      if fs.isEmpty then
        if let '}' :: cs := p.rest then return (.inlineMap [], ⟨cs, p.line⟩)
      let (path, start) ← lhs budget p
      let (v, q) ← readValue budget k start
      let next ← insertPath p.line false path path v fs
      let r := skip q
      match r.rest with
      | ',' :: cs => inlineFields budget k (skip ⟨cs, r.line⟩) next
      | '}' :: cs => return (.inlineMap next, ⟨cs, r.line⟩)
      | _ => throw (expected r "a right brace")
end

private def endLine (p : Cursor) : Except String Cursor := do
  let q := skip p
  match q.rest with
  | [] | '#' :: _ | '\n' :: _ => return trivia q.rest q.line
  | _ => throw (expected q "newline")

private def headerKey (budget : Nat) (p : Cursor) : Except String (List String × Cursor) := do
  let (path, q) ← keyPath budget budget p
  let ']' :: cs := q.rest | throw (expected q "a right bracket")
  return (path, ⟨cs, q.line⟩)

private def assignments (budget fuel : Nat) (p : Cursor) (fs : Fields := []) :
    Except String (Fields × Cursor) := do
  match fuel, p.rest with
  | _, [] | _, '[' :: _ => return (fs, p)
  | 0, _ => throw (eofMsg p)
  | k+1, _ =>
    let (path, q) ← lhs budget p
    let (v, r) ← readValue budget budget q
    let next ← insertPath p.line false path path v fs
    assignments budget k (← endLine r) next

private def sections (budget fuel : Nat) (p : Cursor) (fs : Fields) : Except String Fields := do
  match fuel, p.rest with
  | _, [] => return fs
  | k+1, '[' :: cs =>
    let array := cs.head? == some '['
    let (path, q) ← headerKey budget ⟨if array then cs.drop 1 else cs, p.line⟩
    let r ← if array then do
        let ']' :: tail := q.rest | throw (expected q "a right bracket")
        endLine ⟨tail, q.line⟩
      else endLine q
    let (sub, after) ← assignments budget budget r
    -- Arrays of tables cannot inhabit any of the recognized schema slots.
    let v : Val := if array then .seq [.obj true sub] else .obj true sub
    let next ← insertPath p.line true path path v fs
    sections budget k after next
  | _, _ => throw (expected p "a left bracket")

private def document (input : String) : Except String Fields := do
  let cs := (input.replace "\r\n" "\n").toList
  let start := if cs.head? == some (Char.ofNat 0xfeff) then cs.drop 1 else cs
  let budget := 2 * start.length + 2
  let (fs, p) ← assignments budget budget (trivia start 1)
  sections budget budget p fs

private def describe : Val → String
  | .str s => "string " ++ reprStr s
  | .int n => s!"integer `{n}`"
  | .seq _ => "sequence"
  | .obj _ _ | .inlineMap _ => "map"
  | .other desc => desc

private def wrong (path : List String) (v : Val) (wanted : String) :=
  forKey ("invalid type: " ++ describe v ++ ", expected " ++ wanted) path

private def duplicate (path : List String) (k : String) :=
  forKey s!"duplicate field `{k}`" path

private def asString (path : List String) (v : Val) : Except String String :=
  match v with
  | .str s => .ok s
  | _ => .error (wrong path v "a string")

private def asTags (path : List String) (v : Val) : Except String (List String) :=
  match v with
  | .seq xs => xs.mapM (asString path)
  | _ => .error (wrong path v "a sequence")

private def narrow (path : List String) (inlineValue : Bool) (k : String) : List String :=
  if inlineValue then path else path ++ [k]

private def asFields (path : List String) (v : Val) (wanted : String) :
    Except String (Fields × Bool) :=
  match v with
  | .obj _ fields => .ok (fields,false)
  | .inlineMap fields => .ok (fields,true)
  | _ => .error (wrong path v wanted)

private def decodeScript (path : List String) (name : String) (v : Val) : Except String Script := do
  if let .seq xs := v then
    if let x :: _ := xs then
      let _ ← asString path x
    if let some x := xs[3]? then
      let _ ← asTags path x
    throw (forKey s!"invalid length {xs.length}, expected struct Script with 4 elements" path)
  let (fields, nested) ← asFields path v "struct Script"
  let mut command := none
  let mut description := none
  let mut tags := none
  for (k,x) in fields.reverse do
    match k with
    | "command" =>
      if command.isSome then throw (duplicate path k)
      command := some (← asString (narrow path nested k) x)
    | "description" =>
      if description.isSome then throw (duplicate path k)
      description := some (← asString (narrow path nested k) x)
    | "tags" =>
      if tags.isSome then throw (duplicate path k)
      tags := some (← asTags (narrow path nested k) x)
    | _ => pure ()
  let some cmd := command | throw (forKey "missing field `command`" path)
  return {name, command := cmd, description, tags}

private def decodeScripts (v : Val) : Except String (List Script) := do
  let (fields, nested) ← asFields ["scripts"] v "map is expected"
  let mut scripts : List Script := []
  for (name, x) in fields.reverse do
    let script ← decodeScript (narrow ["scripts"] nested name) name x
    scripts := script :: scripts.filter (fun s => s.name != name)
  return scripts.reverse

private def decodeDefault (v : Val) : Except String (Option Nat × Option (List String)) := do
  if let .seq xs := v then
    if let x :: _ := xs then
      let _ ← asTags ["default"] x
    if let some x := xs[1]? then throw (wrong ["default"] x "usize")
    throw (forKey s!"invalid length {xs.length}, expected struct ConfigDefaultOpts with 2 elements" ["default"])
  let (fields,nested) ← asFields ["default"] v "struct ConfigDefaultOpts"
  let mut width := none
  let mut interp := none
  for (k, x) in fields.reverse do
    let path := narrow ["default"] nested k
    if k == "interpreter" then
      if interp.isSome then throw (duplicate ["default"] k)
      interp := some (← asTags path x)
    if k == "command_width" then
      if width.isSome then throw (duplicate ["default"] k)
      let .int n := x | throw (wrong path x "usize")
      if n < 0 then throw (forKey ("invalid value: " ++ describe x ++ ", expected usize") path)
      width := some n.toNat
  return (width,interp)

/-- Read a pier.toml document, returning only the diagnostic suffix on error. -/
def parse (input : String) : Except String Config := do
  let fs ← document input
  let mut scripts := none
  let mut defaults := none
  for (k, v) in fs.reverse do
    match k with
    | "scripts" =>
      if scripts.isSome then throw (duplicate [] k)
      scripts := some (← decodeScripts v)
    | "default" =>
      if defaults.isSome then throw (duplicate [] k)
      defaults := some (← decodeDefault v)
    | _ => pure ()
  let (commandWidth, interpreter) := defaults.getD (none,none)
  return {scripts := scripts.getD [], commandWidth, interpreter}

end Pier.Toml
