import LojitaCtx.Posix.Types
namespace Surgeon.PluginJson

-- A size- and depth-limited JSON codec. No Lean frontend or foreign parser.
inductive Value where
  | str (value : String)
  | obj (fields : List (String × Value))
  | arr (items : List Value)
  | atom (spelling : String)
  deriving Inhabited

private inductive Token where
  | punct (c : Char)
  | str (s : String)
  | atom (s : String)
  deriving BEq

private def space (c : Char) := [' ', '\n', '\r', '\t'].contains c
private def punct (c : Char) := ['[', ']', '{', '}', ':', ','].contains c
private def digit (c : Char) := c >= '0' && c <= '9'

private def hex (c : Char) : Option Nat :=
  if digit c then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def unit4 (a b c d : Char) : Option Nat := do
  return (((← hex a)*16 + (← hex b))*16 + (← hex c))*16 + (← hex d)

private def unescape : Char → Option Char
  | '"' => some '"' | '\\' => some '\\' | '/' => some '/'
  | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n' | 'r' => some '\r' | 't' => some '\t'
  | _ => none

private def quoted : List Char → List Char → Option (String × List Char)
  | [], _ => none
  | '"' :: rest, acc => some (String.ofList acc.reverse, rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest, acc => do
    let n ← unit4 a b c d
    if 0xD800 ≤ n && n < 0xDC00 then
      let '\\' :: 'u' :: u :: v :: w :: x :: tail := rest | none
      let m ← unit4 u v w x
      if m < 0xDC00 || 0xE000 ≤ m then none else
        quoted tail (Char.ofNat (0x10000 + (n-0xD800)*1024 + (m-0xDC00)) :: acc)
    else if 0xDC00 ≤ n && n < 0xE000 then none
    else quoted rest (Char.ofNat n :: acc)
  | '\\' :: c :: rest, acc => do quoted rest ((← unescape c) :: acc)
  | c :: rest, acc =>
    if c.toNat < 32 || c == '\\' then none else quoted rest (c :: acc)
termination_by structural cs _ => cs

private def digits1 : List Char → Option (List Char)
  | c :: cs => if digit c then some (cs.dropWhile digit) else none
  | [] => none

private def number (chars : List Char) : Bool := Id.run do
  let cs := if chars.head? == some '-' then chars.drop 1 else chars
  let some integral := (match cs with | '0' :: r => some r | r => digits1 r) | return false
  let some fraction := (match integral with | '.' :: r => digits1 r | r => some r) | return false
  match fraction with
  | [] => return true
  | e :: r =>
    if e != 'E' && e != 'e' then return false
    let r := match r with | '+' :: t | '-' :: t => t | t => t
    return digits1 r == some []

private def lex : Nat → List Char → List Token → Option (List Token)
  | _, [], ts => some ts.reverse
  | 0, _ :: _, _ => none
  | n+1, c :: cs, ts => do
    if space c then lex n cs ts
    else if punct c then lex n cs (.punct c :: ts)
    else if c == '"' then
      let (s, rest) ← quoted cs []
      lex n rest (.str s :: ts)
    else
      let ok := fun x => !space x && !punct x && x != '"'
      let name := c :: cs.takeWhile ok
      let s := String.ofList name
      if s == "null" || s == "true" || s == "false" || number name then
        lex n (cs.dropWhile ok) (.atom s :: ts)
      else none

private abbrev Parser (α : Type) := List Token → Option (α × List Token)

private def seqAux (readElem : Parser α) (close : Char) :
    Nat → List Token → List α → Option (List α × List Token)
  | 0, _, _ => none
  | n+1, ts, acc => do
    let (x, rest) ← readElem ts
    match rest with
    | .punct c :: tail =>
      if c == close then some ((x :: acc).reverse, tail)
      else if c == ',' then seqAux readElem close n tail (x :: acc)
      else none
    | _ => none

private def sequenceOf (readElem : Parser α) (close : Char) (limit : Nat) : Parser (List α)
  | .punct c :: rest => if c == close then some ([], rest)
      else seqAux readElem close limit (.punct c :: rest) []
  | ts => seqAux readElem close limit ts []

private def field (readVal : Parser Value) : Parser (String × Value)
  | .str k :: .punct ':' :: rest => do
    let (v, tail) ← readVal rest
    return ((k,v), tail)
  | _ => none

private def parseVal : Nat → Parser Value
  | 0, _ => none
  | _+1, .str s :: r => some (.str s, r)
  | _+1, .atom s :: r => some (.atom s, r)
  | n+1, .punct '[' :: ts => do
    let (items, r) ← sequenceOf (parseVal n) ']' 4096 ts
    return (.arr items, r)
  | n+1, .punct '{' :: ts => do
    let (fs, r) ← sequenceOf (field (parseVal n)) '}' 128 ts
    let keys := fs.map Prod.fst
    if keys.eraseDups.length != keys.length then none else return (.obj fs, r)
  | _+1, _ => none

def parse (byteLimit : Nat) (s : String) : Option Value := do
  if s.utf8ByteSize > byteLimit then none else
    let cs := s.toList
    let ts ← lex cs.length cs []
    let (v, []) ← parseVal 32 ts | none
    return v

def Value.get? (j : Value) (key : String) : Option Value :=
  match j with
  | .obj fs => (fs.find? fun kv => kv.1 == key).map Prod.snd
  | _ => none

def Value.asString : Value → Option String
  | .str s => some s
  | _ => none

private def escape (out : String) (c : Char) : String :=
  match c with
  | '"' => out ++ "\\\"" | '\\' => out ++ "\\\\"
  | '\n' => out ++ "\\n" | '\t' => out ++ "\\t" | '\r' => out ++ "\\r"
  | _ =>
    if c.toNat < 32 then
      ((out ++ "\\u00").push (c.toNat / 16).digitChar).push (c.toNat % 16).digitChar
    else out.push c

private def putString (out s : String) : String :=
  (s.toList.foldl escape (out.push '"')).push '"'

mutual
  private def put (out : String) : Value → String
    | .str s => putString out s
    | .atom s => out ++ s
    | .arr xs => (putItems (out.push '[') xs).push ']'
    | .obj fs => (putFields (out.push '{') fs).push '}'
  termination_by structural v => v

  private def putItems (out : String) : List Value → String
    | [] => out
    | v :: rest =>
      let out := put out v
      if rest.isEmpty then out else putItems (out.push ',') rest
  termination_by structural xs => xs

  private def putFields (out : String) : List (String × Value) → String
    | [] => out
    | (k,v) :: rest =>
      let out := put ((putString out k).push ':') v
      if rest.isEmpty then out else putFields (out.push ',') rest
  termination_by structural fs => fs
end

def render (j : Value) := put "" j

end Surgeon.PluginJson
