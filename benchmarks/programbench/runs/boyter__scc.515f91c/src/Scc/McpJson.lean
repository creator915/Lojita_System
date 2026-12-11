import LojitaCtx.Posix.Types
namespace Scc.McpJson

open LojitaCtx.Posix

-- Numbers retain their spelling, including for JSON-RPC IDs. Objects retain
-- field order so the indented text inside a tool result is reproducible.
inductive Value where
  | null
  | bool (v : Bool)
  | num (lexeme : String)
  | str (v : String)
  | arr (items : List Value)
  | obj (fields : List (String × Value))
  deriving Inhabited

def Value.get? (v : Value) (key : String) : Option Value :=
  match v with
  | .obj fs => (fs.reverse.find? (fun p => p.1 == key)).map Prod.snd
  | _ => none

def Value.get (v : Value) (key : String) : Value := (v.get? key).getD .null

def Value.stringD (v : Value) (d : String := "") : String :=
  match v with | .str s => s | _ => d

def Value.trueValue : Value → Bool
  | .bool b => b
  | _ => false

def natVal (n : Nat) : Value := .num (toString n)

private def hexDigit (n : Nat) := Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def quoteInto (out s : String) : String :=
  let out := s.foldl (fun acc c =>
    match c.toNat with
    | 8 => acc ++ "\\b"
    | 9 => acc ++ "\\t"
    | 10 => acc ++ "\\n"
    | 12 => acc ++ "\\f"
    | 13 => acc ++ "\\r"
    | 34 => acc ++ "\\\""
    | 92 => acc ++ "\\\\"
    | n =>
      if n < 32 || n == 38 || n == 60 || n == 62 || n == 0x2028 || n == 0x2029 then
        acc ++ String.ofList ['\\', 'u', hexDigit (n / 4096), hexDigit (n / 256 % 16),
          hexDigit (n / 16 % 16), hexDigit (n % 16)]
      else acc.push c) (out.push '"')
  out.push '"'

private def indent (out : String) (pretty : Bool) (d : Nat) :=
  if pretty then out.push '\n' ++ String.ofList (List.replicate (2*d) ' ') else out

mutual
  private def emit (v : Value) (out : String) (p : Bool) (d : Nat) : String :=
    match v with
    | .null => out ++ "null"
    | .bool b => out ++ (if b then "true" else "false")
    | .num s => out ++ s
    | .str s => quoteInto out s
    | .arr xs =>
      let out := emitItems xs (out.push '[') p (d+1) true
      (if xs.isEmpty then out else indent out p d).push ']'
    | .obj fs =>
      let out := emitFields fs (out.push '{') p (d+1) true
      (if fs.isEmpty then out else indent out p d).push '}'
  termination_by structural v

  private def emitItems (xs : List Value) (out : String) (p : Bool) (d : Nat) (first : Bool) : String :=
    match xs with
    | [] => out
    | x :: rest =>
      let out := indent (if first then out else out.push ',') p d
      emitItems rest (emit x out p d) p d false
  termination_by structural xs

  private def emitFields (fs : List (String × Value)) (out : String) (p : Bool) (d : Nat)
      (first : Bool) : String :=
    match fs with
    | [] => out
    | (k, v) :: rest =>
      let out := quoteInto (indent (if first then out else out.push ',') p d) k
      let out := if p then out ++ ": " else out.push ':'
      emitFields rest (emit v out p d) p d false
  termination_by structural fs
end

def render (v : Value) (pretty : Bool := false) : String := emit v "" pretty 0

private inductive Tok where
  | openObj | closeObj | openArr | closeArr | colon | comma
  | lit (v : Value)

private def delim : Char → Option Tok
  | '{' => some .openObj | '}' => some .closeObj
  | '[' => some .openArr | ']' => some .closeArr
  | ':' => some .colon | ',' => some .comma
  | _ => none

private def unescape : Char → Option Char
  | '"' => some '"' | '\\' => some '\\' | '/' => some '/'
  | 'b' => some (Char.ofNat 8) | 'f' => some (Char.ofNat 12)
  | 'n' => some '\n' | 'r' => some '\r' | 't' => some '\t'
  | _ => none

private def nibble (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def hex4 (a b c d : Char) : Option Nat := do
  return (← nibble a)*4096 + (← nibble b)*256 + (← nibble c)*16 + (← nibble d)

private def digits (cs : List Char) : Option (List Char) := do
  let c :: rest := cs | none
  if c.isDigit then some (rest.dropWhile Char.isDigit) else none

private def numberEnd (cs : List Char) : Option (List Char) := do
  let cs := match cs with | '-' :: rs => rs | rs => rs
  let cs ← match cs with
    | '0' :: rs => some rs
    | rs => digits rs
  let cs ← match cs with
    | '.' :: rs => digits rs
    | rs => some rs
  match cs with
  | 'e' :: rs | 'E' :: rs =>
    match rs with
    | '+' :: tail | '-' :: tail => digits tail
    | tail => digits tail
  | rs => some rs

private def finishAtom (s : String) (acc : List Tok) : Option (List Tok) :=
  match s with
  | "" => some acc
  | "true" => some (.lit (.bool true) :: acc)
  | "false" => some (.lit (.bool false) :: acc)
  | "null" => some (.lit .null :: acc)
  | _ => match numberEnd s.toList with
    | some [] => some (.lit (.num s) :: acc)
    | _ => none

private inductive Lex where
  | bare (atom : String)
  | quoted (s : String) (high : Option Nat)

private def flushHigh (s : String) (high : Option Nat) : String :=
  if high.isSome then s.push (Char.ofNat 65533) else s

private def addUnit (s : String) (high : Option Nat) (u : Nat) : Lex :=
  if 0xD800 ≤ u && u < 0xDC00 then .quoted (flushHigh s high) (some u)
  else if 0xDC00 ≤ u && u < 0xE000 then
    let cp := high.elim 65533 (fun hi => 65536 + (hi - 0xD800)*1024 + (u - 0xDC00))
    .quoted (s.push (Char.ofNat cp)) none
  else .quoted ((flushHigh s high).push (Char.ofNat u)) none

private def lex (cs : List Char) (state : Lex) (acc : List Tok) : Option (List Tok) := do
  match cs, state with
  | [], .bare atom => return (← finishAtom atom acc).reverse
  | [], .quoted .. => none
  | c :: rest, .bare atom =>
    if c == '"' then lex rest (.quoted "" none) (← finishAtom atom acc)
    else if let some t := delim c then lex rest (.bare "") (t :: (← finishAtom atom acc))
    else if c == ' ' || c == '\t' || c == '\r' || c == '\n' then lex rest (.bare "") (← finishAtom atom acc)
    else lex rest (.bare (atom.push c)) acc
  | '"' :: rest, .quoted s high => lex rest (.bare "") (.lit (.str (flushHigh s high)) :: acc)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest, .quoted s high =>
    lex rest (addUnit s high (← hex4 a b c d)) acc
  | '\\' :: c :: rest, .quoted s high =>
    lex rest (.quoted ((flushHigh s high).push (← unescape c)) none) acc
  | c :: rest, .quoted s high =>
    if c.toNat < 32 then none else lex rest (.quoted ((flushHigh s high).push c) none) acc
termination_by structural cs

private inductive Frame where
  | arr (rev : List Value)
  | obj (key : String) (rev : List (String × Value))

private inductive Cursor where
  | value (stack : List Frame)
  | firstItem (stack : List Frame)
  | key (first : Bool) (rev : List (String × Value)) (stack : List Frame)
  | colon (stack : List Frame)
  | afterValue (v : Value) (stack : List Frame)

private def startVal (stack : List Frame) : Tok → Option Cursor
  | .lit v => some (.afterValue v stack)
  | .openArr => some (.firstItem stack)
  | .openObj => some (.key true [] stack)
  | _ => none

private def consume : Cursor → Tok → Option Cursor
  | .value st, t => startVal st t
  | .firstItem st, .closeArr => some (.afterValue (.arr []) st)
  | .firstItem st, t => startVal (.arr [] :: st) t
  | .key true _ st, .closeObj => some (.afterValue (.obj []) st)
  | .key _ rev st, .lit (.str k) => some (.colon (.obj k rev :: st))
  | .colon st, .colon => some (.value st)
  | .afterValue v (.arr rev :: st), .comma => some (.value (.arr (v::rev) :: st))
  | .afterValue v (.arr rev :: st), .closeArr => some (.afterValue (.arr (v::rev).reverse) st)
  | .afterValue v (.obj k rev :: st), .comma => some (.key false ((k,v)::rev) st)
  | .afterValue v (.obj k rev :: st), .closeObj => some (.afterValue (.obj ((k,v)::rev).reverse) st)
  | _, _ => none

def parse (s : String) : Option Value := do
  let ts ← lex s.toList (.bare "") []
  match ← ts.foldlM consume (.value []) with
  | .afterValue v [] => some v
  | _ => none

def parseBytes (bs : Bytes) : Option Value := (String.fromUTF8? bs.toByteArray).bind parse

end Scc.McpJson

