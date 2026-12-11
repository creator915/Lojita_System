import Std.Data.HashMap.Basic
namespace Cheat.SheetYaml

/-- Nodes retain source lines for diagnostics; plain scalars retain their original
    spelling (e.g. a tag named "0x10" is not converted to decimal). -/
inductive Node where
  | atom (line : Nat) (value tag : String)
  | seqn (line : Nat) (items : List Node)
  | mapn (line : Nat) (entries : List (Nat × String × Node))
  | anchored (line : Nat) (name : String) (value : Node)
  | refn (line : Nat) (name : String)
  deriving Inhabited

def Node.line : Node → Nat
  | .atom l .. | .seqn l .. | .mapn l .. | .anchored l .. | .refn l .. => l

def nullNode (line : Nat) := Node.atom line "" "null"

def trim (s : String) := s.trimAscii.toString

def yamlError (mark : Nat) (msg : String) :=
  "yaml: " ++ (if mark == 0 then "" else "line " ++ toString mark ++ ": ") ++ msg

def tokenError (ln : Nat) (msg : String) := yamlError (if ln == 1 then 0 else ln) msg

def resolvedTag (s : String) : String := Id.run do
  if ["", "~", "null", "Null", "NULL"].contains s then return "null"
  if ["true", "True", "TRUE", "false", "False", "FALSE"].contains s then return "bool"
  let n := (((s.dropPrefix "-").toString.dropPrefix "+").toString).replace "_" ""
  if n.toNat?.isSome then
    if n.startsWith "0" && n.length > 1 && (n.contains '8' || n.contains '9') then return "float"
    return "int"
  if n.length > 2 then
    let tail := (n.drop 2).toString.toList
    if (n.startsWith "0x" || n.startsWith "0X") && tail.all (fun c => c.isDigit || ('a' ≤ c.toLower && c.toLower ≤ 'f')) then return "int"
    if (n.startsWith "0o" || n.startsWith "0O") && tail.all (fun c => '0' ≤ c && c ≤ '7') then return "int"
    if (n.startsWith "0b" || n.startsWith "0B") && tail.all (fun c => c == '0' || c == '1') then return "int"
  if [".inf", ".Inf", ".INF", ".nan", ".NaN", ".NAN"].contains n then return "float"
  if (n.contains '.' || n.contains 'e' || n.contains 'E') &&
      n.toList.any Char.isDigit && n.toList.all (fun c => c.isDigit || ['.', 'e', 'E', '+', '-'].contains c) then return "float"
  if s.length >= 10 && (s.take 4).toString.toList.all Char.isDigit &&
      s.toList[4]? == some '-' && s.toList[7]? == some '-' then return "timestamp"
  return "str"

structure Cur where
  cs : List Char
  line : Nat

def bump (p : Cur) : Cur :=
  match p.cs with
  | [] => p
  | c :: cs => ⟨cs, if c == '\n' then p.line + 1 else p.line⟩

private def skipAux (ln : Nat) (comment : Bool) : List Char → Cur
  | [] => ⟨[], ln⟩
  | c :: cs =>
    if c == '\n' then skipAux (ln+1) false cs
    else if comment || c == '#' then skipAux ln true cs
    else if c.isWhitespace then skipAux ln false cs
    else ⟨c :: cs, ln⟩

def skipFlow (p : Cur) := skipAux p.line false p.cs

def reserved (c : Char) := ['[', ']', '{', '}', ','].contains c

private def colonEnds (cs : List Char) (flow : Bool) :=
  match cs with
  | [] => true
  | c :: _ => c.isWhitespace || (flow && reserved c)

private def plainAux (flow : Bool) (acc : List Char) (ln : Nat) (afterWs : Bool) :
    List Char → (String × Cur)
  | [] => (trim (String.ofList acc.reverse), ⟨[], ln⟩)
  | c :: cs =>
    if (c == '#' && afterWs) || (flow && reserved c) || (!flow && c == '\n') ||
        (c == ':' && colonEnds cs flow) then
      (trim (String.ofList acc.reverse), ⟨c :: cs, ln⟩)
    else plainAux flow (c :: acc) (if c == '\n' then ln+1 else ln) c.isWhitespace cs

/-- Fold physical newlines inside flow scalars while retaining intra-line spacing. -/
def foldFlow (s : String) : String := Id.run do
  if !s.contains '\n' then return s
  let lines := s.splitOn "\n"
  let mut acc := (lines.headD "").trimAsciiEnd.toString
  let mut empty := 0
  for line in lines.drop 1 do
    let t := line.trimAscii.toString
    if t.isEmpty then empty := empty+1
    else
      acc := acc ++ (if empty == 0 then " " else String.ofList (List.replicate empty '\n')) ++ t
      empty := 0
  return acc

private def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat-'0'.toNat)
  else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (10+c.toLower.toNat-'a'.toNat)
  else none

private def escape? : Char → Option Char
  | '0' => some (Char.ofNat 0)
  | 'a' => some (Char.ofNat 7)
  | 'b' => some (Char.ofNat 8)
  | 't' | '\t' => some '\t'
  | 'n' => some '\n'
  | 'v' => some (Char.ofNat 11)
  | 'f' => some (Char.ofNat 12)
  | 'r' => some '\r'
  | 'e' => some (Char.ofNat 27)
  | ' ' => some ' '
  | '"' => some '"'
  | '/' => some '/'
  | '\\' => some '\\'
  | 'N' => some (Char.ofNat 133)
  | '_' => some (Char.ofNat 160)
  | 'L' => some (Char.ofNat 0x2028)
  | 'P' => some (Char.ofNat 0x2029)
  | _ => none

private def quoteAux (quote : Char) : Nat → Nat → List Char → List Char → Except String (String × Cur)
  | 0, ln, _, _ => .error (tokenError ln "found unexpected end of stream")
  | _+1, ln, [], _ => .error (tokenError ln "found unexpected end of stream")
  | n+1, ln, c::cs, acc => do
    if c == quote then
      if quote == '\'' && cs.head? == some '\'' then
        quoteAux quote n ln (cs.drop 1) ('\''::acc)
      else pure (String.ofList acc.reverse, ⟨cs,ln⟩)
    else if quote == '"' && c == '\\' then
      match cs with
      | [] => throw (tokenError ln "found unexpected end of stream")
      | e::es =>
        if e == '\n' then quoteAux quote n (ln+1) (es.dropWhile (fun x => x == ' ' || x == '\t')) acc
        else if ['x', 'u', 'U'].contains e then
          let count := if e == 'x' then 2 else if e == 'u' then 4 else 8
          let digits := (es.take count).filterMap hexDigit?
          if digits.length != count then throw (tokenError ln "did not find expected hexadecimal number")
          let num := digits.foldl (fun a d => a*16+d) 0
          if num > 0x10ffff || (num >= 0xd800 && num <= 0xdfff) then
            throw (tokenError ln "found invalid Unicode character escape code")
          quoteAux quote n ln (es.drop count) (Char.ofNat num :: acc)
        else match escape? e with
          | none => throw (tokenError ln "found unknown escape character")
          | some x => quoteAux quote n ln es (x::acc)
    else if c == '\n' then
      let blank := cs.takeWhile Char.isWhitespace
      let k := blank.count '\n'
      let sep := if k == 0 then [' '] else List.replicate k '\n'
      quoteAux quote n (ln+1+k) (cs.drop blank.length) (sep ++ acc.dropWhile (fun x => x == ' ' || x == '\t'))
    else quoteAux quote n ln cs (c::acc)

def quoted (p : Cur) (quote : Char) :=
  quoteAux quote (p.cs.length+1) p.line (p.cs.drop 1) []

def sigilName (cs : List Char) : String × List Char :=
  let name := cs.takeWhile (fun c => !c.isWhitespace && !reserved c)
  (String.ofList name, cs.drop name.length)

private def keyName : Node → String
  | .atom _ s _ => s
  | _ => ""

private def expectedNode (p : Cur) := yamlError (p.line-1) "did not find expected node content"

private def expectedComma (opening : Nat) (p : Cur) (endSym : String) :=
  yamlError (if opening == 1 then p.line - 1 else opening - 1)
    ("did not find expected ',' or '" ++ endSym ++ "'")

def leadingJunk (c : Char) := c == '@' || c.toNat == 96 || c == '%'

def setTag (tag : String) : Node → Node
  | .atom l s t => .atom l s (if tag.startsWith "!!" then (tag.drop 2).toString else if tag == "!" then "str" else t)
  | n => n

mutual
  def inlineVal : Nat → Cur → Bool → Except String (Node × Cur)
    | 0, p, _ => .error (expectedNode p)
    | n+1, p, flow => do
      match p.cs with
      | [] => throw (expectedNode p)
      | c::cs =>
        let valStart := p.line
        if c == '\'' || c == '"' then
          let (s,q) ← quoted p c
          return (.atom valStart s "str", q)
        if c == '[' then return ← seqItems n valStart (skipFlow (bump p)) [] true
        if c == '{' then return ← mapEntries n valStart (skipFlow (bump p)) [] true
        if c == '&' || c == '*' || c == '!' then
          let (name, rest) := sigilName cs
          if name.isEmpty && c != '!' then
            throw (tokenError valStart "did not find expected alphabetic or numeric character")
          let endp : Cur := ⟨rest,valStart⟩
          if c == '*' then return (.refn valStart name, endp)
          let q : Cur := ⟨rest.dropWhile (fun x => x == ' ' || x == '\t'), valStart⟩
          let (v, r) ← if q.cs.isEmpty || q.cs.head? == some '\n' then
            pure (nullNode valStart, q)
          else inlineVal n q flow
          return (if c == '&' then .anchored valStart name v else setTag ("!" ++ name) v, r)
        if leadingJunk c then throw (tokenError valStart "found character that cannot start any token")
        if reserved c || (c == ':' && colonEnds cs flow) || (flow && c == '-' && colonEnds cs true) then
          throw (expectedNode p)
        let (s,q) := plainAux flow [] p.line true p.cs
        let s := foldFlow s
        return (.atom valStart s (resolvedTag s), q)

  def seqItems : Nat → Nat → Cur → List Node → Bool → Except String (Node × Cur)
    | 0, _, p, _, _ => .error (expectedNode p)
    | n+1, opening, p, acc, start => do
      if p.cs.head? == some ']' then return (.seqn opening acc.reverse, bump p)
      if !start then
        if p.cs.head? != some ',' then throw (expectedComma opening p "]")
        return ← seqItems n opening (skipFlow (bump p)) acc true
      let (v, endp) ← inlineVal n p true
      let q := skipFlow endp
      if q.cs.head? == some ':' then
        if q.line != p.line then throw (expectedComma opening q "]")
        let rhs := skipFlow (bump q)
        let (w,z) ← if rhs.cs.head? == some ',' || rhs.cs.head? == some ']' then
          pure (nullNode p.line, rhs)
        else inlineVal n rhs true
        return ← seqItems n opening (skipFlow z) (.mapn p.line [(p.line,keyName v,w)]::acc) false
      seqItems n opening q (v::acc) false

  def mapEntries : Nat → Nat → Cur → List (Nat × String × Node) → Bool → Except String (Node × Cur)
    | 0, _, p, _, _ => .error (expectedNode p)
    | n+1, opening, p, acc, start => do
      if p.cs.head? == some '}' then return (.mapn opening acc.reverse, bump p)
      if !start then
        if p.cs.head? != some ',' then throw (expectedComma opening p "}")
        return ← mapEntries n opening (skipFlow (bump p)) acc true
      let (key, z) ← inlineVal n p true
      let q := skipFlow z
      let (w,r) ← if q.cs.head? != some ':' then pure (nullNode p.line, q)
        else
          let rhs := skipFlow (bump q)
          if rhs.cs.head? == some ',' || rhs.cs.head? == some '}' then pure (nullNode p.line, rhs)
          else inlineVal n rhs true
      mapEntries n opening (skipFlow r) ((p.line, keyName key, w)::acc) false
end

end Cheat.SheetYaml
