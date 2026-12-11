import Std
namespace Xq.CssLex

inductive Part where
  | word (s : String)
  | quoted (s : String)
  | sym (c : Char)
  | ws
  | box (openChar : Char) (parts : List Part)
  deriving Inhabited

def space (c : Char) :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '\x0c'

def nameChar (c : Char) :=
  c.isAlphanum || c == '-' || c == '_' || c.toNat >= 128

def hexVal (c : Char) : Option Nat :=
  if '0' <= c && c <= '9' then some (c.toNat - 48)
  else if 'a' <= c.toLower && c.toLower <= 'f' then some (c.toLower.toNat - 87)
  else none

def unescape (cs : List Char) : Option (Char × List Char) := do
  let c :: tail := cs | none
  if (hexVal c).isNone then
    if c == '\n' || c == '\r' || c == '\x0c' then none else some (c,tail)
  else
    let ds := (cs.take 6).takeWhile fun d => (hexVal d).isSome
    let i := ds.foldl (fun n d => 16 * n + (hexVal d).getD 0) 0
    let tail := cs.drop ds.length
    let rest := match tail with
      | '\r' :: '\n' :: xs => xs
      | w :: xs => if space w then xs else tail
      | [] => []
    let ch := if i == 0 || i > 0x10ffff || (0xd800 <= i && i <= 0xdfff) then '�' else Char.ofNat i
    some (ch, rest)

def identLoop : Nat → List Char → List Char → Option (String × List Char)
  | 0, _, _ => none
  | k+1, '\\' :: rest, acc => do
    let (c,cs) ← unescape rest
    identLoop k cs (c::acc)
  | k+1, c :: rest, acc =>
    if nameChar c then identLoop k rest (c::acc) else some (String.ofList acc.reverse,c::rest)
  | _+1, [], acc => some (String.ofList acc.reverse,[])

def stringLoop (q : Char) : Nat → List Char → List Char → Option (String × List Char)
  | 0, _, _ | _, [], _ => none
  | k+1, '\\' :: '\r' :: '\n' :: rest, acc => stringLoop q k rest acc
  | k+1, '\\' :: c :: rest, acc =>
    if c == '\n' || c == '\r' || c == '\x0c' then stringLoop q k rest acc else do
      let (v,cs) ← unescape (c::rest)
      stringLoop q k cs (v::acc)
  | k+1, c :: rest, acc =>
    if c == q then some (String.ofList acc.reverse,rest)
    else if c == '\n' || c == '\r' || c == '\x0c' then none
    else stringLoop q k rest (c::acc)

def pastComment : List Char → Option (List Char)
  | '*' :: '/' :: rest => some rest
  | _ :: rest => pastComment rest
  | [] => none

def rxChars (endChar : Char) : List Char → Bool → Nat → List Char → Option (String × List Char)
  | [], _, _, _ => none
  | '\\' :: d :: cs, inside, depth, rev => rxChars endChar cs inside depth (d :: '\\' :: rev)
  | c :: cs, inside, depth, rev =>
    if inside then rxChars endChar cs (c != ']') depth (c::rev)
    else if c == endChar && depth == 0 then some (String.ofList rev.reverse,cs)
    else if c == '[' then rxChars endChar cs true depth (c::rev)
    else if c == '(' then rxChars endChar cs false (depth+1) (c::rev)
    else if c == ')' then rxChars endChar cs false (depth-1) (c::rev)
    else rxChars endChar cs false depth (c::rev)

def isRxFn : List Part → Bool
  | .word s :: .sym ':' :: _ => s.toLower == "matches" || s.toLower == "matchesown"
  | _ => false

abbrev Blocks := List (Char × List Part)

def lexLoop : Nat → List Char → List Part → Blocks → Option (List Part)
  | 0, _, _, _ => none
  | _+1, [], acc, stack => if stack.isEmpty then some acc.reverse else none
  | k+1, '/' :: '*' :: xs, acc, stack => do
    let rest ← pastComment xs
    lexLoop k rest acc stack
  | k+1, c :: cs, acc, stack => do
    if space c then
      lexLoop k (cs.dropWhile space) (.ws :: acc) stack
    else if nameChar c || c == '\\' then
      let (s,cs') ← identLoop (k+2) (c::cs) []
      lexLoop k cs' (.word s :: acc) stack
    else if c == '"' || c == '\'' then
      let (s,cs') ← stringLoop c (k+1) cs []
      lexLoop k cs' (.quoted s :: acc) stack
    else if c == '(' && isRxFn acc then
      let (pat,rs) ← rxChars ')' cs false 0 []
      lexLoop k rs (.box '(' [.quoted pat.trimAscii.toString] :: acc) stack
    else if c == '#' && cs.head? == some '=' then
      let ('[',outer) :: up := stack | none
      let (pat,rs) ← rxChars ']' (cs.drop 1) false 0 []
      let inner := (.quoted pat.trimAscii.toString :: .sym '=' :: .sym '#' :: acc).reverse
      lexLoop k rs (.box '[' inner :: outer) up
    else if c == '(' || c == '[' then
      lexLoop k cs [] ((c,acc)::stack)
    else if c == ')' || c == ']' then
      let (op,outer) :: up := stack | none
      if (c == ')') != (op == '(') then none
      else lexLoop k cs (.box op acc.reverse :: outer) up
    else lexLoop k cs (.sym c :: acc) stack

def lex (s : String) := lexLoop (s.length+1) s.toList [] []

def isWs : Part → Bool | .ws => true | _ => false

def trim (ps : List Part) := ((ps.dropWhile isWs).reverse.dropWhile isWs).reverse

mutual
def spell : Part → String
  | .word s | .quoted s => s
  | .sym c => String.singleton c
  | .ws => " "
  | .box c ps => String.singleton c ++ spellAll ps ++ (if c == '(' then ")" else "]")
def spellAll : List Part → String
  | [] => ""
  | p :: ps => spell p ++ spellAll ps
end

def groups (ps : List Part) : List (List Part) :=
  let rec go (xs : List Part) (chunk : List Part) (acc : List (List Part)) :=
    match xs with
    | [] => (chunk.reverse :: acc).reverse
    | .sym ',' :: rest => go rest [] (chunk.reverse :: acc)
    | x :: rest => go rest (x::chunk) acc
  go ps [] []

end Xq.CssLex
