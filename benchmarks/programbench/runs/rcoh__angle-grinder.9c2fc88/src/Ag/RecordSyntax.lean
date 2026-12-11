import Ag.Types
namespace Ag.RecordSyntax

open Ag.Types

def identChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '@' || c.toNat > 127

def headWord (s : String) : String × String :=
  let cs := chars s
  (str (cs.takeWhile identChar), trim (str (cs.dropWhile identChar)))

private def quote (c : Char) := c == '"' || c == '\''

private def unescape (q c : Char) (rev : List Char) : List Char :=
  if c == q || c == '\\' || quote c then c :: rev
  else if c == 'n' then '\n' :: rev else if c == 'r' then '\r' :: rev
  else if c == 't' then '\t' :: rev else c :: '\\' :: rev

private def quotedTail (q : Char) : List Char → List Char → Option (String × List Char)
  | '\\' :: c :: cs, acc => quotedTail q cs (unescape q c acc)
  | c :: cs, acc =>
    if c == q then some (str acc.reverse, cs) else quotedTail q cs (c :: acc)
  | [], _ => none

def quoted? : List Char → Option (String × List Char)
  | q :: cs => if quote q then quotedTail q cs [] else none
  | [] => none

def quoteDiag (s : String) : Diag := {
  msg := "expecting a quoted string", frag := str (s.toList.takeWhile (!·.isWhitespace))
  helps := ["Enclose the text in a single or double-quoted string"] }

def readQuoted (s : String) : Except Diag (String × String) :=
  match quoted? s.toList with
  | some (v, cs) => .ok (v, trim (str cs))
  | none => .error (quoteDiag s)

-- Split arguments at top-level commas and whitespace. Preserve each token's
-- offset so both embedded expression source and diagnostic spans stay exact.
structure Tok where
  val : String
  pos : Nat
  deriving Inhabited

private def emit (pos : Nat) (acc : List Char) (out : List Tok) :=
  if acc.isEmpty then out else ⟨str acc.reverse, pos - acc.length⟩ :: out

private def lex : List Char → Nat → Option Char → Bool → Nat → List Char → List Tok → List Tok
  | [], i, _, _, _, acc, out => (emit i acc out).reverse
  | c :: cs, i, some q, esc, dep, acc, out =>
    lex cs (i+1) (if !esc && c == q then none else some q) (!esc && c == '\\') dep (c :: acc) out
  | c :: cs, i, none, _, dep, acc, out =>
    if quote c then lex cs (i+1) (some c) false dep (c :: acc) out
    else if c == '[' || c == '(' then lex cs (i+1) none false (dep+1) (c :: acc) out
    else if c == ']' || c == ')' then lex cs (i+1) none false (dep-1) (c :: acc) out
    else if dep == 0 && c == ',' then lex cs (i+1) none false 0 [] (⟨",", i⟩ :: emit i acc out)
    else if dep == 0 && c.isWhitespace then lex cs (i+1) none false 0 [] (emit i acc out)
    else lex cs (i+1) none false dep (c :: acc) out

def tokens (s : String) := lex s.toList 0 none false 0 [] []

def spanText (s : String) (ts : List Tok) : String :=
  match ts with
  | [] => ""
  | t :: tail =>
    let z := tail.getLast?.getD t
    ((s.drop t.pos).take (z.pos + z.val.length - t.pos)).toString

private def groupTail : List Char → Nat → Option Char → Bool → List Char → Option (String × String)
  | [], _, _, _, _ => none
  | c :: cs, dep, some q, esc, acc =>
    groupTail cs dep (if !esc && c == q then none else some q) (!esc && c == '\\') (c :: acc)
  | c :: cs, dep, none, _, acc =>
    if quote c then groupTail cs dep (some c) false (c :: acc)
    else if c == '(' then groupTail cs (dep+1) none false (c :: acc)
    else if c == ')' then
      if dep == 0 then some (trim (str acc.reverse), trim (str cs))
      else groupTail cs (dep-1) none false (c :: acc)
    else groupTail cs dep none false (c :: acc)

def readGroup (s : String) : Except Diag (Option String × String) :=
  match s.toList with
  | '(' :: cs =>
    match groupTail cs 0 none false [] with
    | some (v, tail) => .ok (some v, tail)
    | none => .error {msg := "expected closing parenthesis", frag := s}
  | _ => .ok (none, s)

inductive Link where
  | key (k : String)
  | idx (i : Int)

structure Access where
  root : String
  path : List Link

private def readKey (input : List Char) : Option (String × List Char) := do
  match input with
  | '[' :: tail =>
    let (name, rest) ← quoted? (tail.dropWhile Char.isWhitespace)
    let ']' :: r := rest.dropWhile Char.isWhitespace | none
    return (name, r)
  | xs =>
    let n := xs.takeWhile identChar
    if n.isEmpty then failure
    return (str n, xs.dropWhile identChar)

private def readPath : Nat → List Char → Option (List Link)
  | _, [] => some []
  | n+1, '.' :: cs => do
    let (k, rest) ← readKey cs
    return .key k :: (← readPath n rest)
  | n+1, '[' :: cs => do
    let input := cs.dropWhile Char.isWhitespace
    if let some (k, r) := quoted? input then
      let ']' :: rest := r.dropWhile Char.isWhitespace | none
      return .key k :: (← readPath n rest)
    else
      let digits := input.takeWhile (· != ']')
      let i ← (trim (str digits)).toInt?
      let ']' :: rest := input.dropWhile (· != ']') | none
      return .idx i :: (← readPath n rest)
  | _, _ => none

def access? (s : String) : Option Access := do
  let cs := s.toList
  let (k, r) ← readKey (match cs with | '.' :: tail => tail | rest => rest)
  return ⟨k, ← readPath r.length r⟩

private def storeAt (old : V) (v : V) : List Link → Option V
  | [] => some v
  | p :: ps => do
    match p, old with
    | .key k, .obj xs =>
      let child ← xs.lookup k
      return .obj (setKey xs k (← storeAt child v ps))
    | .idx i, .arr xs =>
      let j := if i < 0 then (xs.length : Int) + i else i
      if j < 0 then failure
      let child ← xs[j.toNat]?
      return .arr (xs.set j.toNat (← storeAt child v ps))
    | _, _ => none

def Access.store (a : Access) (r : Row) (v : V) : Except String Row :=
  match a.path with
  | [] => .ok (r.put a.root v)
  | ps => match r.get? a.root >>= (fun old => storeAt old v ps) with
    | some u => .ok (r.put a.root u)
    | none => .error ("No value for key \"" ++ a.root ++ "\"")

end Ag.RecordSyntax
