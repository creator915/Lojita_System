import Ag.Types
namespace Ag.Ignore

open Ag.Types

-- The same finite matcher operates on characters within a component and on
-- components within a path. 'none' consumes any number (possibly zero).
private def acceptsSeq {P X : Type} (accepts : P → X → Bool)
    (prog : List (Option P)) (xs : List X) : Bool :=
  let lastRow := List.replicate xs.length false ++ [true]
  let result := prog.foldr (fun op next =>
    match op with
    | none => next.foldr (fun hit row => (hit || row.headD false) :: row) []
    | some p => (List.zipWith (fun x b => b && accepts p x) xs (next.drop 1)) ++ [false]) lastRow
  result.headD false

inductive ClassPart where
  | range (lo hi : Char)
  | named (name : String)

private def classNames := ["alnum", "alpha", "blank", "cntrl", "digit", "graph",
  "lower", "print", "punct", "space", "upper", "xdigit"]

private def classHit (c : Char) : ClassPart → Bool
  | .range a b => a ≤ c && c ≤ b
  | .named name =>
    let lower := 'a' ≤ c && c ≤ 'z'
    let upper := 'A' ≤ c && c ≤ 'Z'
    let digit := '0' ≤ c && c ≤ '9'
    let alnum := lower || upper || digit
    let graph := c.toNat ≥ 33 && c.toNat ≤ 126
    match name with
    | "alnum" => alnum
    | "alpha" => lower || upper
    | "blank" => c == ' ' || c == '\t'
    | "cntrl" => c.toNat < 32 || c.toNat == 127
    | "digit" => digit
    | "graph" => graph
    | "lower" => lower
    | "print" => graph || c == ' '
    | "punct" => graph && !alnum
    | "space" => c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)
    | "upper" => upper
    | "xdigit" => digit || ('A' ≤ c && c ≤ 'F') || ('a' ≤ c && c ≤ 'f')
    | _ => false

private inductive Member where
  | letter (c : Char)
  | dash
  | named (name : String)

private def Member.asChar : Member → Option Char
  | .letter c => some c
  | .dash => some '-'
  | .named _ => none

private def Member.single : Member → ClassPart
  | .letter c => .range c c
  | .dash => .range '-' '-'
  | .named n => .named n

private def ranges : List Member → List ClassPart
  | a :: .dash :: b :: rest =>
    match a.asChar, b.asChar with
    | some x, some y => .range x y :: ranges rest
    | _, _ => a.single :: .range '-' '-' :: b.single :: ranges rest
  | a :: rest => a.single :: ranges rest
  | [] => []

-- Length bounds on these two lexers are exact upper bounds: every transition
-- consumes at least one character, including malformed/escaped metacharacters.
private def readClass : Nat → List Char → List Member → Option (List ClassPart × List Char)
  | 0, _, _ | _, [], _ => none
  | k+1, ']' :: rest, acc =>
    if acc.isEmpty then readClass k rest [.letter ']'] else some (ranges acc.reverse, rest)
  | k+1, '\\' :: c :: rest, acc => readClass k rest (.letter c :: acc)
  | k+1, '-' :: rest, acc => readClass k rest (.dash :: acc)
  | k+1, '[' :: rest, acc =>
    let token := classNames.findSome? fun name =>
      let suf := (":" ++ name ++ ":]").toList
      if suf.isPrefixOf rest then some (name, rest.drop suf.length) else none
    match token with
    | some (name, r) => readClass k r (.named name :: acc)
    | none => readClass k rest (.letter '[' :: acc)
  | k+1, c :: rest, acc => readClass k rest (.letter c :: acc)

inductive Letter where
  | lit (c : Char)
  | any
  | cls (negative : Bool) (parts : List ClassPart)

private def lex : Nat → List Char → List (Option Letter)
  | 0, _ | _, [] => []
  | k+1, '\\' :: c :: rest => some (.lit c) :: lex k rest
  | k+1, '*' :: rest => none :: lex k rest
  | k+1, '?' :: rest => some .any :: lex k rest
  | k+1, '[' :: rest =>
    let neg := rest.head? == some '^' || rest.head? == some '!'
    let cs := if neg then rest.drop 1 else rest
    match readClass cs.length cs [] with
    | none => some (.lit '[') :: lex k rest
    | some (parts, more) => some (.cls neg parts) :: lex k more
  | k+1, c :: rest => some (.lit c) :: lex k rest

inductive Component where
  | exactName (s : String)
  | wild (code : List (Option Letter))

private def component (s : String) : Component :=
  let cs := s.toList
  if cs.any (fun c => c == '*' || c == '?' || c == '[' || c == '\\') then
    .wild (lex cs.length cs)
  else .exactName s

private def Component.accepts : Component → String → Bool
  | .exactName a, b => a == b
  | .wild code, s => acceptsSeq (fun
      | .lit c, d => c == d
      | .any, _ => true
      | .cls n parts, c => parts.any (classHit c) != n) code s.toList

inductive Selector where
  | name (pat : Component)
  | path (anchored : Bool) (pat : List (Option Component))
  | basenameWithSlash (head : Component) (tail : Component)
  | never

structure Rule where
  selector : Selector
  directoryOnly : Bool
  exclude : Bool
  exactExclude : Bool

private def cleanEnd : List Char → List Char
  | [] => []
  | '\\' :: c :: rest => '\\' :: c :: cleanEnd rest
  | c :: rest =>
    let tail := cleanEnd rest
    if c == ' ' && tail.isEmpty then [] else c :: tail

private def pathCode (parts : List String) : List (Option Component) := parts.map (fun s => some (component s))

def parse (line : String) : Option Rule := Id.run do
  let chars := line.toList
  let s := cleanEnd (if chars.getLast? == some '\r' then chars.dropLast else chars)
  if s.isEmpty || s.head? == some '#' then return none
  let exc := s.head? != some '!'
  let s := if exc then s else s.drop 1
  let dirs := s.getLast? == some '/'
  let anchor := s.head? == some '/'
  let s := if anchor then s.drop 1 else s
  let pat := if dirs then s.dropLast else s
  if pat.isEmpty then return none
  let word := String.ofList pat
  let glob := pat.any fun c => c == '*' || c == '?' || c == '['
  let selector := if !exc then Selector.name (component ((if anchor then "/" else "") ++ word))
    else if anchor then .path true (pathCode (word.splitOn "/"))
    else if pat.contains '/' && !glob then .path false (pathCode (word.splitOn "/"))
    else if pat.contains '/' then
      match word.splitOn "/" with
      | [a,b] => .basenameWithSlash (component a) (component b)
      | _ => .never
    else .name (component word)
  return some ⟨selector, dirs, exc, exc && !glob⟩

-- Highest priority first. Extending a list of rules processes lines in source
-- order so the last matching line of the most local ignore file wins.
def addLines (acc : List Rule) (lines : List String) : List Rule :=
  lines.foldl (fun rules line => match parse line with
    | none => rules
    | some r => r :: rules) acc

def decideRules (rules : List Rule) (rel : List String) (name : String)
    (isDir : Bool) : Option Bool :=
  let hit (r : Rule) := (!r.directoryOnly || isDir) && match r.selector with
    | .name p => p.accepts name
    | .path anchored p => (!anchored || rel.length == p.length) &&
        acceptsSeq Component.accepts p (rel.drop (rel.length - p.length))
    | .basenameWithSlash a b => isDir && a.accepts name && b.accepts ""
    | .never => false
  if rules.any (fun r => r.exactExclude && hit r) then some true
  else if rules.any (fun r => !r.exclude && hit r) then some false
  else if rules.any (fun r => hit r) then some true else none

def useAutomatic (o : Options) : Bool := !(o.unrestricted || o.allTypes || o.allText)

end Ag.Ignore

