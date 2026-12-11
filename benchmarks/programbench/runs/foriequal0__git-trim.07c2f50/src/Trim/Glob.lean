import LojitaCtx.Posix.Types
namespace Trim.Glob

private inductive Atom where
  | one (accept : Char → Bool)
  | star

-- Only an unescaped hyphen between two endpoints forms a range.
private inductive Piece where
  | literal (c : Char)
  | dash

private def endpoint : Piece → Char
  | .literal c => c
  | .dash => '-'

private def ranges (acc : List (Char × Char)) : List Piece → Option (List (Char × Char))
  | [] => some acc
  | a :: .dash :: b :: rest =>
    let lo := endpoint a
    let hi := endpoint b
    if lo ≤ hi then ranges ((lo, hi) :: acc) rest else none
  | a :: rest =>
    let c := endpoint a
    ranges ((c, c) :: acc) rest

private inductive Mode where
  | normal
  | bracket (negated : Bool) (rev : List Piece)

private def parse (acc : List Atom) : Mode → List Char → Option (List Atom)
  | .normal, [] => some acc.reverse
  | .normal, '\\' :: c :: cs => parse (.one (· == c) :: acc) .normal cs
  | .normal, ['\\'] => none
  | .normal, '[' :: '^' :: cs => parse acc (.bracket true []) cs
  | .normal, '[' :: '!' :: cs => parse acc (.bracket true []) cs
  | .normal, '[' :: cs => parse acc (.bracket false []) cs
  | .normal, '*' :: cs =>
    match acc with
    | .star :: _ => parse acc .normal cs
    | _ => parse (.star :: acc) .normal cs
  | .normal, '?' :: cs => parse (.one (fun _ => true) :: acc) .normal cs
  | .normal, c :: cs => parse (.one (· == c) :: acc) .normal cs
  | .bracket _ _, [] => none
  | .bracket neg rev, '\\' :: c :: cs =>
    parse acc (.bracket neg (.literal c :: rev)) cs
  | .bracket neg (p :: ps), ']' :: cs => do
    let rs ← ranges [] (p :: ps).reverse
    let test := fun c => rs.any (fun r => decide (r.1 ≤ c ∧ c ≤ r.2)) != neg
    parse (.one test :: acc) .normal cs
  | .bracket neg rev, '-' :: cs => parse acc (.bracket neg (.dash :: rev)) cs
  -- A closing bracket in the first position is itself a class member.
  | .bracket neg rev, c :: cs => parse acc (.bracket neg (.literal c :: rev)) cs

-- Cell i in a row records whether the pattern so far matches exactly the first i chars.
-- At character i, prev is the old cell i-1, and seen is the OR of old
-- cells 0 through i-1.
private def advance (a : Atom) (prev seen : Bool) (rev : List Bool) :
    List Char → List Bool → List Bool
  | c :: cs, b :: bs =>
    let hit := match a with
      | .one accept => prev && accept c
      | .star => seen || b
    advance a b (seen || b) (hit :: rev) cs bs
  | _, _ => rev.reverse

private def step (chars : List Char) (row : List Bool) (a : Atom) : List Bool :=
  match row with
  | [] => []
  | b :: bs =>
    let empty := match a with
      | .one _ => false
      | _ => b
    advance a b b [empty] chars bs

-- Before the first variable-width atom there is just one possible position.
private def matchesFrom : List Atom → List Char → Bool
  | [], chars => chars.isEmpty
  | .one _ :: _, [] => false
  | .one accept :: rest, c :: cs => if accept c then matchesFrom rest cs else false
  | [.star], _ => true
  | atoms, chars =>
    let init := true :: List.replicate chars.length false
    ((atoms.foldl (step chars) init).getLast?).getD false

-- Byte-oriented fnmatch: ? consumes one byte, * crosses directory
-- separators, and character classes can contain POSIX ranges.
def asBytes (s : String) : List Char :=
  s.toUTF8.data.toList.map fun c => Char.ofNat c.toNat

def posixClasses (pattern : String) : String :=
  if !pattern.contains "[:" then pattern else
    let classes := [("alnum","A-Za-z0-9"), ("alpha","A-Za-z"), ("digit","0-9"),
      ("lower","a-z"), ("upper","A-Z"), ("xdigit","A-Fa-f0-9"), ("blank"," \t"),
      ("space"," \t\n\r"), ("graph","!-~"), ("print"," -~"), ("punct","!-/:-@[-`{-~")]
    classes.foldl (fun p (k,v) => p.replace ("[:" ++ k ++ ":]") v) pattern

def glob (pattern name : String) : Bool :=
  match parse [] .normal (asBytes (posixClasses pattern)) with
  | none => false
  | some atoms => matchesFrom atoms (asBytes name)

end Trim.Glob
