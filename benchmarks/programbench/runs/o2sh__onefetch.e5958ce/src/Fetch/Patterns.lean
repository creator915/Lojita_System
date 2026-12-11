import Fetch.Types
namespace Fetch.Patterns

-- A matcher returns every reachable input cursor. Branches and repetitions
-- share cursors rather than enumerating all the different paths to each.
abbrev MatchSet := List Nat
abbrev Rule := Array Char → MatchSet → MatchSet

def step (f : Char → Bool) : Rule := fun cs ps =>
  ps.filterMap fun i => do
    let c ← cs[i]?
    guard (f c)
    return (i+1)

def choice (x y : Rule) : Rule := fun cs ps => (x cs ps ++ y cs ps).eraseDups

def times (x : Rule) (lo : Nat) (hi : Option Nat) : Rule := fun cs ps => Id.run do
  let mut next := ps
  for _ in [:min lo (cs.size + 1)] do
    let more := x cs next
    if more == next then break
    next := more
  let mut reached := next
  for _ in [:min cs.size ((hi.getD (cs.size + lo)) - lo)] do
    next := (x cs next).filter (!reached.contains ·)
    if next.isEmpty then break
    reached := next ++ reached
  return reached

def sequence (rs : List Rule) : Rule := fun cs ps => rs.foldr (fun r s => r cs s) ps
def wordChar (c : Char) : Bool := c.isAlphanum || c == '_'

def escape (c : Char) : Char → Bool :=
  match c with
  | 'w' => wordChar
  | 'W' => (!wordChar ·)
  | 'd' => (·.isDigit)
  | 'D' => (!·.isDigit)
  | 's' => (·.isWhitespace)
  | 'S' => (!·.isWhitespace)
  | _ => (· == c)

def charClass (c : Char) : List Char → Bool
  | '\\' :: d :: ds => escape d c || charClass c ds
  | a :: '-' :: b :: ds => (a <= c && c <= b) || charClass c ds
  | d :: ds => d == c || charClass c ds
  | [] => false

structure Group where
  left : Rule := fun _ _ => []
  rev : List Rule := []

def Group.finish (g : Group) : Rule := choice g.left (sequence g.rev)

def compile (pat : String) : Rule := Id.run do
  let chars := (pat.replace "(?:" "(").toList
  let mut rest := chars
  let mut groups : List Group := []
  let mut g : Group := {}
  for _ in chars do
    let c :: r := rest | break
    rest := r
    match c with
    | '(' =>
      groups := g :: groups
      g := {}
    | ')' =>
      let parent := groups.headD {}
      groups := groups.drop 1
      g := { parent with rev := g.finish :: parent.rev }
    | '|' => g := { left := g.finish }
    | '*' | '+' | '?' | '{' =>
      let x :: xs := g.rev | continue
      let mut lo := if c == '+' then 1 else 0
      let mut hi := if c == '?' then some 1 else none
      if c == '{' then
        let range := r.takeWhile (· != '}')
        let split := (String.ofList range).splitOn ","
        lo := ((split.headD "").toNat?).getD 0
        hi := (split.getLast?.getD "").toNat?
        rest := r.drop (range.length + 1)
      g := { g with rev := times x lo hi :: xs }
    | '[' =>
      let set := r.takeWhile (· != ']')
      let neg := set.head? == some '^'
      let members := if neg then set.drop 1 else set
      rest := r.drop (set.length + 1)
      g := { g with rev := step (fun d => neg != charClass d members) :: g.rev }
    | '\\' =>
      let d := r.headD c
      rest := r.drop 1
      let rule : Rule := if d == 'b' then
          fun cs ps => ps.filter fun i =>
            (i > 0 && wordChar (cs[i-1]?.getD ' ')) != wordChar (cs[i]?.getD ' ')
        else step (escape d)
      g := { g with rev := rule :: g.rev }
    | _ =>
      let rule : Rule := match c with
        | '^' => fun _ ps => ps.filter (· == 0)
        | '$' => fun cs ps => ps.filter (· == cs.size)
        | '.' => step (fun _ => true)
        | _ => step (· == c)
      g := { g with rev := rule :: g.rev }
  return g.finish

def botFilter (pattern : Option String) : String → Bool :=
  match pattern with
  | none => fun _ => false
  | some p =>
    let insensitive := p.contains "(?i)"
    let rule := compile (if insensitive then (p.replace "(?i)" "").toLower else p)
    fun name =>
      let cs := (if insensitive then name.toLower else name).toList.toArray
      !(rule cs (List.range (cs.size + 1))).isEmpty

end Fetch.Patterns
