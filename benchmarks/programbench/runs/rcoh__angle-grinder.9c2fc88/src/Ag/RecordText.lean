import Ag.Types
namespace Ag.RecordText

open Ag.Types

def white (c : Char) : Bool :=
  let n := c.toNat
  c == ' ' || (9 ≤ n && n ≤ 13) || n == 0x85 || n == 0xa0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 || n == 0x2029 ||
    n == 0x202f || n == 0x205f || n == 0x3000

private def isQ (c : Char) := c == '"' || c == '\''

-- An unquoted '=' promotes the current component to the pending key.
-- A space flushes nonempty components; end of input also flushes an empty one.
private structure LogToken where
  key : Option String := none
  part : List Char := []
  fresh : Bool := true

private def LogToken.add (t : LogToken) (c : Char) : LogToken :=
  {t with part := c :: t.part, fresh := false}

private def LogToken.finish (t : LogToken) (r : Row) (last : Bool) : Row :=
  if t.part.isEmpty && !last then r else
  let s := str t.part.reverse
  match t.key with
  | none => r.put s .null
  | some k => r.put k (convert s)

private def readLog : List Char → Bool → LogToken → Row → Row
  | [], _, t, r => t.finish r true
  | '\\' :: d :: ds, true, t, r =>
    if d == '"' || d == '\\' then readLog ds true (t.add d) r
    else readLog ds true ((t.add '\\').add d) r
  | c :: cs, true, t, r =>
    if c == '"' then readLog cs false t r else readLog cs true (t.add c) r
  | c :: cs, false, t, r =>
    if c == ' ' then
      if t.part.isEmpty then readLog cs false t r else readLog cs false {} (t.finish r false)
    else if c == '=' then readLog cs false {key := some (str t.part.reverse)} r
    else if c == '"' then readLog cs true {t with fresh := false} r
    else readLog cs false (t.add c) r

def logfmt (s : String) (r : Row) : Row := readLog (trimRight s).toList false {} r

private def emitWord (cs : List Char) (rev : List V) :=
  let s := trimU (str cs.reverse)
  if s.isEmpty then rev else convert s :: rev

-- Quotes are structural only as the first character of a field. In
-- particular, leading padding makes a later quote literal; padding is trimmed
-- at emission, not while looking for a field's opening quote.
private def readSplit (sep : List Char) (width : Nat) : Nat → List Char → Option Char →
    Bool → List Char → List V → List V
  | 0, _, _, _, acc, out | _, [], _, _, acc, out => (emitWord acc out).reverse
  | n+1, c :: cs, q, fresh, acc, out =>
    match q with
    | some qc =>
      if c == qc then readSplit sep width n cs none true [] (emitWord acc out)
      else if c == '\\' then
        match cs with
        | d :: ds =>
          if d == qc || d == '\\' then readSplit sep width n ds q false (d :: acc) out
          else readSplit sep width n cs q false (c :: acc) out
        | [] => (emitWord (c :: acc) out).reverse
      else readSplit sep width n cs q false (c :: acc) out
    | none =>
      if sep.isPrefixOf (c :: cs) then
        readSplit sep width n ((c :: cs).drop width) none true [] (emitWord acc out)
      else if fresh && isQ c then readSplit sep width n cs (some c) false acc out
      else readSplit sep width n cs none false (c :: acc) out

def split (sep s : String) : List V :=
  let cs := chars s
  if sep.isEmpty then (cs.filter (!white ·)).map (fun c => convert (str [c]))
  else readSplit sep.toList sep.length cs.length cs none true [] []

inductive Piece where
  | lit (c : Char)
  | space
  | star (final : Bool)

structure Glob where
  piecesRev : List Piece
  arity : Nat

private def scanGlob : List Char → Bool → List Piece → Nat → Glob
  | [], _, rev, count => ⟨rev, count⟩
  | '*' :: cs, _, rev, count => scanGlob cs false (.star cs.isEmpty :: rev) (count + 1)
  | c :: cs, wasSpace, rev, count =>
    if c == ' ' then scanGlob cs wasSpace (.space :: rev) count
    else scanGlob cs false (.lit c :: rev) count

def glob (pattern : String) : Glob := scanGlob pattern.toList false [] 0

-- Each row of the matcher stores the first successful captures of a pattern
-- suffix at every input position. This lets an internal star take the shortest
-- successful match, without recursive backtracking on overlapping literals.
private abbrev Cell := Option (List (List Char))

private def extend (c : Char) : Cell → Cell
  | some (a :: as) => some ((c :: a) :: as)
  | _ => none

private def prefer (a b : Cell) : Cell := match a with | some _ => a | none => b

private def cellAt (p : Piece) (c : Char) (next here later : Cell) : Cell :=
  match p with
  | .lit d => if c == d then next else none
  | .space => if white c then next else none
  | .star greedy =>
    let zero := here.map ([] :: ·)
    let more := if c == '\n' then none else extend c later
    if greedy then prefer more zero else prefer zero more

private def fill (p : Piece) : List Char → List Cell → Cell → Cell → List Cell → List Cell
  | c :: cs, here :: tail, next, later, acc =>
    let x := cellAt p c next here later
    fill p cs tail here x (x :: acc)
  | _, _, _, _, acc => acc.reverse

private def advance (revChars : List Char) (prev : List Cell) (p : Piece) : List Cell :=
  match prev with
  | [] => []
  | e :: es =>
    let atEnd := match p with | .star _ => e.map ([] :: ·) | _ => none
    fill p revChars es e atEnd [atEnd]

def Glob.captures (g : Glob) (s : String) : Option (List String) :=
  let cs := s.toList
  let table := g.piecesRev.foldl (advance cs.reverse) (List.replicate (cs.length+1) (some []))
  (table.reverse.findSome? id).map (List.map str)

def parseRow (g : Glob) (names : List String) (nodrop noconvert : Bool) (s : String)
    (r : Row) : Option Row :=
  match g.captures (trimU s) with
  | none => if nodrop then some (names.foldl (fun a k => a.put k .null) r) else none
  | some values =>
    some ((names.zip values).foldl (fun a kv =>
      let s := trimU kv.2
      a.put kv.1 (if noconvert then .str s else convert s)) r)

end Ag.RecordText
