import LojitaCtx.Posix.Types
namespace Rg.WalkGlob

abbrev Ranges := List (Char × Char)

inductive Atom where
  | lit (c : Char)
  | any
  | star
  | across     -- trailing, whole-component **
  | dirs       -- whole-component **/ (also matches zero directories)
  | bracket (neg : Bool) (ranges : Ranges)
  | group
  | bar
  | finish
  deriving Inhabited, Repr

structure Glob where
  atoms : List Atom
  foldCase : Bool
  deriving Inhabited

private inductive Mode where
  | normal
  | escape
  | bracket (canNegate neg escaped : Bool) (rev : List (Char × Bool))

private def rangeLoop (start : Option Char) (dash : Bool) (acc : Ranges) :
    List (Char × Bool) → Except String Ranges
  | [] => .ok <| match start with
    | some a => if dash then (a,a) :: ('-','-') :: acc else (a,a) :: acc
    | none => acc
  | (c,esc) :: rest =>
    match start with
    | none => rangeLoop (some c) false acc rest
    | some a =>
      if dash then
        if c < a then .error ("invalid range pattern '" ++ String.singleton a ++ "-" ++ String.singleton c ++ "'")
        else rangeLoop none false ((a,c) :: acc) rest
      else if c == '-' && !esc then rangeLoop start true acc rest
      else rangeLoop (some c) false ((a,a) :: acc) rest

private structure Lex where
  mode : Mode := .normal
  atStart : Bool := true
  stars : Nat := 0
  groups : Nat := 0
  acc : List Atom := []

private def Lex.emit (s : Lex) (t : Atom) (atStart : Bool := false) : Lex :=
  { s with mode := .normal, atStart, stars := 0, acc := t :: s.acc }

private def normalChar (s : Lex) (c : Char) : Except String Lex :=
  if c == '\\' then .ok { s with mode := .escape }
  else if c == '[' then .ok { s with mode := .bracket true false false [] }
  else if c == '{' && s.groups != 0 then .error "nested alternate groups are not allowed"
  else if c == '{' then .ok { (s.emit .group s.atStart) with groups := s.groups+1 }
  else if c == '}' then
    if s.groups == 0 then .error "unopened alternate group; missing '{' (maybe escape '}' with '[}]'?)"
    else .ok { (s.emit .finish) with groups := s.groups-1 }
  else if c == ',' && s.groups != 0 then .ok (s.emit .bar)
  else if c == '?' then .ok (s.emit .any)
  else .ok (s.emit (.lit c) (c == '/'))

private def lexStep (s : Lex) (c : Char) : Except String Lex :=
  match s.mode with
  | .normal =>
    if c == '*' then .ok { s with stars := s.stars+1 }
    else if c == '/' && s.atStart && s.stars == 2 then .ok (s.emit .dirs true)
    else normalChar (if s.stars == 0 then s else s.emit .star) c
  | .escape => .ok (s.emit (.lit c) (c == '/'))
  | .bracket first neg escaped rev =>
    if !escaped && first && (c == '!' || c == '^') then .ok { s with mode := .bracket false true false [] }
    else if !escaped && c == '\\' then .ok { s with mode := .bracket false neg true rev }
    else if !escaped && c == ']' && !rev.isEmpty then do
      let rs ← rangeLoop none false [] rev.reverse
      return s.emit (.bracket neg rs)
    else .ok { s with mode := .bracket false neg false ((c,escaped) :: rev) }

def compile (pattern : String) (foldCase : Bool := false) : Except String Glob := do
  let s ← pattern.toList.foldlM lexStep {}
  match s.mode with
  | .escape => throw "dangling '\\'"
  | .bracket .. => throw "unclosed character class; missing ']'"
  | .normal =>
    if s.groups != 0 then throw "unclosed alternate group; missing '}' (maybe escape '{' with '[{]'?)"
    let s := if s.stars == 0 then s else s.emit (if s.stars == 2 && s.atStart then .across else .star)
    return ⟨s.acc.reverse, foldCase⟩

private def inRanges (rs : Ranges) (c : Char) : Bool :=
  rs.any (fun (a,b) => a ≤ c && c ≤ b)

private def accepts (foldCase : Bool) (c : Char) : Atom → Bool
  | .lit x => c == x || (foldCase && c.toLower == x.toLower)
  | .any => c != '/'
  | .bracket neg rs => c != '/' && (neg != (inRanges rs c ||
      (foldCase && (inRanges rs c.toLower || inRanges rs c.toUpper))))
  | _ => false

-- A row marks all input boundaries reachable after one glob instruction.
-- Alternatives union rows; stars advance a row in one left-to-right pass.
private def stepRow (chars : Array Char) (foldCase : Bool) (row : Array Bool) (op : Atom) :
    Array Bool := Id.run do
  let canSkip := match op with | .star | .across | .dirs => true | _ => false
  let mut last := canSkip && row[0]?.getD false
  let mut out := #[last]
  let mut seen := false
  for h : i in [:chars.size] do
    let c := chars[i]
    let prev := row[i]?.getD false
    let here := row[i+1]?.getD false
    seen := seen || prev
    last := match op with
    | .star => here || (last && c != '/')
    | .across => here || last
    | .dirs => here || (seen && c == '/')
    | t => prev && accepts foldCase c t
    out := out.push last
  return out

private def unionRows (a b : Array Bool) : Array Bool := Array.zipWith (· || ·) a b

def Glob.test (g : Glob) (s : String) : Bool := Id.run do
  let chars := s.toList.toArray
  let zeros := Array.replicate (chars.size+1) false
  let mut row := #[true] ++ Array.replicate chars.size false
  let mut frames : List (Array Bool × Array Bool) := []
  for op in g.atoms do
    match op with
    | .group => frames := (row,zeros) :: frames
    | .bar =>
      match frames with
      | (start,acc) :: tail =>
        frames := (start, unionRows acc row) :: tail
        row := start
      | _ => return false
    | .finish =>
      match frames with
      | (_,acc) :: tail =>
        row := unionRows acc row
        frames := tail
      | _ => return false
    | t => row := stepRow chars g.foldCase row t
  return row[chars.size]?.getD false

end Rg.WalkGlob
