import Md.Types
namespace Md.Layout
open Md.Types

def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

def collapse (s : String) : String := Id.run do
  let mut out := ""
  let mut was := false
  for c in s.toList do
    if isSpace c then
      unless was do out := out.push ' '
      was := true
    else
      out := out.push c
      was := false
  return out

def trim (s : String) := ((s.dropWhile isSpace).toString.dropEndWhile isSpace).toString

def unicodeSpace (c : Char) : Bool :=
  let n := c.toNat
  isSpace c || n == 12 || n == 11 || n == 133 || n == 160 || n == 5760 ||
    (8192 ≤ n && n ≤ 8202) || n == 8232 || n == 8233 || n == 8239 || n == 8287 || n == 12288

def globalTrim (s : String) := ((s.dropWhile unicodeSpace).toString.dropEndWhile unicodeSpace).toString

inductive Sep where | tight | space | hard | para
  deriving DecidableEq, Inhabited

def Sep.combine : Sep → Sep → Sep
  | .para, _ | _, .para | .hard, .hard => .para
  | .hard, _ | _, .hard => .hard
  | .space, _ | _, .space => .space
  | _, _ => .tight

def Sep.str : Sep → String
  | .tight => ""
  | .space => " "
  | .hard => "  \n"
  | .para => "\n\n"

def classify (s : String) : Sep :=
  if s.isEmpty then .tight else
  match s.toList.count '\n' with
  | 0 => .space
  | 1 => .hard
  | _ => .para

/-- Compose adjacent pieces using block breaks, explicit line breaks and HTML spaces. -/
def join (pieces : List String) : String := Id.run do
  let mut ss : List String := []
  let mut sep := Sep.tight
  for s in pieces do
    if !s.isEmpty then
      let core := trim s
      let lead := classify (s.takeWhile isSpace).toString
      sep := sep.combine lead
      if !core.isEmpty then
        ss := core :: sep.str :: ss
        sep := classify (s.takeEndWhile isSpace).toString
  return String.join (sep.str :: ss).reverse

def rawGap (a c : String) : String :=
  if a.contains '\n' then (if c.contains '\n' then a ++ c else a)
  else if c.contains '\n' then c
  else if a.isEmpty && c.isEmpty then "" else " "

-- Cell layout runs before the outer document's blank-line compaction.
def joinCell (pieces : List String) : String := Id.run do
  let mut ss : List String := []
  let mut gap := ""
  for s in pieces do
    let lead := (s.takeWhile isSpace).toString
    gap := rawGap gap lead
    let core := trim s
    if !core.isEmpty then
      ss := core :: gap :: ss
      gap := (s.takeEndWhile isSpace).toString
  return String.join (gap :: ss).reverse

def block (s : String) := "\n\n" ++ trim s ++ "\n\n"

end Md.Layout
