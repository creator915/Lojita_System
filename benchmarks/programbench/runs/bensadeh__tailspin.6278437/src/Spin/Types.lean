import Std.Data.HashMap.Basic
namespace Spin.Types

structure Options where
  file : Option String := none
  follow : Bool := false
  print : Bool := false
  command : Option String := none
  pager : Option String := none
  config : Option String := none
  enabled : List String := []
  disabled : List String := []
  noBuiltin : Bool := false
  highlights : List (String × String) := []
  styles : List (String × String) := []
  deriving Inhabited

def Options.on (o : Options) (g : String) : Bool :=
  (o.enabled.isEmpty || o.enabled.contains g) && !o.disabled.contains g

inductive Piece where
  | plain (s : String)
  | atom (code s : String)
  deriving Inhabited

abbrev Run := List Piece

def Options.paint (o : Options) (key code s : String) : Piece :=
  .atom (((o.styles.lookup key).getD code)) s

def renderPiece : Piece → String
  | .plain s | .atom "" s => s
  | .atom c s => "\x1b[" ++ c ++ "m" ++ s ++ "\x1b[0m"

def render (r : Run) := String.join (r.map renderPiece)

abbrev Chars := Array Char
abbrev Matcher := Chars → Nat → Option (Nat × Run)

def atC (s : Chars) (i : Nat) := s[i]?.getD '\x00'
def sub (s : Chars) (i j : Nat) : String := String.ofList ((s.extract i j).toList)
def word (c : Char) := c.isAlphanum || c == '_'

def spanAux (f : Char → Bool) (s : Chars) : Nat → Nat → Nat
  | 0, i => i
  | n+1, i => if i < s.size && f (atC s i) then spanAux f s n (i+1) else i

def span (f : Char → Bool) (s : Chars) (i : Nat) := spanAux f s (s.size-i) i

def scanAux (m : Matcher) (s : Chars) : Nat → Nat → Nat → Run → Run
  | 0, _, start, acc =>
    let acc := if start < s.size then Piece.plain (sub s start s.size) :: acc else acc
    acc.reverse
  | fuel+1, i, start, acc =>
    if i ≥ s.size then scanAux m s 0 i start acc
    else match m s i with
      | some (j, pieces) =>
        if j > i then
          let acc := if start < i then Piece.plain (sub s start i) :: acc else acc
          scanAux m s fuel j j (pieces.reverseAux acc)
        else scanAux m s fuel (i+1) start acc
      | none => scanAux m s fuel (i+1) start acc

def scan (m : Matcher) (line : String) : Run :=
  let s := line.toList.toArray
  scanAux m s s.size 0 0 []

def plainMap (f : String → Run) (r : Run) : Run :=
  r.flatMap fun | .plain s => f s | a => [a]

def pass (m : Matcher) (r : Run) : Run := plainMap (scan m) r

inductive ParseResult where
  | run (opts : Options)
  | exit (code : UInt32) (stdout stderr : String)
  deriving Inhabited

end Spin.Types
