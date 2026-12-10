import LojitaCtx.Posix.Types
namespace Tuc.Types
open LojitaCtx.Posix

abbrev B := Bytes

def utf (s : String) : B := s.toUTF8.data.toList
def str (b : B) : String := String.fromUTF8! b.toByteArray

inductive Mode where
  | fields | bytes | chars | lines
  deriving BEq, Inhabited, Repr

structure Bound where
  lo : Option Int
  hi : Option Int
  fallback : Option B := none
  label : String := ""
  deriving Inhabited, Repr

inductive Piece where
  | field (b : Bound)
  | lit (value : B)
  deriving Inhabited, Repr

abbrev Matcher := B → List (Nat × Nat)
abbrev BoundsParser := String → Except String (List Piece)
abbrev RegexParser := String → Except String Matcher

structure Config where
  mode : Mode := .fields
  pieces : List Piece := [.field {lo := some 1, hi := none, label := "1:"}]
  delim : B := [9]
  pattern : Option String := none
  disableJoin : Bool := false
  regex : Option Matcher := none
  greedyRegex : Option Matcher := none
  regexReplace : Option (B → B → B) := none
  regexCompress : Option (B → B → B) := none
  replaceDelim : Option B := none
  trimL : Bool := false
  trimR : Bool := false
  greedy : Bool := false
  compress : Bool := false
  onlyDelim : Bool := false
  zero : Bool := false
  complement : Bool := false
  join : Bool := false
  json : Bool := false
  noMmap : Bool := false
  fallback : Option B := none
  fixedMem : Option Nat := none
  path : Option String := none
  deriving Inhabited

inductive Action where
  | help | version
  | run (cfg : Config)

structure Result where
  out : B := []
  err : String := ""
  code : UInt32 := 0
  deriving Inhabited

end Tuc.Types
