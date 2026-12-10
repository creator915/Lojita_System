import Std.Data.HashMap
namespace Grex.Types

structure Config where
  digits : Bool := false
  nonDigits : Bool := false
  spaces : Bool := false
  nonSpaces : Bool := false
  words : Bool := false
  nonWords : Bool := false
  escape : Bool := false
  surrogates : Bool := false
  repetitions : Bool := false
  minRepetitions : Nat := 1
  minSubstringLength : Nat := 1
  startAnchor : Bool := true
  endAnchor : Bool := true
  verbose : Bool := false
  colorize : Bool := false
  ignoreCase : Bool := false
  captureGroups : Bool := false
  deriving Inhabited

inductive Request where
  | emit (code : UInt32) (out err : String)
  | inputs (config : Config) (items : List String)
  | file (config : Config) (name : String)
  deriving Inhabited

inductive Piece where
  | lit (s : String)
  | cls (letter : Char)
  | cluster (p : Piece)
  | cat (a b : Piece)
  | rep (p : Piece) (lo hi : Nat)
  deriving Inhabited

def Piece.equal : Piece → Piece → Bool
  | .lit s, .lit t => s == t
  | .cls c, .cls d => c == d
  | .cluster p, .cluster q => p.equal q
  | .cat a b, .cat u v => a.equal u && b.equal v
  | .rep p l h, .rep q m n => l == m && h == n && p.equal q
  | _, _ => false

inductive Regex where
  | eps
  | atom (p : Piece)
  | chars (cs : List Char)
  | seq (a b : Regex)
  | alt (a b : Regex)
  | opt (a : Regex)
  | word (ps : List Piece)
  | wrap (a : Regex)
  deriving Inhabited

end Grex.Types
