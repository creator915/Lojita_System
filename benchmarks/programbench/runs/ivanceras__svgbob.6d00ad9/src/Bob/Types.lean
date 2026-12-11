import Std.Data.HashMap.Basic
namespace Bob.Types

abbrev Grid := Array (Array Char)

def charAt (g : Grid) (x y : Int) : Char :=
  if x < 0 || y < 0 then ' ' else ((g[y.toNat]?).bind fun row => row[x.toNat]?).getD ' '

structure Pt where
  x : Int
  y : Int
  deriving Repr, BEq, Inhabited, DecidableEq

inductive Frag where
  | line (a b : Pt) (cls : String)
  | arc (a b : Pt) (r : Int) (large sweep : Bool)
  | poly (pts : List Pt) (cls : String)
  | circ (center : Pt) (r : Int) (cls : String)
  | rect (origin : Pt) (w h rx : Int) (cls : String)
  | text (pos : Pt) (s : String)
  deriving Repr, Inhabited, BEq

abbrev Group := List Frag

structure Options where
  background : String := "white"
  fillColor : String := "black"
  strokeColor : String := "black"
  strokeWidth : String := "2"
  fontFamily : String := "Iosevka Fixed, monospace"
  fontSize : String := "14"
  scale : String := "1"
  deriving Repr, Inhabited

end Bob.Types
