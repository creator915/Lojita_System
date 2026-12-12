import LojitaCtx.Posix.Types
namespace Ditaa.Types
open LojitaCtx.Posix

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""
def join (xs : List String) : String := String.intercalate "" xs
def spaces (n : Nat) := String.ofList (List.replicate n ' ')

structure Config where
  input : String := ""
  output : Option String := none
  options : String := ""   -- canonical option lines including trailing newlines
  svg : Bool := false
  html : Bool := false
  overwrite : Bool := false
  debug : Bool := false
  verbose : Bool := false
  rounded : Bool := false
  fixed : Bool := false
  shadows : Bool := true
  separate : Bool := true
  antialias : Bool := true
  bg : String := "ffffff"  -- lower case rrggbb
  alpha : Nat := 255
  transparent : Bool := false
  font : Option String := none
  encoding : Option String := none
  tabs : Nat := 8
  scale : Float := 1.0
  deriving Inhabited

structure Response where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited

structure Grid where
  rows : Array (Array Char)
  width : Nat
  height : Nat
  cw : Nat
  ch : Nat
  deriving Inhabited

def Grid.get (g : Grid) (x y : Nat) : Char := (g.rows[y]?.getD #[])[x]?.getD ' '
def Grid.cx (g : Grid) (x : Nat) := x*g.cw + g.cw/2
def Grid.cy (g : Grid) (y : Nat) := y*g.ch + g.ch/2

structure Pt where
  x : Nat
  y : Nat
  deriving BEq, Inhabited, Repr

structure Label where
  x : Nat
  y : Nat
  size : Nat
  msg : String
  white : Bool := false
  deriving Inhabited

structure Cmd where
  op : String
  coords : List Float
  deriving Inhabited

structure Path where
  cmds : List Cmd
  fill : String := "none"
  stroke : String := "#000000"
  shadow : Bool := false
  dashed : Bool := false
  deriving Inhabited

structure Drawing where
  grid : Grid
  paths : List Path
  labels : List Label
  deriving Inhabited

end Ditaa.Types
