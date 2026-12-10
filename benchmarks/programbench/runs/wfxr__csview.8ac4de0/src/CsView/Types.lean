import LojitaCtx.Posix.Types
namespace CsView.Types

inductive Style where
  | none | ascii | ascii2 | sharp | rounded | reinforced | markdown | grid
  deriving BEq, Inhabited, Repr

inductive Align where
  | left | center | right
  deriving BEq, Inhabited, Repr

structure Config where
  noHeaders : Bool := false
  number : Bool := false
  delimiter : UInt8 := 44
  style : Style := .sharp
  padding : Nat := 1
  indent : Nat := 0
  sniff : Nat := 1000
  headerAlign : Align := .center
  bodyAlign : Align := .left
  disablePager : Bool := false
  file : Option String := none
  deriving Inhabited, Repr

inductive CliResult where
  | run (cfg : Config)
  | exit (out err : String) (code : UInt32)
  deriving Inhabited, Repr

abbrev Row := Array String

structure Parsed where
  rows : Array Row := #[]
  error : Option String := none
  deriving Inhabited, Repr

end CsView.Types
