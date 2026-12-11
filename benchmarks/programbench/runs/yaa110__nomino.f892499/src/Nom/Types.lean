import LojitaCtx.Posix.Types
namespace Nom.Types

structure Config where
  dir : String := "."
  regex : Option String := none
  sort : Option String := none
  mapPath : Option String := none
  generate : Option String := none
  depth : Option Nat := none
  maxDepth : Option Nat := none
  output : String := ""
  noExtension : Bool := false
  mkdir : Bool := false
  quiet : Bool := false
  test : Bool := false
  overwrite : Bool := false
  deriving Inhabited, Repr

inductive Parsed where
  | run (config : Config)
  | stop (code : UInt32) (out err : String)
  deriving Inhabited, Repr

abbrev Groups := List (String × String)

end Nom.Types
