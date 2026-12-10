import LojitaCtx.Posix.Types
namespace Style.Types

structure Options where
  theme : Option String := none
  config : Option String := none
  output : Option String := none
  toTheme : Option String := none
  listAll : Bool := false
  reload : Bool := false
  save : Bool := false
  deriving Repr, Inhabited

inductive Command where
  | run (opts : Options)
  | exit (code : UInt32) (out err : String)
  deriving Repr, Inhabited

abbrev Fields := List (String × String)

structure Theme where
  name : String := ""
  description : String := ""
  client : Fields := []
  bar : Fields := []
  deriving Repr, Inhabited

end Style.Types
