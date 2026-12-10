import Std.Data.TreeMap.Basic
namespace I3Style.Types

/-- Options after parsing the command line.  An omitted --to-theme differs
from --to-theme with its empty default argument. -/
structure Options where
  theme : Option String := none
  config : Option String := none
  output : Option String := none
  toTheme : Option String := none
  listAll : Bool := false
  reload : Bool := false
  save : Bool := false
  deriving Inhabited, Repr, BEq

inductive ParseResult where
  | run (options : Options)
  | stop (code : UInt32) (stdout stderr : String)
  deriving Inhabited, Repr

/-- Values are the directive's arguments, not including the directive name.
Window keys include the client. prefix; bar keys do not include a prefix.
Use lists to retain serialization order and any trailing spaces in a value. -/
structure Theme where
  description : String := ""
  client : List (String × String) := []
  bar : List (String × String) := []
  deriving Inhabited, Repr, BEq

end I3Style.Types
