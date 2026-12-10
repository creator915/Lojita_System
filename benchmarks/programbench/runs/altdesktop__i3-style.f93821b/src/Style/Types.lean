import LojitaCtx.Posix.Types
namespace Style.Types

structure Options where
  theme : Option String := none
  config : Option String := none
  output : Option String := none
  toTheme : Option String := none
  listAll : Bool := false
  save : Bool := false
  reload : Bool := false
  deriving Inhabited, Repr

structure Response where
  stdout : String := ""
  stderr : String := ""
  code : UInt32 := 0
  deriving Inhabited, Repr

inductive Action where
  | finish (response : Response)
  | run (options : Options)
  deriving Inhabited, Repr

/-- Colors are the text to the right of each directive. Client keys include
    the `client.` prefix; bar keys are unqualified. Order is significant. -/
structure Theme where
  client : List (String × String) := []
  bar : List (String × String) := []
  name : String := ""
  description : String := ""
  deriving Inhabited, Repr

end Style.Types
