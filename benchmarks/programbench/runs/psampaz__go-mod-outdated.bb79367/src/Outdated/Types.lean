import LojitaCtx.Posix.Types
namespace Outdated.Types

/-- A parsed string retains its wire spelling (without quotes) for Go time fields. -/
inductive Json where
  | null
  | bool (value : Bool)
  | num (spelling : String)
  | str (value : String) (raw : ByteArray)
  | arr (items : List Json)
  | obj (fields : List (String × Json))
  deriving Inhabited

structure Flags where
  direct : Bool := false
  update : Bool := false
  ci : Bool := false
  style : String := "default"
  deriving Inhabited

structure Row where
  path : String
  version : String
  newVersion : String
  direct : Bool
  valid : Bool
  deriving Inhabited

end Outdated.Types
