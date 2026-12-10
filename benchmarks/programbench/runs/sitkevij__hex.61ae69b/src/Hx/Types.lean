import LojitaCtx.Posix.Types
namespace Hx.Types

structure Config where
  cols : Nat := 10
  len : Nat := 0
  fmt : String := "x"
  color : Option Bool := none
  arrayFmt : Option String := none
  func : Option Nat := none
  places : Nat := 4
  prefixOn : Bool := true
  input : Option String := none
  deriving Inhabited

inductive Action where
  | run (cfg : Config)
  | exit (code : UInt32) (out err : String)

end Hx.Types
