import LojitaCtx.Posix.Types
namespace Arena.Types

structure Config where
  quiet : Bool := false
  overrideNames : Bool := false
  noTimeout : Bool := false
  noReplay : Bool := false
  count : Option Int := none
  dims : Option (Int × Int) := none
  seed : Option Nat := none
  dir : String := "./"
  bots : List String := []
  names : List String := []
  deriving Inhabited

structure Cell where
  owner : Nat := 0
  strength : Nat := 0
  production : Nat := 0
  deriving Inhabited, Repr

structure Board where
  w : Nat
  h : Nat
  cells : Array Cell
  deriving Inhabited, Repr

abbrev Moves := Array Nat

def bytes (s : String) : LojitaCtx.Posix.Bytes := s.toUTF8.data.toList
def stringOf (b : LojitaCtx.Posix.Bytes) : String :=
  (String.fromUTF8? b.toByteArray).getD ""

end Arena.Types
