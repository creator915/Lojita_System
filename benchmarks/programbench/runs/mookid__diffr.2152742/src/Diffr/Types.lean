import LojitaCtx.Posix.Types
namespace Diffr.Types
open LojitaCtx.Posix

def b (s : String) : Bytes := s.toUTF8.data.toList

def reset : Bytes := b "\x1b[0m"

structure Colors where
  added : Bytes := b "\x1b[32m"
  removed : Bytes := b "\x1b[31m"
  refineAdded : Bytes := b "\x1b[1m\x1b[38;2;255;255;255m\x1b[42m"
  refineRemoved : Bytes := b "\x1b[1m\x1b[38;2;255;255;255m\x1b[41m"
  deriving Inhabited

inductive NumStyle where
  | compact | aligned | fixed
  deriving BEq, Inhabited

structure Args where
  numbers : Option NumStyle := none
  colorSpecs : List String := []
  debug : Bool := false
  threshold : Option Nat := none
  deriving Inhabited

inductive CliResult where
  | run (args : Args)
  | exit (code : UInt32) (out err : String)

def paint (style body : Bytes) : Bytes :=
  reset ++ style ++ body ++ reset

end Diffr.Types
