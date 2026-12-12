import LojitaCtx.Posix.Types
namespace Err.Types

structure Flags where
  abspath : Bool := false
  asserts : Bool := false
  blank : Bool := false
  exclude : String := ""
  excludeonly : Bool := false
  ignore : List (String × String) := []
  ignoregenerated : Bool := false
  ignorepkg : String := ""
  ignoretests : Bool := false
  mod : String := ""
  tags : List String := []
  verbose : Bool := false
  args : List String := []
  deriving Repr, Inhabited

-- Lexical coordinates are one-based UTF-8 byte positions.
structure Tok where
  s : String := ""
  line : Nat := 0
  col : Nat := 0
  mate : Nat := 0
  deriving Repr, Inhabited

abbrev Tokens := Array Tok

structure Issue where
  file : String
  line : Nat
  col : Nat
  source : String
  fn : String := ""
  deriving Repr, Inhabited

structure Output where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited

end Err.Types
