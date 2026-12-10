import LojitaCtx.Posix.Types
namespace Minimap.Types

structure Config where
  hScale : Float := 1.0
  vScale : Float := 1.0
  padding : Nat := 0
  strictUtf8 : Bool := false
  file : Option String := none
  deriving Inhabited

inductive Action where
  | render (cfg : Config)
  | output (body : String)
  | error (diagnostic : String)
  | completion (shell : String)
  deriving Inhabited

/-- Inclusive byte offsets of the first and last non-whitespace scalars of a
    decoded source line; a wholly blank line has no endpoints. -/
abbrev Span := Option (Nat × Nat)

end Minimap.Types
