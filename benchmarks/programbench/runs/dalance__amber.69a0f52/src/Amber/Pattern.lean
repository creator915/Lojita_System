import Amber.Types
namespace Amber.Pattern

inductive Expr where
  | empty
  | atom (accepts : Char → Bool)
  | anchor (accepts : Option Char → Option Char → Bool)
  | seq (a b : Expr)
  | alt (a b : Expr)
  | group (idx : Nat) (a : Expr)
  | repeat (a : Expr) (minimum : Nat) (maximum : Option Nat) (greedy : Bool)
  deriving Inhabited

structure Parsed where
  expr : Expr
  names : List (String × Nat) := []
  deriving Inhabited

end Amber.Pattern
