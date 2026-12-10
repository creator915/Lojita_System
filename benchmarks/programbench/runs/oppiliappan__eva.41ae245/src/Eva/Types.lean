import Std.Data.HashMap.Basic
namespace Eva.Types

structure Settings where
  fix : Nat := 10
  radix : Nat := 10
  angle : String := "degree"
  deriving Inhabited, Repr

inductive Instr where
  | atom (s : String)
  | op (name : String)
  deriving Inhabited, Repr, BEq

def functions : List String :=
  ["sin", "ln", "log2", "exp", "atan", "tanh", "sqrt", "sinh", "cot",
   "floor", "acos", "abs", "acsc", "tan", "log10", "log", "asin", "exp2",
   "acot", "round", "deg", "sec", "asec", "ceil", "rad", "nroot", "cos",
   "csc", "cosh"]

-- none denotes a radix expansion which cannot emit a result.
abbrev Reply := Option (Float × String)

-- A command starts from zero, while a fresh interactive session has no answer.
abbrev Previous := Option Float
abbrev LineReply := Option (Previous × String)

def badStack : String := "Parser Error: Too many operators, too few operands"

end Eva.Types
