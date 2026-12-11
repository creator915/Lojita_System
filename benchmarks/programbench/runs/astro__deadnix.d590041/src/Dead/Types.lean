import Std.Data.HashMap.Basic
namespace Dead.Types

/-- All positions are UTF-8 byte offsets with exclusive stops. -/
structure Tok where
  val : String
  start : Nat
  stop : Nat
  kind : String := ""
  deriving Inhabited, Repr, BEq

inductive Tag where
  | group | var | attr | letIn | attrs | recAttrs | bind | inheritB | fromExpr
  | lambda | arg | field | alias
  deriving Inhabited, BEq, Repr

/-- A concrete, range-preserving syntax tree. tok holds the first/name token,
    stop is the exclusive end including the last significant token. -/
inductive Node where
  | mk (tag : Tag) (tok : Tok) (stop : Nat) (children : List Node)
  deriving Inhabited

def Node.tag : Node → Tag | .mk t _ _ _ => t
def Node.tok : Node → Tok | .mk _ t _ _ => t
def Node.stop : Node → Nat | .mk _ _ e _ => e
def Node.children : Node → List Node | .mk _ _ _ cs => cs

structure Parsed where
  tree : Node
  toks : Array Tok
  errors : List String := []
  deriving Inhabited

structure Options where
  noArg : Bool := false
  noPattern : Bool := false
  noUnderscore : Bool := false
  warnUsed : Bool := false
  quiet : Bool := false
  edit : Bool := false
  hidden : Bool := false
  fail : Bool := false
  json : Bool := false
  deriving Inhabited, Repr

structure Finding where
  start : Nat
  stop : Nat
  msg : String
  deriving Inhabited, Repr, BEq

structure Result where
  findings : List Finding := []
  edited : String
  deriving Inhabited

end Dead.Types
