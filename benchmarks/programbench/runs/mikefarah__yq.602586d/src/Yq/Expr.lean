import Yq.Types
namespace Yq.Expr
open Yq.Types

inductive E where
  | here
  | lit (value : Val)
  | name (op : String)
  | get (base key : E)
  | iter (base : E)
  | optional (x : E)
  | slice (base : E) (lo hi : Option E)
  | call (op : String) (args : List E)
  | bin (op : String) (lhs rhs : E)
  | array (inside : Option E)
  | object (entries : List (E × E))
  | reduce (source : E) (varName : String) (initial step : E)
  deriving Inhabited

abbrev Results := Except String (List Item)

structure Hooks where
  basic : String → Item → List (List Item) → Option Results
  binary : String → Val → Val → Except String Val
  binaryAt : Option (String → Item → Item → Except String Val) := none

def Hooks.onItems (h : Hooks) (op : String) (l r : Item) :=
  match h.binaryAt with
  | some f => f op l r
  | none => h.binary op l.v r.v

end Yq.Expr
