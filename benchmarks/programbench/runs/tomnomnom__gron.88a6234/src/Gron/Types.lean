import Std.Data.HashMap.Basic
namespace Gron.Types

inductive J where
  | null
  | bool (value : Bool)
  | num (raw : String)
  | str (value : String)
  | arr (items : List J)
  | obj (fields : List (String × J))
  deriving Inhabited

inductive Key where
  | field (name : String)
  | index (value : Nat)
  deriving Inhabited, DecidableEq, Repr

abbrev Path := List Key

structure Opts where
  ungron : Bool := false
  values : Bool := false
  color : Bool := false
  stream : Bool := false
  json : Bool := false
  noSort : Bool := false
  deriving Inhabited

structure Result where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  deriving Inhabited

end Gron.Types
