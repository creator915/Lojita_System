import Std
namespace Bahn.Types

structure Opts where
  path : String := "."
  style : String := "normal"
  format : String := "oneline"
  model : Option String := none
  count : Option String := none
  color : String := "auto"
  noColor : Bool := false
  wrap : List String := []
  reverse : Bool := false
  sparse : Bool := false
  localOnly : Bool := false
  skipOwner : Bool := false
  debug : Bool := false
  svg : Bool := false
  sub : Bool := false
  listModels : Bool := false
  setModel : Option String := none
  deriving Inhabited, Repr

structure Output where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  deriving Inhabited, Repr

def failure (msg : String) (code : UInt32 := 1) : Output :=
  { err := msg ++ "\n", code }

structure Wrap where
  width : Option Nat := none
  first : Nat := 0
  rest : Nat := 0
  deriving Inhabited, Repr

structure Palette where
  matchesList : List (String × List String) := []
  unknown : List String := []
  deriving Inhabited, Repr

structure Model where
  persistence : List String := []
  order : List String := []
  term : Palette := {}
  svg : Palette := {}
  deriving Inhabited, Repr

structure Identity where
  name : String := ""
  email : String := ""
  date : String := ""
  epoch : Int := 0
  deriving Inhabited, Repr

structure Commit where
  hash : String := ""
  parents : List String := []
  author : Identity := {}
  committer : Identity := {}
  message : String := ""
  deriving Inhabited, Repr

structure Ref where
  name : String
  hash : String
  tag : Bool := false
  remote : Bool := false
  deriving Inhabited, Repr

structure History where
  head : String
  headHash : String
  refs : List Ref
  commits : Array Commit
  deriving Inhabited, Repr

def ink (enabled : Bool) (color : Nat) (s : String) : String :=
  if enabled then "\x1b[38;5;" ++ toString color ++ "m" ++ s ++ "\x1b[0m" else s

end Bahn.Types
