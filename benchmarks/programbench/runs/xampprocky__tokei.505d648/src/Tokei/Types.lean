import LojitaCtx.Posix.Types
namespace Tokei.Types

structure Counts where
  blanks : Nat := 0
  code : Nat := 0
  comments : Nat := 0
deriving Inhabited, Repr, BEq

def Counts.lines (c : Counts) := c.blanks + c.code + c.comments
def Counts.add (a b : Counts) : Counts :=
  ⟨a.blanks + b.blanks, a.code + b.code, a.comments + b.comments⟩

structure Stats where
  counts : Counts := {}
  blobs : List (String × Stats) := []
deriving Inhabited

structure Report where
  lang : String
  name : String
  stats : Stats
  inaccurate : Bool := false
deriving Inhabited

structure Options where
  paths : List String := []
  excludes : List String := []
  types : List String := []
  typeFilter : Bool := false
  files : Bool := false
  compact : Bool := false
  hidden : Bool := false
  noIgnore : Bool := false
  noIgnoreParent : Bool := false
  noIgnoreDot : Bool := false
  noIgnoreVcs : Bool := false
  docStrings : Bool := false
  columns : Nat := 0
  numFormat : String := "plain"
  sort : String := ""
  reverseSort : Bool := false
  output : String := ""
  streaming : String := ""
  input : String := ""
  verbose : Nat := 0
  color : Bool := false
  logColor : Bool := false
deriving Inhabited, Repr

structure Reply where
  out : String := ""
  err : String := ""
  status : UInt32 := 0
deriving Inhabited

end Tokei.Types
