import LojitaCtx.Posix.Types
namespace Dutree.Types

structure Options where
  depth : Option Nat := none
  aggr : Option Nat := none
  usage : Bool := false
  bytes : Bool := false
  filesOnly : Bool := false
  excludes : List String := []
  noHidden : Bool := false
  ascii : Bool := false
  collectColors : Bool := false
  deriving Inhabited, Repr

structure Reply where
  code : UInt32 := 0
  stdout : String := ""
  stderr : String := ""
  deriving Inhabited, Repr

inductive Command where
  | run (opts : Options) (paths : List String)
  | finish (reply : Reply)
  | checkedError (paths : List String) (reply : Reply)
  deriving Inhabited, Repr

structure FileAttr where
  kind : LojitaCtx.Posix.FileKind
  mode : Nat
  links : Nat
  deriving Inhabited

structure Mark where
  file : FileAttr
  target : Option FileAttr := none
  deriving Inhabited

inductive Tree where
  | node (name : String) (size : Nat) (children : List Tree) (mark : Option Mark := none)
  deriving Inhabited

def Tree.name : Tree → String | .node n _ _ _ => n

def Tree.size : Tree → Nat | .node _ s _ _ => s

def Tree.children : Tree → List Tree | .node _ _ cs _ => cs

def Tree.mark : Tree → Option Mark | .node _ _ _ m => m

structure Scanned where
  roots : List Tree := []
  diagnostics : String := ""
  code : UInt32 := 0
  deriving Inhabited

end Dutree.Types
