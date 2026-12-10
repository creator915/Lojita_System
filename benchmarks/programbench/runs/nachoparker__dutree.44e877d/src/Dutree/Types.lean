import LojitaCtx.Posix.Types
namespace Dutree.Types

structure Options where
  depth : Option Nat := none
  aggr : Nat := 0
  usage : Bool := false
  bytes : Bool := false
  filesOnly : Bool := false
  excludes : List String := []
  noHidden : Bool := false
  ascii : Bool := false
  deriving Inhabited

structure Output where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited

inductive Command where
  | stop (msg : Output)
  | run (opts : Options) (paths : List String)
  deriving Inhabited

structure Info where
  name : String
  size : Nat
  style : String := "fi"
  deriving Inhabited

inductive Tree where
  | node (info : Info) (children : List Tree)
  deriving Inhabited

def Tree.info : Tree → Info
  | .node i _ => i

def Tree.children : Tree → List Tree
  | .node _ cs => cs

end Dutree.Types
