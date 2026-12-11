import LojitaCtx.Posix.Types
namespace Dutree.Types
open LojitaCtx.Posix

structure Options where
  depth : Option Nat := none
  aggr : Option Nat := none
  usage : Bool := false
  bytes : Bool := false
  filesOnly : Bool := false
  exclude : List String := []
  noHidden : Bool := false
  ascii : Bool := false
  paths : List String := []
  deriving Inhabited, Repr

structure Output where
  leadingErr : String := ""
  out : String := ""
  err : String := ""
  trailingOut : String := ""
  code : UInt32 := 0
  deriving Inhabited, Repr

inductive Command where
  | run (opts : Options)
  | exit (result : Output)
  deriving Inhabited, Repr

structure Entry where
  name : String
  size : Nat
  kind : FileKind := .regular
  mode : Nat := 0
  path : String := ""
  linkTargetExists : Option Bool := none
  deriving Inhabited, Repr

inductive Tree where
  | node (info : Entry) (children : List Tree)
  deriving Inhabited

def Tree.info : Tree → Entry
  | .node e _ => e

def Tree.children : Tree → List Tree
  | .node _ xs => xs

structure Scanned where
  roots : List Tree := []
  messages : Output := {}
  deriving Inhabited

def b (s : String) : Bytes := s.toUTF8.data.toList

def fromB (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

end Dutree.Types
