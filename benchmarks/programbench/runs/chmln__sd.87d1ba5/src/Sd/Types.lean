import Std.Data.HashMap.Basic
namespace Sd.Types

structure Options where
  find : String := ""
  replacement : String := ""
  files : List String := []
  preview : Bool := false
  fixed : Bool := false
  flags : String := ""
  limit : Nat := 0
  deriving Inhabited

structure Flags where
  insensitive : Bool := false
  multi : Bool := true
  dotAll : Bool := false
  unicode : Bool := true
  ignoreSpace : Bool := false
  swapGreed : Bool := false
  crlf : Bool := false
  syntaxOnly : Bool := false
  deriving Inhabited

inductive Cls where
  | single (c : Char)
  | range (lo hi : Char)
  | prop (name : String)
  | neg (a : Cls)
  | union (a b : Cls)
  | inter (a b : Cls)
  | diff (a b : Cls)
  | symDiff (a b : Cls)
  | empty
  deriving Inhabited

inductive PosTest where
  | start | finish | lineStart | lineEnd
  | boundary | nonBoundary | wordStart | wordEnd | startHalf | endHalf
  deriving Inhabited, BEq

inductive Rx where
  | epsilon
  | lit (c : Char) (f : Flags)
  | cls (s : Cls) (f : Flags)
  | dot (f : Flags)
  | pos (a : PosTest) (f : Flags)
  | cat (a b : Rx)
  | alt (a b : Rx)
  | rep (a : Rx) (min : Nat) (max : Option Nat) (greedy : Bool)
  | group (idx : Nat) (a : Rx)
  deriving Inhabited

structure Pat where
  expr : Rx
  groups : Nat
  names : List (String × Nat)
  deriving Inhabited

abbrev Span := Nat × Nat

structure Hit where
  lo : Nat
  hi : Nat
  caps : Array (Option Span)
  deriving Inhabited

inductive ParseCLI where
  | run (opts : Options)
  | exit (code : UInt32) (stdout stderr : String)

end Sd.Types
