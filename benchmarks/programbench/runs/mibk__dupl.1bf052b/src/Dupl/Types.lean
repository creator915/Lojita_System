import Std.Data.HashMap.Basic
namespace Dupl.Types

structure Token where
  val : String
  tag : String
  lo : Nat
  hi : Nat
  deriving Inhabited, Repr

abbrev Toks := Array Token

structure Node where
  kind : String
  lo : Nat
  hi : Nat
  kids : List Node := []
  deriving Inhabited

structure Source where
  path : String
  data : ByteArray
  deriving Inhabited

structure Frag where
  file : Nat
  lo : Nat
  hi : Nat
  deriving Inhabited, BEq, Repr

structure Output where
  stdout : ByteArray
  stderr : String := ""
  code : UInt32 := 0
  deriving Inhabited

abbrev Groups := List (List Frag)
abbrev BlockFn := Nat → Nat → Node

structure ExprOps where
  expr : Toks → BlockFn → Nat → Nat → Node
  fields : Toks → BlockFn → Nat → Nat → Node
  funcType : Toks → BlockFn → Nat → Nat → Node

def tok (ts : Toks) (i : Nat) : Token := ts[i]?.getD default
def val (ts : Toks) (i : Nat) : String := (tok ts i).val

def node (ts : Toks) (k : String) (l h : Nat) (cs : List Node := []) : Node :=
  ⟨k, (tok ts l).lo, (tok ts (max (l+1) h - 1)).hi, cs⟩

def openDelim (s : String) : Bool := s == "(" || s == "[" || s == "{"
def closeDelim (s : String) : Bool := s == ")" || s == "]" || s == "}"

def topIndices (ts : Toks) (l h : Nat) : List Nat := Id.run do
  let mut depth := 0
  let mut out := []
  for i in [l:h] do
    let v := val ts i
    if closeDelim v then depth := depth - 1
    if depth == 0 then out := i :: out
    if openDelim v then depth := depth + 1
  return out.reverse

def mate (ts : Toks) (l h : Nat) : Nat := Id.run do
  let mut depth := 0
  for i in [l:h] do
    let v := val ts i
    if openDelim v then depth := depth + 1
    if closeDelim v then
      depth := depth - 1
      if depth == 0 then return i
  return h

def splitTop (ts : Toks) (l h : Nat) (sep : String) : List (Nat × Nat) := Id.run do
  let mut pos := l
  let mut out := []
  for i in topIndices ts l h do
    if val ts i == sep then
      if pos < i then out := (pos, i) :: out
      pos := i+1
  if pos < h then out := (pos, h) :: out
  return out.reverse

def lineOf (src : Source) (p : Nat) : Nat := Id.run do
  let mut line := 1
  for i in [0:min p src.data.size] do
    if src.data[i]! == 10 then line := line + 1
  return line

def colOf (src : Source) (p : Nat) : Nat := Id.run do
  let mut col := 1
  for i in [0:min p src.data.size] do
    if src.data[i]! == 10 then col := 1 else col := col + 1
  return col

end Dupl.Types
