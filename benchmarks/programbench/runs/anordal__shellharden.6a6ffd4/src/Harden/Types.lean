import LojitaCtx.Posix.Types
namespace Harden.Types
open LojitaCtx.Posix

abbrev Input := Array UInt8

def byt (s : String) : Bytes := s.toUTF8.data.toList

def atN (d : Input) (i : Nat) : Nat := (d[i]?.map UInt8.toNat).getD 256

def slice (d : Input) (i j : Nat) : Bytes := (d.extract i j).toList

def startsAt (d : Input) (i : Nat) (s : String) : Bool := (slice d i (i + s.utf8ByteSize)) == byt s

def letter (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95

def digit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

def ident (c : Nat) : Bool := letter c || digit c

inductive Style where
  | plain | command | lhs | variable | keyword | math | doubleQ | singleQ | ansiQ | escape | comment | heredoc
  deriving Inhabited, BEq, Repr

inductive Edit where
  | keep | ins | del
  deriving Inhabited, BEq, Repr

structure Piece where
  style : Style
  edit : Edit
  bytes : Bytes
  deriving Inhabited, Repr

def keep (s : Style) (bs : Bytes) : Piece := ⟨s, .keep, bs⟩
def add (s : Style) (str : String) : Piece := ⟨s, .ins, byt str⟩
def cut (s : Style) (bs : Bytes) : Piece := ⟨s, .del, bs⟩
def seg (d : Input) (s : Style) (i j : Nat) : Piece := keep s (slice d i j)

inductive Fault where
  | eof
  | syntaxAt (pos width : Nat) (title explanation : String) (origin : Nat := 0)
  deriving Inhabited, Repr

structure Parsed where
  next : Nat
  pieces : List Piece := []
  fault : Option Fault := none
  deriving Inhabited, Repr

def token (d : Input) (s : Style) (i j : Nat) : Parsed := ⟨j, [seg d s i j], none⟩

-- A nested command list leaves its terminator unconsumed (256 means top level).
abbrev SubParser := Nat → Nat → Parsed
-- Parse a single argument atom; safe context suppresses implicit quote insertion.
-- Nested terminator and ambient literal style are supplied by the caller.
abbrev AtomParser := Nat → Bool → Nat → Style → Parsed

end Harden.Types
