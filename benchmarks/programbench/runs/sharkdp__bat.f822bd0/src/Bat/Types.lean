import LojitaCtx.Posix.Types
namespace Bat.Types
open LojitaCtx.Posix

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""
def repeatChar (n : Nat) (c : Char) := String.ofList (List.replicate n c)

-- Canonical long option names (without --), in order, including repetitions.
abbrev Options := List (String × String)
def vals (os : Options) (k : String) := (os.filter (fun o => o.1 == k)).map Prod.snd
def has (os : Options) (k : String) := os.any (fun o => o.1 == k)
def getOpt (os : Options) (k : String) (d : String := "") := (vals os k).getLast?.getD d

structure Config where
  opts : Options := []
  color : Bool := false
  decorated : Bool := false
  styles : List String := []
  theme : String := "Monokai Extended"
  truecolor : Bool := false
  italic : Bool := false
  width : Nat := 80
  wrapMode : String := "never"
  tabs : Nat := 0
  showAll : Bool := false
  caret : Bool := false
  deriving Inhabited

-- One piece of content, with its SGR parameters (empty if unstyled).
abbrev Span := String × String
structure Line where
  number : Nat
  spans : List Span
  eol : String := "\n"
  highlighted : Bool := false
  snip : Bool := false
  change : String := ""
  deriving Inhabited

structure Info where
  name : String := "STDIN"
  size : Option Nat := none
  binary : Bool := false
  empty : Bool := false
  first : Bool := true
  git : Bool := false
  deriving Inhabited
end Bat.Types
