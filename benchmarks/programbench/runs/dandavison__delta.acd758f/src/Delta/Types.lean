import Std.Data.HashMap
namespace Delta.Types

abbrev Options := List (String × String)
def lookup (xs : Options) (name : String) : Option String :=
  (xs.find? (fun p => p.1 == name)).map Prod.snd

structure Cfg where
  opts : Options := []
  light : Bool := false
  rgb : Bool := false
  theme : String := "Monokai Extended"
  width : Nat := 80
  variableWidth : Bool := false
  side : Bool := false
  numbers : Bool := false
  keep : Bool := false
  tabs : Nat := 8
  deriving Inhabited

def Cfg.get (c : Cfg) (name : String) (fallback := "") : String :=
  (lookup c.opts name).getD fallback
def Cfg.has (c : Cfg) (name : String) : Bool := (lookup c.opts name).isSome
def Cfg.flag (c : Cfg) (name : String) : Bool := c.get name == "true"
def Cfg.num (c : Cfg) (name : String) (d : Nat) : Nat := (c.get name).toNat?.getD d

def spaces (n : Nat) := String.ofList (List.replicate n ' ')
def trim (s : String) := s.trimAscii.toString
def drop (s : String) (n : Nat) := (s.drop n).toString
def take (s : String) (n : Nat) := (s.take n).toString
def words (s : String) := (s.splitOn " ").filter (· != "")
def lines (s : String) :=
  let ls := s.splitOn "\n"
  if s.endsWith "\n" || s.isEmpty then ls.dropLast else ls
def esc := "\x1b["
def reset := esc ++ "0m"

-- Explicit blank lines differ from unmatched rows in a side-by-side diff.
structure Edited where
  line : String
  emph : List Bool := []
  deriving Inhabited
abbrev Row := Option Edited × Option Edited
-- Color of a syntax token is the foreground SGR parameter, without ESC[ or m.
abbrev Tokens := List (String × String)

end Delta.Types
