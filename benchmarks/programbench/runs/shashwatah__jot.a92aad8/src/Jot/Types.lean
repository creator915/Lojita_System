import LojitaCtx.Posix.Types
namespace Jot.Types

structure Reply where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited, Repr

def blue (s : String) := "\x1b[0;34m" ++ s ++ "\x1b[0m"
def msg (s : String) : Reply := {out := s ++ "\n"}
def failure (s : String) : Reply := msg ("\x1b[0;31merror\x1b[0m: " ++ s)
def outside : Reply := failure "not inside a vault"

structure Cmd where
  name : String
  args : List String
  locations : Bool := false
  deriving Inhabited, Repr

structure JState where
  cfgDir : String := ""
  editor : String := "nvim"
  conflict : Bool := true
  -- Registered paths are the full vault roots, including their names.
  vaults : List (String × String) := []
  current : String := ""
  -- Empty at the vault root, otherwise relative to it without an initial slash.
  rel : String := ""
  deriving Inhabited, Repr, BEq

def joinPath (base child : String) : String :=
  if child == "" then base
  else if base == "" || base.endsWith "/" then base ++ child
  else base ++ "/" ++ child

def root? (s : JState) (name : String) : Option String :=
  (s.vaults.find? (fun p => p.1 == name)).map Prod.snd

def here? (s : JState) : Option String :=
  (root? s s.current).map fun r => joinPath r s.rel

def normalRel (current path : String) : String :=
  let initial := if path.startsWith "/" then [] else
    ((current.splitOn "/").filter (· != "")).reverse
  let parts := (path.splitOn "/").foldl (init := initial) fun acc p =>
    if p == "" || p == "." then acc else if p == ".." then acc.drop 1 else p :: acc
  String.intercalate "/" parts.reverse

def noteFileName (n : String) : String := if n.endsWith ".md" then n else n ++ ".md"

def noteDisplay (file : String) : String :=
  let stem := (file.dropEnd 3).toString
  if !stem.isEmpty && stem != "." && stem != ".." && noteFileName stem == file then stem else file

def baseName (s : String) : String := ((s.splitOn "/").filter (· != "")).getLast?.getD ""
def parentPath (s : String) : String :=
  let p := String.intercalate "/" ((s.splitOn "/").dropLast)
  if p == "" && s.startsWith "/" then "/" else p

end Jot.Types
