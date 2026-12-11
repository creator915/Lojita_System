import LojitaCtx.Posix.Types
namespace Tiny.Types
open LojitaCtx.Posix

def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""
def baseName (s : String) := (s.splitOn "/").getLast?.getD s
def trim (s : String) := s.trimAscii.toString

structure Loc where
  file : String
  line : Nat
  code : String
  context : String := ""
  deriving Inhabited, Repr

def Loc.msg (l : Loc) (msg : String) :=
  l.context ++ l.file ++ ":" ++ toString l.line ++ ": " ++ msg ++ "\n"

structure ProductFile where
  name : String
  data : Bytes
  mode : Nat := 420
  deriving Inhabited

structure Result where
  out : String := ""
  err : String := ""
  rc : Nat := 0
  files : List ProductFile := []
  deriving Inhabited

def Result.join (a b : Result) : Result :=
  ⟨a.out ++ b.out, a.err ++ b.err, max a.rc b.rc, a.files ++ b.files⟩

def fail (msg : String) : Result := { err := "tcc: error: " ++ msg ++ "\n", rc := 1 }

structure CUnit where
  name : String
  lines : List Loc
  flags : List String
  native : Bytes := []
  deriving Inhabited

abbrev Inputs := List (String × Bytes)
end Tiny.Types
