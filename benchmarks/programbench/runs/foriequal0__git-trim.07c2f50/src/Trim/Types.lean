import LojitaCtx.Posix.Types
namespace Trim.Types

structure Options where
  bases : List String := []
  protectedPatterns : List String := []
  update : Bool := false
  confirm : Bool := false
  detach : Bool := false
  noUpdate : Bool := false
  interval : Option Nat := none
  noConfirm : Bool := false
  noDetach : Bool := false
  ranges : List String := []
  dryRun : Bool := false
  deriving Inhabited, Repr

structure Result where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited, Repr

def failure (msg : String) : Result := { code := 1, err := "Error: " ++ msg ++ "\n" }

def normalizeRange (value : String) : String :=
  match value.splitOn ":" with
  | k :: s :: rest => k.trimAscii.toString ++ ":" ++ (String.intercalate ":" (s :: rest)).trimAscii.toString
  | _ => value.trimAscii.toString

def checkRange (s : String) : Option String :=
  let raw := s
  let s := normalizeRange raw
  let kind := (s.splitOn ":").headD ""
  if ["merged-local","stray","local"].contains s then none
  else if ["merged","merged-remote","diverged","remote"].contains kind && s.contains ':' then
    if s == kind ++ ":" then some "Scope parse error for delete range while parsing scope: Scope is empty"
    else none
  else some ("Invalid delete range format `" ++ raw ++ "`")

end Trim.Types
