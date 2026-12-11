import LojitaCtx.Posix.Types
namespace Ds.Types

def zeroTime : String := "0001-01-01T00:00:00Z"

structure Task where
  uuid : String := ""
  status : String := "pending"
  id : Nat := 0
  summary : String := ""
  notes : String := ""
  tags : List String := []
  tagsNull : Bool := false
  project : String := ""
  priority : String := "P2"
  delegatedto : String := ""
  subtasks : List String := []
  dependencies : List String := []
  created : String := zeroTime
  resolved : String := zeroTime
  due : String := zeroTime
  deriving Inhabited, Repr

structure Display where
  tty : Bool := false
  width : Nat := 80
  height : Nat := 24
  context : String := ""
  now : String := zeroTime
  cmd : String := "next"
  ids : List Nat := []
  deriving Inhabited, Repr

structure Output where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  deriving Inhabited, Repr

def red (s : String) : String := "\x1b[31m" ++ s ++ "\x1b[0m\n"
def fail (s : String) : Output := {err := red s, code := 1}

end Ds.Types
