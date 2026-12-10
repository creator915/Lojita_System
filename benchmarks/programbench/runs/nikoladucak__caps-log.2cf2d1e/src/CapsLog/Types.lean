import LojitaCtx.Posix.Types
namespace CapsLog.Types

structure Date where
  year : Nat := 1970
  month : Nat := 1
  day : Nat := 1
  deriving Inhabited, BEq, Repr

structure AnnualEvent where
  name : String
  month : Nat
  day : Nat
  groupName : String := ""
  deriving Inhabited, Repr

structure Config where
  help : Bool := false
  configPath : String := "~/.caps-log/config.ini"
  logDir : String := "~/.caps-log/day/"
  nameFormat : String := "d%y_%m_%d.md"
  sundayStart : Bool := false
  firstLineSection : Bool := false
  password : Option String := none
  encrypt : Bool := false
  decrypt : Bool := false
  gitEnabled : Bool := false
  repoRoot : String := ""
  remoteName : String := "origin"
  branchName : String := "master"
  sshKey : String := ""
  sshPubKey : String := ""
  recentWindow : Nat := 60
  events : List AnnualEvent := []
  theme : List (String × String) := []
  deriving Inhabited

structure Entry where
  date : Date
  name : String
  body : String
  deriving Inhabited

inductive Focus where
  | calendar | sections | tags
  deriving BEq, Inhabited

structure View where
  today : Date
  cursor : Date
  focus : Focus := .calendar
  sectionIndex : Nat := 0
  tagIndex : Nat := 0
  scratch : Bool := false
  noteIndex : Nat := 0
  deriving Inhabited

structure Note where
  name : String
  body : String
  deriving Inhabited

inductive Action where
  | stay | quit | editDay | deleteDay | editNote | newNote | deleteNote
  deriving BEq, Inhabited

end CapsLog.Types
