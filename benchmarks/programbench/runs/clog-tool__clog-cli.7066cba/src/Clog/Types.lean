import LojitaCtx.Posix.Types
namespace Clog.Types

structure Opts where
  repository : Option String := none
  fromRef : Option String := none
  toRef : Option String := none
  format : Option String := none
  gitDir : Option String := none
  workTree : Option String := none
  subtitle : Option String := none
  outfile : Option String := none
  config : Option String := none
  infile : Option String := none
  setversion : Option String := none
  linkStyle : Option String := none
  changelog : Option String := none
  latestTag : Bool := false
  major : Bool := false
  minor : Bool := false
  patch : Bool := false
  sections : List (String × List String) := []
  deriving Inhabited, Repr

structure Response where
  code : UInt32 := 0
  stdout : String := ""
  stderr : String := ""
  deriving Inhabited, Repr

structure Commit where
  hash : String
  subject : String
  body : String
  deriving Inhabited, Repr

end Clog.Types
