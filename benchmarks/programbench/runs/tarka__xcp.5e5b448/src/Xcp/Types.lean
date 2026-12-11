import LojitaCtx.Posix.Types
namespace Xcp.Types

structure Options where
  verbose : Nat := 0
  recursive : Bool := false
  dereference : Bool := false
  workers : Nat := 4
  blockSize : Nat := 1000000
  noClobber : Bool := false
  force : Bool := false
  gitignore : Bool := false
  glob : Bool := false
  noProgress : Bool := false
  noPerms : Bool := false
  noTimestamps : Bool := false
  ownership : Bool := false
  driver : String := "parfile"
  noTarget : Bool := false
  target : Option String := none
  fsync : Bool := false
  reflink : String := "auto"
  backup : String := "none"
  deriving Inhabited, Repr

structure Invocation where
  opts : Options := {}
  paths : List String := []
  deriving Inhabited, Repr

structure Output where
  code : UInt32 := 0
  stdout : String := ""
  stderr : String := ""
  deriving Inhabited, Repr

def failure (msg : String) : Output := { code := 1, stderr := "Error: " ++ msg ++ "\n" }

structure IgnoreRule where
  pattern : String
  dirsOnly : Bool := false
  negate : Bool := false
  rooted : Bool := false
  deriving Inhabited, Repr

end Xcp.Types
