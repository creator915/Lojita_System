import LojitaCtx.Posix.Types
namespace Reviser.Types

structure Config where
  project : String := ""
  company : String := ""
  order : List String := ["std","general","company","project"]
  excludes : String := ""
  output : String := "file"
  filePath : String := ""
  localPkg : String := ""
  recursive : Bool := false
  listDiff : Bool := false
  setStatus : Bool := false
  format : Bool := false
  generated : Bool := false
  rmUnused : Bool := false
  setAlias : Bool := false
  separate : Bool := false
  cache : Bool := false
  version : Bool := false
  versionOnly : Bool := false
  paths : List String := []
  deriving Inhabited, Repr

structure ImportSpec where
  path : String
  name : String := ""
  raw : Bool := false
  after : String := ""
  deriving Inhabited, Repr

structure ExitInfo where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  logMsg : String := ""
  deriving Inhabited, Repr

end Reviser.Types
