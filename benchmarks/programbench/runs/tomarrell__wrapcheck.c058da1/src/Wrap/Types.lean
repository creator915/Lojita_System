import Std.Data.HashMap
namespace Wrap.Types

structure Options where
  targets : List String := []
  json : Bool := false
  fix : Bool := false
  diff : Bool := false
  test : Bool := true
  context : Int := -1
  verbose : Bool := false
  debug : String := ""
  cpuprofile : String := ""
  memprofile : String := ""
  trace : String := ""
  deriving Inhabited

structure Output where
  code : UInt32 := 0
  stdout : String := ""
  stderr : String := ""
  deriving Inhabited

structure Diagnostic where
  path : String
  line : Nat
  col : Nat
  message : String
  source : String := ""
  deriving Inhabited

structure Report where
  id : String
  diags : List Diagnostic := []
  error : String := ""
  deriving Inhabited

structure Settings where
  reportInternalErrors : Bool := false
  -- Full signature, defining package, and optional fully qualified interface type
  ignoreSig : String → Bool := fun _ => false
  ignore : String → String → String → Bool := fun _ _ _ => false
  -- Compilation errors in regular expressions/globs, reported per package
  error : String := ""
  deriving Inhabited

end Wrap.Types
