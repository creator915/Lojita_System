import Std.Data.HashMap.Basic
namespace Srgn.Types

structure Span where
  start : Nat
  stop : Nat
  deriving Inhabited, Repr, BEq

structure Hit extends Span where
  groups : List (String × String) := []
  deriving Inhabited, Repr

structure LangScope where
  lang : String
  kind : String := "prepared"
  value : String
  deriving Inhabited, Repr

structure Config where
  scope : Option String := none
  replacement : Option String := none
  flags : List String := []
  langs : List LangScope := []
  glob : Option String := none
  stdinDetection : String := "auto"
  stdoutDetection : String := "auto"
  verbosity : Nat := 0
  threads : Option Nat := none
  deriving Inhabited, Repr

def Config.has (c : Config) (key : String) := c.flags.contains key

def Config.active (c : Config) := c.replacement.isSome ||
  ["upper","lower","titlecase","normalize","german","symbols","delete"].any c.has

structure Response where
  code : UInt32 := 0
  out : String := ""
  err : String := ""
  deriving Inhabited, Repr

def substr (s : Array Char) (lo hi : Nat) : String := String.ofList (s.extract lo hi).toList

end Srgn.Types
