import LojitaCtx.Posix.Types
namespace Hck.Types

open LojitaCtx.Posix

structure Opts where
  inputs : List String := []
  output : Option String := none
  delimiter : String := "\\s+"
  outDelim : Option String := none
  literal : Bool := false
  useInput : Bool := false
  fields : Option String := none
  exclude : Option String := none
  headers : List String := []
  exHeaders : List String := []
  headerRegex : Bool := false
  decompress : Bool := false
  compress : Bool := false
  threads : Nat := 4
  level : Nat := 6
  noMmap : Bool := false
  crlf : Bool := false
  deriving Inhabited

inductive CliResult where
  | run (cfg : Opts)
  | exit (code : UInt32) (stdout stderr : String)
  deriving Inhabited

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def string (bs : Bytes) : String := String.fromUTF8! bs.toByteArray

end Hck.Types
