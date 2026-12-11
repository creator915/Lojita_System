import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Amber.Types
open LojitaCtx.Posix

def b (s : String) : Bytes := s.toUTF8.data.toList
def s (xs : Bytes) : String := String.fromUTF8! xs.toByteArray
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

structure Opts where
  key : String := ""
  rep : String := ""
  paths : List String := []
  keyFromFile : Bool := false
  repFromFile : Bool := false
  verbose : Bool := false
  regex : Bool := false
  column : Bool := false
  row : Bool := false
  binary : Bool := false
  statistics : Bool := false
  skipped : Bool := false
  preserveTime : Bool := false
  interactive : Bool := true
  recursive : Bool := true
  symlink : Bool := true
  color : Bool := true
  file : Bool := true
  skipVcs : Bool := true
  skipGitignore : Bool := true
  fixedOrder : Bool := true
  parentIgnore : Bool := true
  tbm : Bool := false
  sse : Bool := false
  maxThreads : Nat := 32
  sizePerThread : Nat := 1048576
  binCheckBytes : Nat := 256
  mmapBytes : Nat := 1048576
  deriving Inhabited

inductive ParseResult where
  | run (opts : Opts)
  | stop (code : UInt32) (out err : String)
  deriving Inhabited

structure Hit where
  lo : Nat
  hi : Nat
  replacement : Bytes
  deriving Inhabited

structure WalkResult where
  paths : List String := []
  notes : List (Bool × String) := []
  deriving Inhabited

end Amber.Types
