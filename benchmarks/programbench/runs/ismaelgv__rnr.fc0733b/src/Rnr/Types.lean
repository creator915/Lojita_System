import LojitaCtx.Posix.Types
import LojitaCtx.Oracle.PosixFunctor
namespace Rnr.Types

open LojitaCtx.Posix LojitaCtx.Oracle

inductive Mode where
  | regex
  | fromFile
  | toAscii
  deriving BEq, Repr, Inhabited

structure Config where
  mode : Mode := .regex
  force : Bool := false
  backup : Bool := false
  silent : Bool := false
  color : String := "auto"
  dump : Bool := false
  dumpPrefix : String := "rnr-"
  noDump : Bool := false
  limit : Nat := 1
  transform : String := ""
  includeDirs : Bool := false
  recursive : Bool := false
  maxDepth : Option Nat := none
  hidden : Bool := false
  undo : Bool := false
  expression : String := ""
  replacement : String := ""
  paths : List String := []
  deriving Repr, Inhabited

inductive Action where
  | run (cfg : Config)
  | exitWith (status : UInt32) (out err : String)
  deriving Inhabited

structure Op where
  source : String
  target : String
  deriving BEq, Repr, Inhabited

def b (s : String) : Bytes := s.toUTF8.data.toList
def str (v : Bytes) : String := String.fromUTF8! v.toByteArray

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

end Rnr.Types
