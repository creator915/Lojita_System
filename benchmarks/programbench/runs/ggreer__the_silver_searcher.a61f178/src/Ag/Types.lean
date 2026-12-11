import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Oracle.PosixFunctor
namespace Ag.Types
open LojitaCtx.Posix LojitaCtx.Oracle

structure Options where
  query : String := ""
  paths : List String := []
  caseMode : String := "smart"
  literal : Bool := false
  word : Bool := false
  multiline : Bool := true
  invert : Bool := false
  maxCount : Nat := 0
  before : Nat := 0
  after : Nat := 0
  numbers : Option Bool := none
  filename : Option Bool := none
  group : Option Bool := none
  dirPattern : Option String := none
  workers : Nat := 0
  pager : String := ""
  info : String := ""
  queryError : String := ""
  heading : Option Bool := none
  breaks : Option Bool := none
  color : Option Bool := none
  colorPath : String := "1;32"
  colorNum : String := "1;33"
  colorMatch : String := "30;43"
  column : Bool := false
  count : Bool := false
  listMatch : Bool := false
  listWithout : Bool := false
  allFiles : Bool := false
  onlyMatch : Bool := false
  ackmate : Bool := false
  vimgrep : Bool := false
  nul : Bool := false
  passthrough : Bool := false
  stats : Bool := false
  statsOnly : Bool := false
  width : Nat := 0
  longLines : Bool := false
  filePattern : Option String := none
  listNames : Bool := false
  exts : List String := []
  ignore : List String := []
  ignoreFile : Option String := none
  hidden : Bool := false
  unrestricted : Bool := false
  allTypes : Bool := false
  allText : Bool := false
  skipVcs : Bool := false
  searchBinary : Bool := false
  searchZip : Bool := false
  depth : Nat := 25
  recurse : Bool := true
  followLinks : Bool := false
  oneDevice : Bool := false
  parallel : Bool := false
  silent : Bool := false
  debug : Bool := false
  searchFiles : Bool := true
  deriving Inhabited

structure Span where
  start : Nat
  stop : Nat
  deriving Inhabited, Repr, BEq

structure Display where
  path : String
  fromStdin : Bool
  pipeIn : Bool
  ttyOut : Bool
  singleFile : Bool
  hadOutput : Bool
  binary : Bool
  lineBase : Nat := 0
  deriving Inhabited

structure Rendered where
  out : Bytes := []
  hits : Nat := 0
  success : Bool := false
  deriving Inhabited

structure Candidate where
  path : String
  explicitFile : Bool := false
  fifo : Bool := false
  deriving Inhabited

structure Listing where
  files : List Candidate := []
  errors : String := ""
  deriving Inhabited

def bs (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""
def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

end Ag.Types
