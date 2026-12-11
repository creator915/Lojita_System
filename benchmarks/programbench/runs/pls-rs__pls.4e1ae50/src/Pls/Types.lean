import LojitaCtx.Posix.Types
namespace Pls.Types
open LojitaCtx.Posix

structure Opts where
  paths : List String := []
  det : List String := ["none"]
  header : Bool := true
  unit : String := "binary"
  grid : Bool := false
  down : Bool := false
  icon : Bool := true
  suffix : Bool := true
  sym : Bool := true
  collapse : Bool := true
  align : Bool := true
  typ : List String := ["all"]
  imp : Int := 0
  exclude : List String := []
  only : List String := []
  sort : List String := ["cat", "cname"]
  color : Bool := false
  width : Nat := 0
  tzShift : Int := 0
  deriving Repr, Inhabited

structure Node where
  path : String
  name : String
  st : StatObs
  target : Option String := none
  targetStat : Option StatObs := none
  linkHops : List String := []
  linkLoop : Bool := false
  linkError : Option String := none
  btimeNs : Nat := 0
  user : String := "root"
  group : String := "root"
  git : String := ""
  importance : Int := 0
  glyph : String := " "
  paintStyle : String := ""
  principalName : Option String := none
  deriving Repr, Inhabited

structure Output where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  deriving Repr, Inhabited

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hNet : .netCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.head _)))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
def bytes (s : String) : Bytes := s.toUTF8.data.toList
def str (bs : Bytes) : String := (String.fromUTF8? bs.toByteArray).getD ""

end Pls.Types
