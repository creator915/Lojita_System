import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
import LojitaCtx.Io.Buf
import LojitaCtx.Io.FsLib
namespace Caps.Types
open LojitaCtx.Posix LojitaCtx.Io

def hIo : .fdIoCap ∈ CoreCaps := .head _
def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)
def hTty : .ttyCap ∈ CoreCaps := .tail _ (.tail _ (.head _))
def hClock : .clockCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
def hEnv : .envCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
def hProc : .procCap ∈ CoreCaps := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))

def bs (s : String) : Bytes := s.toUTF8.data.toList
def str (b : Bytes) : String := (String.fromUTF8? b.toByteArray).getD ""
def joinPath (dir name : String) : String :=
  if dir == "" || dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

abbrev Pairs := List (String × String)
def lookup (xs : Pairs) (key : String) : Option String :=
  (xs.find? (fun x => x.1 == key)).map Prod.snd

structure Options where
  home : String := ""
  config : String := ""
  dir : String := ""
  fmt : String := "d%Y_%m_%d.md"
  sunday : Bool := false
  firstSection : Bool := false
  password : String := ""
  encrypt : Bool := false
  decrypt : Bool := false
  ini : Pairs := []
  env : Pairs := []
  deriving Inhabited, Repr

structure Date where
  year : Nat := 1970
  month : Nat := 1
  day : Nat := 1
  deriving Inhabited, BEq, Repr

structure Entry where
  date : Date
  path : String
  body : String
  deriving Inhabited, Repr

def say (fd : Fd) (s : String) :=
  (writeAll hIo {fd, remaining := bs s}).map (fun _ => ())
def fail (s : String) :=
  (say 2 ("Captain's log encountered an error: \n " ++ s ++ "\n")).map (fun _ => (1 : UInt32))
def readPath (s : String) := FsLib.readFileAll hIo hFs (bs s)
def writePath (s : String) (data : Bytes) := FsLib.writeFileTrunc hIo hFs (bs s) data

end Caps.Types
