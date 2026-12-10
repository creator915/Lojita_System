import LojitaCtx.Posix.Types
import LojitaCtx.Posix.Program
import LojitaCtx.Posix.PolyOp
namespace Dutree.Fixture
open LojitaCtx.Posix

def hFs : .fsPathCap ∈ CoreCaps := .tail _ (.head _)

def b (s : String) : Bytes := s.toUTF8.data.toList

def link (target name : String) : FreeSys CoreCaps (Ret Unit) :=
  FreeSys.call (PolyOp.mutate (.graph (.symlink (b target) none (b name)))).toSys hFs

def make : FreeSys CoreCaps UInt32 := do
  let _ ← link "a" "fixture/alias"
  let _ ← link "sub" "fixture/to-sub"
  let _ ← link "not-real" "fixture/dangling"
  let _ ← FreeSys.call (PolyOp.mutate (.graph (.hardlink none (b "fixture/a") none (b "fixture/a2") false))).toSys hFs
  let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none (b "fixture/sub/run")) 0o755)).toSys hFs
  let _ ← FreeSys.call (PolyOp.setAttr (.chmod (.atPath none (b "fixture/private")) 0)).toSys hFs
  return 0

def app := PosixMachine.ofFree make
end Dutree.Fixture
