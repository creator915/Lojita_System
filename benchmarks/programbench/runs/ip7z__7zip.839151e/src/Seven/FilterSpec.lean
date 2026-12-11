import LojitaCtx.Posix.Types
import Seven.Types
import Seven.Filters
namespace Seven.FilterSpec
open LojitaCtx.Posix Seven.Types
structure Spec where
  idNum : Nat
  props : Bytes := []
  deriving Inhabited

def id? (s : String) : Option Nat :=
  ([("bcj",0x03030103),("x86",0x03030103),("ppc",0x03030205),("ia64",0x03030401),
    ("arm",0x03030501),("armt",0x03030701),("sparc",0x03030805),("arm64",10),
    ("swap2",0x020302),("swap4",0x020304),("delta",3),("riscv",11)] : List (String × Nat)).lookup s
def parse? (s : String) : Except String (Option Spec) := do
  let parts := s.toLower.splitOn ":"
  let some idNum := id? (parts.headD "") | return none
  if idNum == 3 then
    let d := parts[1]?.getD "1"
    let some n := (if d.startsWith "d=" then (d.drop 2).toString else d).toNat? | throw "Unsupported Method"
    if n==0 || n>256 then throw "Unsupported Method"
    return some ⟨3,[(n-1).toUInt8]⟩
  return some ⟨idNum,[]⟩

def convert (idNum : Nat) (props data : Bytes) (enc : Bool) : Except String Bytes := do
  if idNum == 0x020302 || idNum == 0x020304 then
    let n := idNum%256
    let a := data.toArray
    let count := a.size/n*n
    return (a.mapIdx (fun i x => if i < count then a[i/n*n+(n-1-i%n)]! else x)).toList
  Seven.Filters.convert idNum props data enc

end Seven.FilterSpec
