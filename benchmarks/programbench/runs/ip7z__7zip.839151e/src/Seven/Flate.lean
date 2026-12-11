import LojitaCtx.Posix.Types
import Seven.Inflate
import Seven.Deflate
namespace Seven.Flate
open LojitaCtx.Posix

-- Also useful for wrappers with a trailer or concatenated members.
def inflatePrefix (bs : Bytes) (limit : Option Nat := none) : Except String (Bytes × Nat) :=
  Seven.Inflate.runArray bs.toArray limit

def inflate (bs : Bytes) : Except String Bytes := Prod.fst <$> inflatePrefix bs

def deflate (bs : Bytes) : Bytes := Seven.Deflate.compress bs

end Seven.Flate
