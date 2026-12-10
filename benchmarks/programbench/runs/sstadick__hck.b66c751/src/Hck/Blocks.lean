import LojitaCtx.Posix.Types
import Hck.Bgzf
namespace Hck.Blocks

open LojitaCtx.Posix

def blockSize := 65280

/-- Keep at most this many independent members in flight. Order on the wire
    is always input order, regardless of the order in which jobs finish. -/
def width (threads : Nat) : Nat := max 1 (min threads 32)

private def encodeOne (level : Nat) (bs : Bytes) : Bytes :=
  (Hck.Bgzf.encodeBlock? level bs).getD []

private def many (level threads : Nat) (blocks : List Bytes) : Bytes :=
  if threads <= 1 || blocks.length <= 1 then blocks.flatMap (encodeOne level)
  else Id.run do
    let w := width threads
    let mut rest := blocks
    let mut acc := []
    for _ in [:(blocks.length + w - 1) / w] do
      let group := rest.take w
      rest := rest.drop w
      let jobs := group.map fun b => Task.spawn (fun _ => encodeOne level b)
      acc := (jobs.map Task.get).reverse ++ acc
    return acc.reverse.flatten

private def split (n : Nat) (data : Bytes) : List Bytes × Bytes := Id.run do
  let mut rest := data
  let mut blocks := []
  for _ in [:n] do
    let part := rest.take blockSize
    rest := rest.drop blockSize
    blocks := part :: blocks
  return (blocks.reverse,rest)

def full (level threads : Nat) (data : Bytes) (size : Nat) : Bytes × Bytes :=
  let (blocks, tail) := split (size / blockSize) data
  (many level threads blocks, tail)

def finish (level threads : Nat) (data : Bytes) : Bytes :=
  let (blocks, _) := split ((data.length + blockSize - 1) / blockSize) data
  many level threads blocks ++ Hck.Bgzf.eofMarker

end Hck.Blocks
