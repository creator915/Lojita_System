import Pig.Types
namespace Pig.Stored
open Pig.Types

def u16 (acc : ByteArray) (x : Nat) :=
  (acc.push x.toUInt8).push ((x >>> 8).toUInt8)

def block (out : ByteArray) (input : ByteArray) (i n : Nat) (final : Bool) : ByteArray :=
  let hdr := u16 (u16 (out.push (if final then 1 else 0)) n) (65535 - n)
  hdr ++ input.extract i (i+n)

def buildChunk (cfg : Opts) (input : ByteArray) (atPos count : Nat) (final : Bool) (ini : ByteArray) : ByteArray := Id.run do
  let capacity := cfg.blockKiB * 1024
  let mut out := ini
  let mut i := atPos
  let mut left := count
  let mut room := capacity
  if count == 0 then return block out input i 0 final
  for _ in [:(count / 32768 + 3)] do
    if left == 0 then break
    let bound := min 65535 (room - 5)
    let size := if cfg.processes == 1 && bound >= 32768 then min left bound else min left 65535
    out := block out input i size (final && size == left)
    let consumed := size + 5
    room := if consumed < room then room - consumed else capacity - ((consumed - room) % (max 1 capacity))
    i := i + size
    left := left - size
  if !final && cfg.independent then
    out := block (block out input 0 0 false) input 0 0 false
  return out

def deflate (cfg : Opts) (input : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let size := max 1 (cfg.blockKiB * 1024)
  for b in [:max 1 ((input.size + size - 1) / size)] do
    let i := b * size
    let n := min size (input.size - i)
    out := buildChunk cfg input i n (i+n == input.size) out
  return out
end Pig.Stored
