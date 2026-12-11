import LojitaCtx.Posix.Types
import Seven.Types
import Seven.CabMeta
namespace Seven.CabBlocks
open LojitaCtx.Posix Seven.Types Seven.CabMeta

def dataError := "Data Error"
def unavailable := "Unavailable Data"
def unsupported := "Unsupported Method"

structure Chunk where
  data : Array UInt8
  unpack : Nat

structure Expanded where
  bytes : Array UInt8 := #[]
  problem : String := ""
  deriving Inhabited

-- Longitudinal parity on DWORDs. The incomplete word (if any) has
-- its bytes REVERSED with respect to the little-endian complete words.
def checksum (a : Array UInt8) (start count : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:count/4] do s := s ^^^ u32 a (start + 4*i)
  let mut tail := 0
  for i in [count/4*4:count] do tail := (tail <<< 8) ||| byteAt a (start+i)
  return s ^^^ tail

private def readChunk (a : Array UInt8) (p stop reserve : Nat) :
    Except String (Chunk × Nat) := do
  let start := p + 8 + reserve
  if start > stop then throw shortInput
  let n := u16 a (p+4)
  let size := u16 a (p+6)
  if start+n > stop then throw shortInput
  let sum := u32 a p
  if sum != 0 && sum != (checksum a start n ^^^ checksum a (p+4) (4+reserve)) then
    throw dataError
  if size == 0 then throw unavailable -- fragment; needs the next cabinet
  if size > 32768 then throw dataError
  return (⟨a.extract start (start+n), size⟩, start+n)

-- All successful frames preceding a failed frame remain usable. No bytes
-- from a failing frame (including checksum failures) can reach any Entry.
def runFolder {S : Type} (initial : S) (step : S → Chunk → Except String (Array UInt8 × S))
    (a : Array UInt8) (c : Cabinet) (f : Folder) (stop need : Nat) : Expanded := Id.run do
  let mut state := initial
  let mut out := #[]
  let mut p := f.start
  if f.count != 0 && p < c.tableEnd then return ⟨#[], dataError⟩
  let bound := min (min c.size a.size) stop
  for _ in [0:f.count] do
    if out.size ≥ need then break
    match readChunk a p bound c.dataReserve with
    | .error e => return ⟨out, e⟩
    | .ok (chunk, q) =>
      match step state chunk with
      | .error e => return ⟨out, e⟩
      | .ok (frame, next) =>
        if frame.size != chunk.unpack then return ⟨out, dataError⟩
        state := next
        out := out ++ frame
        p := q
  return ⟨out, ""⟩

def stored (_ : Unit) (chunk : Chunk) : Except String (Array UInt8 × Unit) :=
  if chunk.data.size == chunk.unpack then .ok (chunk.data, ()) else .error dataError

abbrev Inflater := Array UInt8 → Option Nat → Bool → Except String (Bytes × Nat)

-- MSZIP restarts the DEFLATE coding tables at CK, but NOT the folder
-- dictionary. A byte-aligned nonfinal stored block supplies that dictionary
-- to an ordinary raw-DEFLATE reader, without changing any coded distance.
def zipFrame (inflate : Inflater) (history : Array UInt8) (chunk : Chunk) :
    Except String (Array UInt8 × Array UInt8) := do
  let a := chunk.data
  if a.size < 3 || u16 a 0 != 0x4b43 then throw dataError
  let raw := a.extract 2 a.size
  let n := history.size
  let input := if n == 0 then raw else
    ([0] ++ le 2 n ++ le 2 (65535-n)).toArray ++ history ++ raw
  let .ok (decoded, _) := inflate input (some (n+chunk.unpack)) false | throw dataError
  let bytes := decoded.toArray
  if bytes.size != n+chunk.unpack then throw dataError
  return (bytes.extract n bytes.size, bytes.extract (bytes.size-32768) bytes.size)

-- Bound each physical CFDATA stream by the next nonempty stream, even
-- if the CFFOLDER directory happens not to be in physical offset order.
def folderEnds (c : Cabinet) : Array Nat := Id.run do
  let mut starts : Array (Nat × Nat) := #[]
  for i in [0:c.folders.size] do
    let f := c.folders[i]!
    if f.count != 0 then starts := starts.push (f.start, i)
  let sorted := starts.qsort (fun a b => a.1 < b.1)
  let mut ends := Array.replicate c.folders.size c.size
  for j in [0:sorted.size-1] do ends := ends.set! sorted[j]!.2 sorted[j+1]!.1
  return ends

end Seven.CabBlocks
