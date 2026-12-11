import LojitaCtx.Posix.Types
namespace Br.EncodeBits

/-- The next field starts at bit `used` of the pending byte. -/
structure Writer where
  out : Array UInt8 := #[]
  carry : Nat := 0
  used : Nat := 0
  deriving Inhabited

private def drain : Nat → Array UInt8 → Nat → Array UInt8
  | 0, out, _ => out
  | n+1, out, v => drain n (out.push v.toUInt8) (v >>> 8)

/-- Append an integer field, least significant bit first. -/
def Writer.bits (w : Writer) (n v : Nat) : Writer := Id.run do
  let used := w.used + n
  let value := w.carry ||| ((v % (1 <<< n)) <<< w.used)
  let k := used / 8
  return ⟨drain k w.out value, value >>> (8*k), used % 8⟩

def Writer.align (w : Writer) : Writer :=
  if w.used == 0 then w else ⟨w.out.push w.carry.toUInt8, 0, 0⟩

def Writer.bitSize (w : Writer) : Nat := 8 * w.out.size + w.used

def Writer.raw (w : Writer) (data : Array UInt8) : Writer :=
  ⟨w.align.out ++ data, 0, 0⟩

def Writer.finish (w : Writer) : Array UInt8 := w.align.out

/-- RFC 7932 §9.1, with the large-window escape when lgwin exceeds 24. -/
def window (lgwin : Nat) : Writer :=
  let w : Writer := {}
  if lgwin > 24 then (w.bits 8 17).bits 6 lgwin
  else if lgwin ≥ 18 then w.bits 4 (2 * (lgwin - 17) + 1)
  else if lgwin == 16 then w.bits 1 0
  else if lgwin == 17 then w.bits 7 1
  else w.bits 7 (16 * (lgwin - 8) + 1)

def lastEmpty (w : Writer) : Writer := w.bits 2 3

def blockHeader (w : Writer) (n : Nat) (last raw : Bool) : Writer :=
  let nyb := if n ≤ 65536 then 4 else if n ≤ 1048576 then 5 else 6
  let h := if last then w.bits 2 1 else w.bits 1 0
  let h := (h.bits 2 (nyb - 4)).bits (4 * nyb) (n - 1)
  if last then h else h.bits 1 (if raw then 1 else 0)

def storedBlock (w : Writer) (data : Array UInt8) : Writer :=
  (blockHeader w data.size false true).raw data

def metadataBlock (w : Writer) (data : Array UInt8) : Writer :=
  let k := if data.size == 0 then 0 else ((data.size - 1).log2 / 8 + 1)
  let w := ((w.bits 4 6).bits 2 k).bits (8 * k) (data.size - 1)
  w.raw data

def metadata (w : Writer) (data : Array UInt8) : Writer := Id.run do
  if data.isEmpty then return metadataBlock w data
  let limit := 1 <<< 24
  let mut w := w
  for k in [0:(data.size + limit - 1) / limit] do
    w := metadataBlock w (data.extract (k * limit) ((k+1)*limit))
  return w

/-- Width of the smallest RFC window capable of holding all n preceding bytes. -/
def fitWindow (n : Nat) : Nat := min 24 (max 10 ((n + 15).log2 + 1))

def storedStream (w : Writer) (src : Array UInt8) (limit : Nat := 16777216) :
    Array UInt8 := Id.run do
  let cap := max 1 (min limit (1 <<< 24))
  let mut w := w
  for i in [0:(src.size + cap - 1) / cap] do
    w := storedBlock w (src.extract (i*cap) ((i+1)*cap))
  return (lastEmpty w).finish

end Br.EncodeBits

