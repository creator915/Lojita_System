import Ztool.Types

namespace Ztool.HuffBits
open Ztool.Types

/-- A partial last byte is kept outside `bytes`. All fields are appended low bit first. -/
structure Writer where
  bytes : Data := #[]
  acc : Nat := 0
  used : Nat := 0
  deriving Inhabited

/-- For the bounded fields used here (0..11 bits); at most two whole bytes become ready. -/
@[inline] def put (w : Writer) (v width : Nat) : Writer :=
  let x := w.acc ||| (v <<< w.used)
  let n := w.used + width
  if n < 8 then ⟨w.bytes, x, n⟩
  else if n < 16 then ⟨w.bytes.push (UInt8.ofNat x), x >>> 8, n - 8⟩
  else ⟨(w.bytes.push (UInt8.ofNat x)).push (UInt8.ofNat (x >>> 8)), x >>> 16, n - 16⟩

/-- Byte-align a forward (probability-table) header without adding a marker. -/
def align (w : Writer) : Data :=
  if w.used == 0 then w.bytes else w.bytes.push (UInt8.ofNat w.acc)

/-- End marker for a reverse bitstream, including when the payload was byte-aligned. -/
def close (w : Writer) : Data := w.bytes.push (UInt8.ofNat (w.acc ||| (1 <<< w.used)))

end Ztool.HuffBits
