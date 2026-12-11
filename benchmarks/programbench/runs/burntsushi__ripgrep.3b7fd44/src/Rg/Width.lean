import Rg.Unicode
import Rg.RegexInput
import LojitaCtx.Posix.Types
namespace Rg.Width
open LojitaCtx.Posix Rg.RegexInput

private def inside (n lo hi : Nat) : Bool := lo ≤ n && n ≤ hi
private def prop (s : String) : Nat → Bool := (Rg.Unicode.property? s).getD (fun _ => false)
private def extending := prop "graphemeextend"
private def spacing := prop "mc"
private def picture := prop "extendedpictographic"
private def control (k : Nat) := k < 32 || inside k 127 159 || k == 0x2028 || k == 0x2029
private def ri (k : Nat) := inside k 0x1F1E6 0x1F1FF
private def pre (k : Nat) := inside k 0x600 0x605 || [0x6dd,0x70f,0x890,0x891,0x8e2,0xd4e,0x110bd,0x110cd].contains k
private def hangs (n : Nat) : Nat :=
  if inside n 0x1100 0x115f || inside n 0xa960 0xa97c then 1
  else if inside n 0x1160 0x11a7 || inside n 0xd7b0 0xd7c6 then 2
  else if inside n 0x11a8 0x11ff || inside n 0xd7cb 0xd7fb then 3
  else if inside n 0xac00 0xd7a3 then (if (n-0xac00)%28 == 0 then 4 else 5)
  else 0

private def hang (a b : Nat) : Bool := (a == 1 && (b == 1 || b == 2 || b >= 4)) ||
  ((a == 2 || a == 4) && (b == 2 || b == 3)) || ((a == 3 || a == 5) && b == 3)

private def scan (a : Tape) : Nat → Nat → Nat → Nat → Nat → Bool → Bool → Nat
  | 0, i, _, _, _, _, _ => i
  | fuel+1, i, room, prev, flags, pict, join =>
    if i >= a.size then i else
    let (k,w) := scalar a i
    let ext := k >= 128 && (extending k || inside k 0x1f3fb 0x1f3ff)
    let stick := i != 0 && ((prev == 13 && k == 10) || (!control prev && !control k &&
      (ext || (k >= 128 && spacing k) || k == 0x200d || pre prev ||
       (join && picture k) || (ri k && flags%2 == 1) || hang (hangs prev) (hangs k))))
    if !stick && room == 0 then i else scan a fuel (i+w) (if stick then room else room-1) k
      (if ri k then flags+1 else 0) (if ext then pict else k >= 128 && picture k) (k == 0x200d && pict)

/-- Byte boundary after the first n displayed grapheme clusters. -/
def budget (xs : Bytes) (n : Nat) : Nat :=
  let a := xs.toArray
  scan a (a.size+1) 0 n 0 0 false false

end Rg.Width
