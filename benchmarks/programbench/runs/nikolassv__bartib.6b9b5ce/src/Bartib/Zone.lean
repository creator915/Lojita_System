import LojitaCtx.Posix.Types
namespace Bartib.Zone

/-- A TZif transition table stores UTC epochs and signed offsets in big-endian
    order. Use the wide table, when present, rather than narrowing the clock. -/
private def be (a : ByteArray) (i n : Nat) : Nat :=
  (List.range n).foldl (fun acc j => acc * 256 + (a[i+j]?.getD 0).toNat) 0

private def signed (a : ByteArray) (i n : Nat) : Int :=
  let v := be a i n
  let modulus := 256 ^ n
  if v < modulus / 2 then Int.ofNat v else Int.ofNat v - Int.ofNat modulus

structure Header where
  gmtcnt : Nat
  stdcnt : Nat
  leapcnt : Nat
  timecnt : Nat
  typecnt : Nat
  charcnt : Nat

private def header (a : ByteArray) (k : Nat) : Option Header :=
  if a.size < k+44 || be a k 4 != 0x545a6966 then none
  else some ⟨be a (k+20) 4, be a (k+24) 4, be a (k+28) 4,
             be a (k+32) 4, be a (k+36) 4, be a (k+40) 4⟩

private def Header.length (h : Header) (w : Nat) : Nat :=
  h.timecnt*(w+1) + h.typecnt*6 + h.charcnt + h.leapcnt*(w+4) + h.stdcnt + h.gmtcnt

private def decode (a : ByteArray) (off w : Nat) (h : Header) (epoch : Int) : Option Int := do
  guard (off + h.length w ≤ a.size && h.typecnt > 0)
  let indices := off + h.timecnt*w
  let types := indices + h.timecnt
  let last? := ((List.range h.timecnt).takeWhile (fun i => signed a (off+i*w) w ≤ epoch)).getLast?
  let t := last?.map (fun i => be a (indices+i) 1) |>.getD 0
  guard (t < h.typecnt)
  return signed a (types + 6*t) 4

def offset (a : ByteArray) (epoch : Int) : Option Int := do
  let h ← header a 0
  let k := 44 + h.length 4
  if be a 4 1 != 0 then
    if let some h2 := header a k then
      return ← decode a (k+44) 8 h2 epoch
  decode a 44 4 h epoch

/-- Fixed-offset POSIX TZ strings use the opposite sign to ISO offsets. -/
def fixedOffset (zone : String) : Int := Id.run do
  let tail := if zone.startsWith "<" then
      ((zone.splitOn ">").drop 1).head?.getD ""
    else String.ofList (zone.toList.dropWhile Char.isAlpha)
  let cs := tail.toList
  let neg := cs.head? == some '-'
  let ns := if neg || cs.head? == some '+' then cs.drop 1 else cs
  let parts := (String.ofList (ns.takeWhile (fun c => c.isDigit || c == ':'))).splitOn ":"
  let part := fun (i : Nat) => ((parts[i]?.getD "").toNat?).getD 0
  let secs : Int := Int.ofNat (part 0 * 3600 + part 1 * 60 + part 2)
  return if neg then secs else -secs

end Bartib.Zone
