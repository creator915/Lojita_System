import Caps.Runtime
import Caps.Types
import LojitaCtx.Posix.Types
namespace Caps.Zone
open LojitaCtx.Posix Caps.Runtime Caps.Types

def field (a : Array UInt8) (pos width : Nat) : Nat :=
  (List.range width).foldl (fun n i => n * 256 + (a[pos+i]?.getD 0).toNat) 0

def signedField (a : Array UInt8) (pos w : Nat) : Int :=
  let v := field a pos w
  if (a[pos]?.getD 0).toNat < 128 then Int.ofNat v
  else Int.ofNat v - Int.ofNat (2 ^ (8 * w))

structure Table where
  changes : List (Int × Nat)
  offsets : Array Int

def record (a : Array UInt8) (h width : Nat) : Option Table := do
  let num := field a (h+32) 4
  let count := field a (h+36) 4
  let start := h+44
  let idx := start+width*num
  let off := idx+num
  if count == 0 || count > 256 || off + count*6 > a.size then none else
    some { changes := (List.range num).reverse.map (fun i => (signedField a (start+i*width) width, (a[idx+i]?.getD 0).toNat))
           offsets := ((List.range count).map fun i => signedField a (off+i*6) 4).toArray }

def parse (data : Bytes) : Option Table :=
  if data.take 4 != bs "TZif" then none else
  let a := data.toArray
  if (a[4]?.getD 0) == 0 then record a 0 4 else
    let h := 44 + field a 20 4 + field a 24 4 + field a 28 4 * 8 +
      field a 32 4 * 5 + field a 36 4 * 6 + field a 40 4
    (record a h 8).orElse fun _ => record a 0 4

def localSeconds (t : Table) (utc : Nat) : Nat :=
  let which := ((t.changes.find? (fun p => p.1 ≤ (utc : Int))).map Prod.snd).getD 0
  ((utc : Int) + (t.offsets[which]?.getD 0)).toNat

def load (tz : Option String) : M (Option Table) := do
  let path := match tz with
    | none => "/etc/localtime"
    | some raw =>
      let name := if raw.startsWith ":" then (raw.drop 1).toString else raw
      if name == "" || (name.splitOn "/").contains ".." then "" else
      if name.startsWith "/usr/share/zoneinfo/" || name == "/etc/localtime" then name else
      if name.startsWith "/" then "" else joinPath "/usr/share/zoneinfo" name
  if path.isEmpty then return none
  let .ok data ← perform (.load path) | return none
  return parse data

end Caps.Zone
