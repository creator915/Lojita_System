import Pix.Types
namespace Pix.Time
open Pix.Types

def two (n : Nat) := (if n < 10 then "0" else "") ++ toString n

-- Gregorian date by eras of 400 years, with the year starting in March.
def date (t : Nat) : Nat × Nat × Nat :=
  let z := t / 86400 + 719468
  let day := z % 146097
  let y := (day - day/1460 + day/36524 - day/146096) / 365
  let doy := day - (365*y + y/4 - y/100)
  let m := (5*doy+2)/153
  let year := y + z/146097 * 400 + if m ≥ 10 then 1 else 0
  let month := if m < 10 then m + 3 else m - 9
  let d := doy - (153*m+2)/5 + 1
  (year,month,d)

def timestamp (t : Nat) : String :=
  let (year,month,d) := date t
  toString year ++ "/" ++ two month ++ "/" ++ two d ++ " " ++
    two (t/3600%24) ++ ":" ++ two (t/60%60) ++ ":" ++ two (t%60)

-- TZif stores signed transitions followed by an index per transition
-- and a small array of six-byte offset records. Handle both time widths.
def signed (n half : Nat) : Int :=
  if n < half then Int.ofNat n else Int.ofNat n - Int.ofNat (2*half)

-- Compact TZif files end in a recurring POSIX rule for future years.
-- "Mm.n.d/time" denotes the n-th weekday d in month m (5 means last).
def yearStart (y : Nat) : Nat :=
  let p := y-1
  p*365 + p/4 - p/100 + p/400 - 719162

def change (y : Nat) (rule : String) (before : Int) : Option Int := do
  if !rule.startsWith "M" then return ← none
  let parts := (rule.drop 1).toString.splitOn "/"
  let [a,b,c] := (parts.headD "").splitOn "." | none
  let m ← a.toNat?
  let n ← b.toNat?
  let day ← c.toNat?
  if m < 1 || m > 12 || n < 1 || n > 5 || day > 6 then return ← none
  let first := yearStart y
  let feb := if yearStart (y+1) - first == 366 then 29 else 28
  let months := [31,feb,31,30,31,30,31,31,30,31,30,31]
  let base := first + (months.take (m-1)).sum
  let i := (7 + day - (base+4)%7)%7 + 7*(n-1)
  let i := if i ≥ months[m-1]?.getD 31 then i-7 else i
  let time := ((parts[1]?).getD "2").splitOn ":"
  let hour ← (time.headD "").toInt?
  let min ← (time[1]?.getD "0").toNat?
  return Int.ofNat ((base+i)*86400 + min*60) + hour*3600 - before

def seasonal (suffix : String) (seconds : Nat) (standard summer : Int) : Option Int := do
  let [_,start,stop] := suffix.trimAscii.toString.splitOn "," | none
  let year := (date seconds).1
  let a ← change year start standard
  let b ← change year stop summer
  let t := Int.ofNat seconds
  let dst := if a < b then a ≤ t && t < b else a ≤ t || t < b
  return if dst then summer else standard

def zoneOffset (bs : ByteArray) (seconds : Nat) : Int := Id.run do
  if be32 bs 0 != 0x545a6966 then return 0
  let next := 44 + be32 bs 20 + be32 bs 24 + 8*be32 bs 28 +
    5*be32 bs 32 + 6*be32 bs 36 + be32 bs 40
  let ext := be32 bs next == 0x545a6966
  let z := if ext then next else 0
  let stride := if ext then 8 else 4
  let n := be32 bs (z+32)
  let indices := z+44+n*stride
  if indices + n > bs.size then return 0
  let types := indices+n
  let mut standard := none
  let mut summer := none
  let mut kind := 0
  let mut past := true
  for j in [:n] do
    let pos := z+44+j*stride
    let hi := signed (be32 bs pos) 2147483648
    let epoch := if ext then hi*4294967296 + Int.ofNat (be32 bs (pos+4)) else hi
    if epoch > Int.ofNat seconds then
      past := false
      break
    kind := byte bs (indices+j)
    let offset := signed (be32 bs (types+6*kind)) 2147483648
    if byte bs (types+6*kind+4) == 0 then standard := some offset else summer := some offset
  if ext && past then
    let endPos := types + 6*be32 bs (z+36) + be32 bs (z+40) + 12*be32 bs (z+28)
                  + be32 bs (z+24) + be32 bs (z+20)
    if let some std := standard then
      if let some dst := summer then
        let rule := (String.fromUTF8? (bs.extract endPos bs.size)).getD ""
        if let some offset := seasonal rule seconds std dst then return offset
  return signed (be32 bs (types+6*kind)) 2147483648

-- Minimal systems sometimes ship the timezone database only in the
-- uncompressed zoneinfo ZIP distributed with Go. Only consult its data
-- records when an explicit TZ could not be found in the system database.
def zipOffset (bs : ByteArray) (name : String) (sec : Nat) : Int := Id.run do
  let mut i := 0
  for _ in [:bs.size / 30] do
    if le32 bs i != 0x04034b50 then break
    let size := le32 bs (i+18)
    let endName := i+30+le16 bs (i+26)
    let start := endName + le16 bs (i+28)
    if start+size > bs.size then break
    if le16 bs (i+8) == 0 && String.fromUTF8? (bs.extract (i+30) endName) == some name then
      return zoneOffset (bs.extract start (start+size)) sec
    i := start + size
  return 0

end Pix.Time
