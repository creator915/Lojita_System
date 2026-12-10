import CapsLog.Types
import LojitaCtx.Posix.Types
namespace CapsLog.Zone
open CapsLog.Types LojitaCtx.Posix

-- The clock is POSIX time; offsets in this module are seconds EAST of UTC.
def dateAt (t east : Int) : Date :=
  shiftDay ⟨1970, 1, 1⟩ ((t + east) / 86400)

private abbrev Chars := List Char

private def eat (c : Char) : Chars → Option Chars
  | x :: xs => if x == c then some xs else none
  | [] => none

private def number (s : Chars) : Option (Nat × Chars) := do
  let digits := s.takeWhile Char.isDigit
  guard (!digits.isEmpty)
  return (← (String.ofList digits).toNat?, s.drop digits.length)

private def nameEnd (s : Chars) : Option Chars := do
  match s with
  | '<' :: cs =>
    let name := cs.takeWhile (fun c => c.isAlphanum || c == '+' || c == '-')
    guard (name.length >= 3)
    eat '>' (cs.drop name.length)
  | cs =>
    let name := cs.takeWhile Char.isAlpha
    guard (name.length >= 3)
    return cs.drop name.length

private def minSec (cs : Chars) : Option (Nat × Chars) := do
  let ':' :: tail := cs | return (0, cs)
  let (n, rest) ← number tail
  guard (n < 60)
  return (n, rest)

private def hms (limit : Nat) (cs : Chars) : Option (Int × Chars) := do
  let (neg, tail) := match cs with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | _ => (false, cs)
  let (h, tail) ← number tail
  guard (h ≤ limit)
  let (m, tail) ← minSec tail
  let (s, tail) ← minSec tail
  let total := Int.ofNat (3600*h + 60*m + s)
  return (if neg then -total else total, tail)

private inductive DayRule where
  | ordinal (n : Nat) -- zero-based, counts February 29
  | julian (n : Nat)  -- one-based, skips February 29
  | month (m week dow : Nat)

private def parseDay : Chars → Option (DayRule × Chars)
  | 'J' :: cs => do
    let (n, cs) ← number cs
    guard (1 ≤ n && n ≤ 365)
    return (.julian n, cs)
  | 'M' :: cs => do
    let (m, cs) ← number cs
    let (w, cs) ← number (← eat '.' cs)
    let (d, cs) ← number (← eat '.' cs)
    guard (1 ≤ m && m ≤ 12 && 1 ≤ w && w ≤ 5 && d ≤ 6)
    return (.month m w d, cs)
  | cs => do
    let (n, cs) ← number cs
    guard (n ≤ 365)
    return (.ordinal n, cs)

private def ruleSerial (y : Nat) : DayRule → Nat
  | .ordinal n => serial ⟨y, 1, 1⟩ + n
  | .julian n => serial ⟨y, 1, 1⟩ + (n - 1) + (if leap y && n >= 60 then 1 else 0)
  | .month m w dow =>
    let first : Date := ⟨y, m, 1⟩
    let d := 1 + (dow + 7 - weekday first) % 7 + 7 * (w - 1)
    serial ⟨y, m, if d > monthDays y m then d - 7 else d⟩

private structure Rule where
  day : DayRule
  atUtc : Int -- seconds from midnight UTC of the rule's civil date

private def parseRule (cs : Chars) (wall std : Int) : Option (Rule × Chars) := do
  let (day, cs) ← parseDay cs
  let '/' :: tail := cs | return (⟨day, 7200 - wall⟩, cs)
  let (time, tail) ← hms 167 tail
  match tail with
  | 's' :: t => return (⟨day, time - std⟩, t)
  | 'u' :: t | 'g' :: t | 'z' :: t => return (⟨day, time⟩, t)
  | 'w' :: t => return (⟨day, time - wall⟩, t)
  | _ => return (⟨day, time - wall⟩, tail)

private def transition (r : Rule) (y : Nat) : Int :=
  (Int.ofNat (ruleSerial y r.day) - 719468) * 86400 + r.atUtc

-- Also used for slim TZif files whose explicit transitions end years ago.
def posixOffset? (spec : String) (now : Int) : Option Int := do
  guard (spec.length ≤ 512)
  let (west, cs) ← hms 24 (← nameEnd spec.toList)
  let std := -west
  if cs.isEmpty then return std
  let cs ← nameEnd cs
  let (dst, cs) ← if cs.head? == some ',' then pure (std + 3600, cs) else do
    let (west', tail) ← hms 24 cs
    pure (-west', tail)
  let (enter, cs) ← parseRule (← eat ',' cs) std std
  let (leave, cs) ← parseRule (← eat ',' cs) dst std
  guard cs.isEmpty
  -- Include adjacent years: seasons may span New Year, and rule times
  -- may be negative or past 24:00 on the last day of the year.
  let y := (dateAt now std).year
  let mut latest : Option (Int × Int) := none
  for year in [y-1, y, y+1] do
    for (r, east) in [(leave, std), (enter, dst)] do
      let t := transition r year
      if t ≤ now && (latest.map fun p => decide (p.1 ≤ t)).getD true then
        latest := some (t, east)
  return (latest.map Prod.snd).getD std

private def byte (a : Array UInt8) (p : Nat) : Nat := (a[p]?.getD 0).toNat

private def word (a : Array UInt8) (p w : Nat) : Nat :=
  (List.range w).foldl (fun n i => 256*n + byte a (p+i)) 0

private def signed (a : Array UInt8) (p w : Nat) : Int :=
  let u := word a p w
  let modulus := 256^w
  Int.ofNat u - (if u >= modulus/2 then Int.ofNat modulus else 0)

private structure Block where
  version : Nat
  count : Nat
  types : Nat
  chars : Nat
  timesAt : Nat
  indicesAt : Nat
  infoAt : Nat
  endAt : Nat

-- Check the whole counted block before indexing or looping over any count.
private def block? (a : Array UInt8) (p w : Nat) : Option Block := do
  guard (p + 44 ≤ a.size && word a p 4 == 0x545a6966)
  let v := byte a (p+4)
  guard ([0, 50, 51, 52].contains v)
  let ut := word a (p+20) 4
  let std := word a (p+24) 4
  let leaps := word a (p+28) 4
  let n := word a (p+32) 4
  let k := word a (p+36) 4
  let chars := word a (p+40) 4
  guard (0 < k && k ≤ 256 && chars > 0 && (ut == 0 || ut == k) && (std == 0 || std == k))
  let times := p+44
  let indices := times+n*w
  let infos := indices+n
  let stop := infos+6*k+chars+(w+4)*leaps+std+ut
  guard (stop ≤ a.size)
  return ⟨v, n, k, chars, times, indices, infos, stop⟩

private def footerOffset? (a : Array UInt8) (start : Nat) (now : Int) : Option Int := do
  guard (start+2 ≤ a.size && a.size ≤ start+514 && byte a start == 10 && byte a (a.size-1) == 10)
  let spec ← String.fromUTF8? ⟨a.extract (start+1) (a.size-1)⟩
  posixOffset? spec now

-- TZif v2+ starts with a compatibility block; timestamps in the second
-- block are signed 64-bit quantities. Before the first transition use type 0.
def tzifOffset? (data : Bytes) (now : Int) : Option Int := do
  let a := data.toArray
  let h ← block? a 0 4
  let (b, w) ← if h.version == 0 then pure (h, 4) else do
    let b ← block? a h.endAt 8
    guard (b.version == h.version)
    pure (b, 8)
  let mut typ := 0
  let mut last : Option Int := none
  for i in [:b.count] do
    let t := signed a (b.timesAt + i*w) w
    let k := byte a (b.indicesAt + i)
    guard (k < b.types && (last.map fun l => decide (l < t)).getD true)
    if t ≤ now then typ := k
    last := some t
  let info := b.infoAt + 6*typ
  let east := signed a info 4
  guard (-89999 ≤ east && east ≤ 93599 && byte a (info+4) ≤ 1 && byte a (info+5) < b.chars)
  if b.version != 0 && (last.map fun l => decide (l < now)).getD true then
    return (footerOffset? a b.endAt now).getD east
  return east

-- Accept database names, not arbitrary paths from the environment.
def zonePath? (name : String) : Option String := do
  if name == "/etc/localtime" then return name
  let base := "/usr/share/zoneinfo/"
  let s := if name.startsWith base then (name.drop base.length).toString else name
  guard (s.length ≤ 255 && (s.splitOn "/").all fun c =>
    !c.isEmpty && c != "." && c != ".." && c.toList.all fun x =>
      x.isAlphanum || ['.', '_', '-', '+'].contains x)
  return base ++ s

end CapsLog.Zone
