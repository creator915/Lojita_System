import FdFind.Types
import FdFind.MetaTime
import LojitaCtx.Posix.Types
namespace FdFind.MetaZone
open FdFind.Types FdFind.MetaTime LojitaCtx.Posix

/-- Seconds east of UTC before the first change and at successive UTC transitions. -/
structure Zone where
  initial : Int
  changes : List (Int × Int)
  offsets : List Int
  deriving Inhabited, Repr

def fixed (east : Int) : Zone := ⟨east, [], [east]⟩

inductive ZoneSource where
  | offset (east : Int)
  | file (path : String)
  deriving Inhabited, Repr

private def posixFixed? (s : String) : Option Int := do
  let cs := s.toList
  let id := cs.takeWhile Char.isAlpha
  guard (id.length >= 3)
  let body := cs.dropWhile Char.isAlpha
  let (east, digits) := match body with
    | '-' :: t => (true, t)
    | '+' :: t => (false, t)
    | t => (false, t)
  let parts := (String.ofList digits).splitOn ":"
  let (h,m,d) ← match parts with
    | [h]     => some (h,"0","0")
    | [h,m]   => some (h,m,"0")
    | [h,m,d] => some (h,m,d)
    | _       => none
  let h ← h.toNat?
  let m ← m.toNat?
  let d ← d.toNat?
  guard (h <= 24 && m < 60 && d < 60)
  let v := Int.ofNat (3600*h + 60*m + d)
  return if east then v else -v

def source (rt : RunEnv) : ZoneSource := Id.run do
  let some tz := rt.var "TZ" | return .file "/etc/localtime"
  let tz := if tz.startsWith ":" then String.ofList (tz.toList.drop 1) else tz
  if ["", "UTC", "GMT", "Etc/UTC", "Etc/GMT", "UCT", "Z"].contains tz then return .offset 0
  if let some v := posixFixed? tz then return .offset v
  if tz == "/etc/localtime" then return .file tz
  let base := "/usr/share/zoneinfo/"
  let name := if tz.startsWith base then String.ofList (tz.toList.drop base.length) else tz
  if (name.splitOn "/").any (fun part => part.isEmpty || part.startsWith ".") ||
       !(name.toList.all (fun c => c.isAlphanum || ['/', '+', '-', '_', '.'].contains c))
  then return .offset 0
  return .file (base ++ name)

private def uintBE (a : Array UInt8) (off count : Nat) : Nat :=
  (List.range count).foldl (fun n j => 256*n + (a[off+j]?.getD 0).toNat) 0

private def intBE (a : Array UInt8) (off count : Nat) : Int :=
  let v := uintBE a off count
  let modulus := 256^count
  if v >= modulus/2 then Int.ofNat v - Int.ofNat modulus else Int.ofNat v

private structure Counts where
  ut : Nat
  st : Nat
  leaps : Nat
  times : Nat
  types : Nat
  abbr : Nat

private def header? (a : Array UInt8) (p : Nat) : Option Counts := do
  guard (p+44 <= a.size && uintBE a p 4 == 0x545a6966)
  let n := fun j => uintBE a (p+20+4*j) 4
  guard (0 < n 4 && n 4 <= 256)
  return ⟨n 0,n 1,n 2,n 3,n 4,n 5⟩

private def dataLen (c : Counts) (width : Nat) : Nat :=
  c.times * (width+1) + c.types*6 + c.abbr + c.leaps*(width+4) + c.st + c.ut

/-- Read a zoneinfo transition table. For TZif2 and later, skip the 32-bit
    compatibility image. Check section bounds before iterating any file counts. -/
def decode? (bs : Bytes) : Option Zone := do
  let a := bs.toArray
  let c ← header? a 0
  let (p, width, c) ← match (a[4]?.getD 0).toNat with
    | 0 => some (44,4,c)
    | 50 | 51 | 52 => do
      let next := 44 + dataLen c 4
      let c' ← header? a next
      pure (next+44,8,c')
    | _ => none
  guard (p + dataLen c width <= a.size)
  let idx := p + c.times*width
  let info := idx + c.times
  let offsets := (List.range c.types).map (fun j => intBE a (info+j*6) 4)
  let table := offsets.toArray
  let initial ← table[0]?
  let changes ← (List.range c.times).mapM fun i => do
    let tag ← a[idx+i]?
    let off ← table[tag.toNat]?
    return (intBE a (p+i*width) width, off)
  return ⟨initial, changes, offsets.eraseDups⟩

private def atSecond (z : Zone) (sec : Int) : Int :=
  z.changes.foldl (fun acc (fromSec,off) => if fromSec <= sec then off else acc) z.initial

def resolve? (z : Zone) : Stamp → Option Int
  | .instant n    => some n
  | .localCivil n =>
    -- Test inverse images rather than subtracting today's offset from a
    -- historical date. There is no inverse during a spring-forward gap.
    z.offsets.foldl (fun prev off =>
      let candidate := n - off * Int.ofNat billion
      if atSecond z (candidate / Int.ofNat billion) != off then prev
      else some (prev.elim candidate (min candidate))) none

end FdFind.MetaZone
