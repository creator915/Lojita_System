import LojitaCtx.Posix.Types
namespace Seven.ZipTime

def leap (y : Nat) : Bool := y%4 == 0 && (y%100 != 0 || y%400 == 0)

def months (y : Nat) : Array Nat := #[31,if leap y then 29 else 28,31,30,31,30,31,31,30,31,30,31]

-- Day zero is 0001-01-01; this also lets us render pre-1970 FILETIMEs
-- although the shared Entry.mtimeNs field is an unsigned Unix timestamp.
def firstDay (year : Nat) : Nat :=
  let n := year-1
  365*n + n/4 - n/100 + n/400

def ordinal (y m d : Nat) : Nat := firstDay y + ((months y).extract 0 (m-1)).foldl (·+·) 0 + d-1

def ymd (day : Nat) : Nat × Nat × Nat := Id.run do
  let era := day/146097
  let r := day%146097
  let c := min 3 (r/36524)
  let r := r-c*36524
  let q := r/1461
  let r := r%1461
  let y0 := min 3 (r/365)
  let y := 400*era + 100*c + 4*q + y0 + 1
  let ms := months y
  let mut rem := r-y0*365
  for i in [:12] do
    if rem < ms[i]! then return (y,i+1,rem+1)
    rem := rem-ms[i]!
  return (y,12,31)

def dayNs : Nat := 86400 * 1000000000

structure Stamp where
  day : Nat
  withinDay : Nat
  digits : Nat
  deriving Inhabited

def fromOrigin (y ns digits : Nat) : Stamp :=
  ⟨firstDay y + ns/dayNs,ns%dayNs,digits⟩

def fromUnix (ns : Nat) (digits : Nat := 7) : Stamp := fromOrigin 1970 ns digits

def fromFileTime (ft : Nat) : Option Stamp :=
  if ft == 0 then none else some (fromOrigin 1601 (ft*100) 7)

def unixNs (s : Stamp) : Nat := (s.day*dayNs + s.withinDay) - firstDay 1970*dayNs

def fileTime (s : Stamp) : Nat := ((s.day*dayNs + s.withinDay) - firstDay 1601*dayNs)/100

def dosStamp (dt : Nat) : Option Stamp := Id.run do
  let y := 1980 + ((dt >>> 25) &&& 127)
  let m := (dt >>> 21) &&& 15
  let d := (dt >>> 16) &&& 31
  let h := (dt >>> 11) &&& 31
  let mm := (dt >>> 5) &&& 63
  let ss := (dt &&& 31)*2
  if m == 0 || m > 12 || d == 0 || d > (months y)[m-1]! || h > 23 || mm > 59 || ss > 59 then
    return none
  return some ⟨ordinal y m d, (3600*h+60*mm+ss)*1000000000, 0⟩

-- ZIP's DOS field rounds UP to a whole even second (including across
-- midnight). The NTFS field independently retains 100 ns ticks.
def dosTime (ns : Nat) : Nat := Id.run do
  let s := fromUnix (((ns + 1999999999)/2000000000)*2000000000)
  let (y,m,d) := ymd s.day
  if y < 1980 then return 0x00210000
  if y > 2107 then return 0xff9fbf7d
  let t := s.withinDay/1000000000
  return ((y-1980) <<< 25) ||| (m <<< 21) ||| (d <<< 16) |||
    ((t/3600) <<< 11) ||| (((t/60)%60) <<< 5) ||| (t%60/2)

def pad (k n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (k-s.length) '0') ++ s

def render (t : Stamp) : String := Id.run do
  let (y,m,d) := ymd t.day
  let s := t.withinDay/1000000000
  let k := min t.digits 9
  let f := if k == 0 then "" else "." ++ pad k ((t.withinDay%1000000000)/10^(9-k))
  return pad 4 y ++ "-" ++ pad 2 m ++ "-" ++ pad 2 d ++ " " ++ pad 2 (s/3600) ++ ":" ++
    pad 2 (s/60%60) ++ ":" ++ pad 2 (s%60) ++ f

def renderOpt (s : Option Stamp) : String := (s.map render).getD ""

-- Accept only the fixed-width timestamp strings used in ZIP properties.
def parse (s : String) : Option Stamp := do
  let [date,clock] := s.splitOn " " | none
  let [ys,ms,ds] := date.splitOn "-" | none
  let [hs,mins,secs] := clock.splitOn ":" | none
  let y ← ys.toNat?
  let m ← ms.toNat?
  let d ← ds.toNat?
  let h ← hs.toNat?
  let mi ← mins.toNat?
  let parts := secs.splitOn "."
  let ss ← (← parts.head?).toNat?
  let f := parts[1]?.getD ""
  let v ← if f.isEmpty then some 0 else f.toNat?
  if parts.length > 2 || f.length > 9 || y == 0 || m == 0 || m > 12 || d == 0 ||
     d > (months y)[m-1]! || h >= 24 || mi >= 60 || ss >= 60 then none
  else
    return ⟨ordinal y m d, (3600*h+60*mi+ss)*1000000000 + v*10^(9-f.length), f.length⟩

end Seven.ZipTime
