import LojitaCtx.Posix.Types
namespace Bartib.Types

structure Cmd where
  name : String
  opts : List (String × String) := []
  pos : List String := []
  file : Option String := none
  deriving Inhabited, Repr

def Cmd.opt (c : Cmd) (key : String) : Option String :=
  (c.opts.find? (fun p => p.1 == key)).map Prod.snd

def Cmd.flag (c : Cmd) (key : String) : Bool := (c.opt key).isSome

structure Result where
  out : String := ""
  err : String := ""
  code : UInt32 := 0
  write? : Option String := none
  deriving Inhabited, Repr

def success (s : String) : Result := {out := s}
def failure (s : String) : Result := {err := s, code := 1}

/-- Local civil timestamps are counted in minutes from 1970-01-01. -/
abbrev Stamp := Int

structure Activity where
  start : Stamp
  stop : Option Stamp
  project : String
  desc : String
  line : Nat
  startLeap : Bool := false
  stopLeap : Bool := false
  deriving Repr, Inhabited, BEq

/-- A parsed leap second retains the original minute for display, but sorts
    after the other timestamps in that minute. -/
def Activity.startKey (a : Activity) : Int := a.start*2 + (if a.startLeap then 1 else 0)
def Activity.stopKey (a : Activity) : Option Int :=
  a.stop.map fun m => m*2 + (if a.stopLeap then 1 else 0)

/-- Elapsed seconds in the civil timeline, counting a leap second at an
    endpoint, without assuming a historical leap-second table. -/
def Activity.elapsed (a : Activity) (now : Stamp) (second : Int := 0) : Int :=
  let s := a.start*60 + (if a.startLeap then 59 else 0)
  let e := match a.stop with
    | none => now*60 + second
    | some m => m*60 + (if a.stopLeap then 59 else 0)
  let delta := (e - s) + (if a.stopLeap then 1 else 0) - (if a.startLeap then 1 else 0)
  if s < e && a.startLeap then delta + 1
  else if s > e && a.stopLeap then delta - 1
  else delta

def Cmd.second (c : Cmd) : Int := Int.ofNat (((c.opt "_second").bind String.toNat?).getD 0)

structure Issue where
  line : Nat
  raw : String
  reason : String
  deriving Repr, Inhabited

structure Log where
  raw : String := ""
  lines : List String := []
  acts : List Activity := []
  issues : List Issue := []
  precisionWarnings : Nat := 0
  deriving Repr, Inhabited

def unicodeWhite (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || n == 32 || n == 0x85 || n == 0xa0 ||
  n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200a) || n == 0x2028 ||
  n == 0x2029 || n == 0x202f || n == 0x205f || n == 0x3000

def trim (s : String) : String :=
  let cs := s.toList.dropWhile unicodeWhite
  String.ofList (cs.reverse.dropWhile unicodeWhite).reverse

def parseCount (s : String) : Option Nat := do
  let digits := if s.startsWith "+" then (s.drop 1).toString else s
  let n ← digits.toNat?
  guard (n ≤ 18446744073709551615)
  return n

def pad2 (n : Nat) := (if n < 10 then "0" else "") ++ toString n

def daysFromCivil (y m d : Int) : Int :=
  let y' := if m ≤ 2 then y-1 else y
  let era := y' / 400
  let yr := y' - era * 400
  let mp := if m > 2 then m-3 else m+9
  era*146097 + yr*365 + yr/4 - yr/100 + (153*mp+2)/5 + d-1-719468

def civilFromDays (n : Int) : Int × Nat × Nat :=
  let z := n + 719468
  let era := z / 146097
  let day := z - era * 146097
  let yr := (day-day/1460+day/36524-day/146096)/365
  let doy := day - (365*yr + yr/4 - yr/100)
  let mp := (5*doy+2)/153
  let d := doy - (153*mp+2)/5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (yr+era*400+(if m ≤ 2 then 1 else 0), m.toNat, d.toNat)

def dateString (t : Stamp) : String :=
  let (y,m,d) := civilFromDays (t / 1440)
  let ys := toString y.natAbs
  (if y < 0 then "-" else if y > 9999 then "+" else "") ++
    String.ofList (List.replicate (4 - ys.length) '0') ++ ys ++ "-" ++ pad2 m ++ "-" ++ pad2 d

def timeString (t : Stamp) : String := pad2 ((t % 1440)/60).toNat ++ ":" ++ pad2 (t % 60).toNat

def stampString (t : Stamp) : String := dateString t ++ " " ++ timeString t

def durationString (minutes : Int) : String :=
  if minutes ≤ 0 then "<1m" else
  let n := minutes.toNat
  (if n ≥ 60 then toString (n/60) ++ "h " else "") ++ pad2 (n%60) ++ "m"

def parseDay (s : String) : Option Int := do
  let [ys,ms,ds] := (trim s).splitOn "-" | none
  let y ← ys.toNat?
  let m ← ms.toNat?
  let d ← ds.toNat?
  let z := daysFromCivil y m d
  guard (civilFromDays z == (Int.ofNat y,m,d))
  return z

def Log.warnings (log : Log) : String :=
  String.join <| log.issues.map fun i => "Warning: Ignoring line " ++ toString i.line ++
    ". Please see `bartib check` for further information\n"

end Bartib.Types
