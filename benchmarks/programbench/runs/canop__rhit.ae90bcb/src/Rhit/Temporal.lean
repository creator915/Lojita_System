import Rhit.Types
namespace Rhit.Temporal

open Rhit.Types

-- Keep parse errors unwrapped until the date or time entry point.
private def intExpected (kind : String) : String :=
  "IntExpected(ParseIntError { kind: " ++ kind ++ " })"

private def unsigned (limit : Nat) (cs : List Char) : Except String Nat := do
  if cs.isEmpty then throw (intExpected "Empty")
  let digits := match cs with
    | '+' :: c :: tail => c :: tail
    | _ => cs
  digits.foldlM (fun n c => do
    if !c.isDigit then throw (intExpected "InvalidDigit")
    let v := n * 10 + (c.toNat - 48)
    if v > limit then throw (intExpected "PosOverflow")
    pure v) 0

private def checkField (tag : String) (lo hi n : Nat) : Except String Nat :=
  if n < lo || n > hi then .error ("Invalid" ++ tag ++ "(" ++ toString n ++ ")")
  else .ok n

private def clockKey (h m s : Nat) : Nat := (h * 256 + m) * 256 + s
private def hitTime (h : Hit) : Nat := clockKey h.hour h.minute h.second

-- Time bounds read fixed slots, not delimiter-separated decimal fields.
-- Slots 2 and 5 are skipped; only the first digit of seconds is read.
private def timeKey (cs : List Char) : Except String Nat := do
  let hh := cs.take 2
  if hh.length < 2 then throw "UnexpectedEnd"
  let h ← unsigned 255 hh
  let mm := (cs.drop 3).take 2
  let m ← if mm.length == 2 then unsigned 255 mm else pure 0
  let ss := (cs.drop 6).take 1
  let s ← if ss.isEmpty then pure 0 else unsigned 255 ss
  let m ← checkField "Minute" 0 59 m
  let h ← checkField "Hour" 0 23 h
  return clockKey h m s

private def timeEndpoint (cs : List Char) : Except String Nat :=
  (timeKey cs).mapError fun msg => "Error: TimeFilter(TimeParse(" ++ msg ++ "))\n"

private def inside (lo hi x : Nat) : Bool := lo ≤ x && x ≤ hi

def time (s : String) : Except String (Hit → Bool) := do
  match s.toList with
  | '>' :: rest =>
    let t ← timeEndpoint rest
    return fun h => hitTime h > t
  | '<' :: rest =>
    let t ← timeEndpoint rest
    return fun h => hitTime h < t
  | _ =>
    match s.splitOn "-" with
    | [a, b] =>
      if a.isEmpty || b.isEmpty then throw "Error: TimeFilter(InvalidFormat)\n"
      let l ← timeEndpoint a.toList
      let r ← timeEndpoint b.toList
      if l ≤ r then return fun h => inside l r (hitTime h)
      else return fun h =>
        let t := hitTime h
        l ≤ t || t ≤ r
    | _ => throw "Error: TimeFilter(InvalidFormat)\n"

-- Mixed-radix keys preserve the order of parsed log timestamps. The
-- calendar parser checks individual fields; it does not normalize dates.
private def midnight (y m d : Nat) : Nat := clockKey (((y * 16 + m) * 32 + d) * 32) 0 0
private def hitStamp (h : Hit) : Nat := midnight h.year h.month h.day + hitTime h

private structure Bounds where
  lo : Nat
  hi : Nat

private def point (n : Nat) : Bounds := ⟨n, n⟩

-- Every non-digit is one separator. Keep empty fields (including a final
-- one), since a missing number and a number outside its domain differ.
private def fields (cs : List Char) : List (List Char) :=
  let (doneFields, current) := cs.foldl (init := ([], [])) (fun (doneFields, current) c =>
    if c.isDigit then (doneFields, c :: current)
    else (current.reverse :: doneFields, []))
  (current.reverse :: doneFields).reverse

private def readField (tag : String) (lo hi : Nat) (cs : List Char) : Except String Nat := do
  checkField tag lo hi (← unsigned 255 cs)

private def dayBounds (anchor : Hit) (allowYearMonth : Bool) :
    List (List Char) → Except String Bounds
  | [a] => do
    if allowYearMonth && a.length == 4 then
      let y ← unsigned 65535 a
      return ⟨midnight y 1 1, midnight y 12 31⟩
    let d ← readField "Day" 1 31 a
    return point (midnight anchor.year anchor.month d)
  | [a, b] => do
    if allowYearMonth && a.length == 4 then
      let y ← unsigned 65535 a
      let m ← readField "Month" 1 12 b
      return ⟨midnight y m 1, midnight y m 31⟩
    let m ← readField "Month" 1 12 a
    let d ← readField "Day" 1 31 b
    return point (midnight anchor.year m d)
  | [a, b, c] => do
    let y ← unsigned 65535 a
    let m ← readField "Month" 1 12 b
    let d ← readField "Day" 1 31 c
    return point (midnight y m d)
  | _ => .error (intExpected "Empty")

private def dateClock : List (List Char) → Except String Bounds
  | [] => .ok ⟨0, clockKey 23 59 59⟩
  | hh :: tail => do
    let h ← readField "Hour" 0 23 hh
    let m ← match tail with
      | mm :: _ => readField "Minute" 0 59 mm
      | [] => pure 0
    let s ← match tail with
      | _ :: ss :: _ => readField "Second" 0 59 ss
      | _ => pure 0
    return point (clockKey h m s)

private def parseDate (anchor : Hit) (standalone : Bool) (cs : List Char) :
    Except String Bounds := do
  -- T can terminate even an abbreviated date. Otherwise the clock, if
  -- present, starts after the year, month and day.
  let pre := cs.takeWhile (· != 'T')
  let nums := fields pre
  let afterT := match cs.drop pre.length with
    | [] => []
    | _ :: tail => fields tail
  let clock := nums.drop 3 ++ afterT
  let days ← dayBounds anchor (standalone && clock.isEmpty) (nums.take 3)
  let times ← dateClock clock
  return ⟨days.lo + times.lo, days.hi + times.hi⟩

private def dateEndpoint (anchor : Hit) (standalone : Bool) (cs : List Char) :
    Except String Bounds :=
  (parseDate anchor standalone cs).mapError fun msg => "Error: DateTime(" ++ msg ++ ")\n"

def date (s : String) (hs : List Hit) : Except String (Hit → Bool) := do
  let anchor := hs.head?.getD {(default : Hit) with month := 1, day := 1}
  match s.trimAscii.toString.toList with
  | '>' :: rest =>
    let b ← dateEndpoint anchor false rest
    return fun h => hitStamp h > b.hi
  | '<' :: rest =>
    let b ← dateEndpoint anchor false rest
    return fun h => hitStamp h < b.lo
  | '!' :: rest =>
    let b ← dateEndpoint anchor false rest
    return fun h => !inside b.lo b.hi (hitStamp h)
  | cs =>
    let left := cs.takeWhile (· != '-')
    match cs.drop left.length with
    | [] =>
      let b ← dateEndpoint anchor true left
      return fun h => inside b.lo b.hi (hitStamp h)
    | _ :: right =>
      let l ← dateEndpoint anchor false left
      let r ← dateEndpoint anchor false right
      return fun h => inside l.lo r.hi (hitStamp h)

end Rhit.Temporal
