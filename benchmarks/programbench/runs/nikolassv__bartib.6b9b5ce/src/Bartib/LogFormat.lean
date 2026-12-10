import Bartib.Types
namespace Bartib.LogFormat
open Bartib.Types

-- Keep bare CRs (including a final CR); only LF and CRLF terminate lines.
private def physicalLines (s : String) : List String :=
  if s.isEmpty then [] else
    let lines := (s.replace "\r\n" "\n").splitOn "\n"
    if s.endsWith "\n" then lines.dropLast else lines

-- Parse greedily up to the field width, leaving punctuation for the caller.
private def digits (width : Nat) (cs : List Char) : Nat × List Char :=
  let ds := (cs.take width).takeWhile Char.isDigit
  (ds.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0, cs.drop ds.length)

private def number (width : Nat) (cs : List Char) : Option (Nat × List Char) := do
  let cs := cs.dropWhile unicodeWhite
  let c :: _ := cs | none
  guard c.isDigit
  return digits width cs

private def separator (c : Char) : List Char → Option (List Char)
  | h :: t => if c == h then some t else none
  | [] => none

private def signedYear (neg : Bool) (cs : List Char) : Option (Int × List Char) := do
  let c :: _ := cs | none
  guard c.isDigit
  -- A sign admits extended years. Leading zeroes do not affect the value.
  let (n, tail) := digits 6 (cs.dropWhile (· == '0'))
  let y := if neg then -(Int.ofNat n) else Int.ofNat n
  guard (-262143 ≤ y && y ≤ 262142)
  return (y, tail)

private def year (cs : List Char) : Option (Int × List Char) :=
  match cs.dropWhile unicodeWhite with
  | '-' :: xs => signedYear true xs
  | '+' :: xs => signedYear false xs
  | xs => do
    let (n, tail) ← number 4 xs
    return (Int.ofNat n, tail)

private structure Reading where
  stamp : Stamp
  withSeconds : Bool
  leap : Bool

private def timestamp (text : String) : Option Reading := do
  let (y, cs) ← year text.toList
  let (m, cs) ← number 2 (← separator '-' cs)
  let (d, cs) ← number 2 (← separator '-' cs)
  let (hour, cs) ← number 2 cs
  let (minute, cs) ← number 2 (← separator ':' cs)
  let (sec, hasSec, cs) ← match cs with
    | ':' :: tail => do
      let (s, tail) ← number 2 tail
      pure (s, true, tail)
    | tail => pure (0, false, tail)
  guard ((cs.dropWhile unicodeWhite).isEmpty)
  guard (hour < 24 && minute < 60 && sec ≤ 60)
  let day := daysFromCivil y m d
  guard (civilFromDays day == (y, m, d))
  -- :30..:59 carry (also across midnight); a leap second keeps its
  -- civil minute label, as in the displayed 01:01:60 -> 01:01 case.
  let carry := if 30 ≤ sec && sec < 60 then 1 else 0
  return ⟨day * 1440 + Int.ofNat (hour * 60 + minute + carry), hasSec, sec == 60⟩

-- A backslash quotes the next character (including a pipe or another
-- backslash). A terminal separator does not create a final field.
private def splitFields (line : String) : List String :=
  let rec scan : List Char → List Char → List String → List String
    | [], [], rev => rev.reverse
    | [], acc, rev => (String.ofList acc.reverse :: rev).reverse
    | '\\' :: c :: rest, acc, rev => scan rest (c :: acc) rev
    | ['\\'], acc, rev => (String.ofList acc.reverse :: rev).reverse
    | '|' :: rest, acc, rev => scan rest [] (String.ofList acc.reverse :: rev)
    | c :: rest, acc, rev => scan rest (c :: acc) rev
  scan line.toList [] []

private def badTime := "could not parse date or time of activity"

private def parseLine (n : Nat) (line : String) : Nat × Except String Activity := Id.run do
  let time :: proj :: more := splitFields line | return (0, .error "could not parse activity")
  let first :: moreTimes := (trim time).splitOn " - " | return (0,.error badTime)
  let some start := timestamp first | return (0, .error badTime)
  let count := if start.withSeconds then 1 else 0
  let build (stop : Option Reading) : Activity := {
    start := start.stamp, stop := stop.map Reading.stamp, project := trim proj,
    desc := trim (more.headD ""), line := n, startLeap := start.leap,
    stopLeap := stop.any Reading.leap }
  match moreTimes with
  | [] => return (count, .ok (build none))
  | last :: _ =>
    let some stop := timestamp last | return (count,.error badTime)
    return (count + (if stop.withSeconds then 1 else 0), .ok (build (some stop)))

private def collect (log : Log) (n : Nat) : List String → Log
  | [] => { log with acts := log.acts.reverse, issues := log.issues.reverse }
  | line :: rest =>
    let (warn, row) := parseLine n line
    let log := {log with precisionWarnings := log.precisionWarnings + warn}
    let next := match row with
      | .ok act => {log with acts := act :: log.acts}
      | .error reason => {log with issues := ⟨n, trim line, reason⟩ :: log.issues}
    collect next (n + 1) rest

def parse (raw : String) : Log :=
  let lines := physicalLines raw
  collect {raw, lines := lines.map trim} 1 lines

end Bartib.LogFormat
